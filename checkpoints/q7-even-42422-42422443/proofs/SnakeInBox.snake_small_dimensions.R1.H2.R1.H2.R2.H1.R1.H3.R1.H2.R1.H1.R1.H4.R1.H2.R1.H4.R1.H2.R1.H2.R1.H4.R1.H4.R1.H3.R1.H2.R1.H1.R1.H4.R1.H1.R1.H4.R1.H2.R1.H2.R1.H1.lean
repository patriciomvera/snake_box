import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 134148203790404) (lf 57349)) (node (lf 221207) (lf 9297996768450533867548) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 801717705861644300) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016382146554406048989228) (lf 747674511205515276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 7046766631) (lf 810742496564248620) (lf 7046766631) (lf 7046766631)) (node (lf 133605361377491) (lf 122606955888682) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 7453286327881157722132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570256915) (lf 622627) (lf 5570256915) (lf 5570256915)) (node (lf 133602810945683) (lf 136351656640566) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810525) (lf 14966128710) (lf 1810525) (lf 1810525)) (node (lf 70926889558109) (lf 91266444984358) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84626873552489231146975240) (lf 8855419019271705673744) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107974313) (lf 1117015860944044108) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925349) (lf 91266713174024) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 9003001997752602951730) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3244363) (lf 111057922768966) (lf 1597575)) (node (lf 999887088542466190) (lf 1008892084881096732) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314768011) (lf 76972794044428) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 8117396131735627300876) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 51132995510293) (lf 122607895085112) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 81368558567444) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 13825065036) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 115455701016658) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468896988) (lf 828755794488393770) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 6107144219) (lf 9297915701458217795608) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487963) (lf 1117012562409111636) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564549) (lf 101159096745992) (lf 7852564549) (lf 7852564549)) (node (lf 3244315) (lf 101162049634360) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 9003002015344788996178) (lf 1543577607)) (node (lf 417827) (lf 6863008542915004121128) (lf 417827) (lf 417827)) (node (lf 12249124504285601153092) (lf 81370236370964) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 76972793823244) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907479523460) (lf 3416479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094009357) (lf 9298122878036193493036) (lf 4094009357) (lf 4094009357)) (node (lf 16711950551) (lf 14965850172) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 1098959680724058132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339658901) (lf 756683907872915472) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 16107044948) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 134148204101727) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 9002920928561263624234) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069845) (lf 10201169944) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 122610311200831) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 120952453627912) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 990893080339775544) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10846928731713944436742) (lf 131952670539816) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15101190289) (lf 122606687060006) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867109) (lf 747678906030800916) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973577) (lf 756690501989851164) (lf 1140973577) (lf 1140973577)) (node (lf 3020234769) (lf 131953475846196) (lf 3020234769) (lf 3020234769)) (node (lf 67626072629275) (lf 120952655151172) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255266907) (lf 765703200144965670) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 119856431841296) (lf 5838921751) (lf 5838921751)) (node (lf 828762948696850582) (lf 113255335444556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585337444088922144) (lf 81367887151112) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 97861233049650) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 9150566928849641881624) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 111057050353672) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 6272559594774731063308) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 111057922768956) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 1098989367538040900) (lf 90119)) (node (lf 778263) (lf 123155772080156) (lf 778263) (lf 778263)) (node (lf 43435877294091) (lf 76972189777932) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 765688909715030028) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 3825541129) (lf 7896026213243641315372) (lf 3825541129) (lf 3825541129)) (node (lf 1089990970954113218) (lf 97862910771250) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 801722104780570644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 688163) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 8265123229802647207990) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 134155384815686) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 909818391442309158) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598984) (lf 6862891440528599253016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614297257) (lf 963883575726997582) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 93463052107784) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 101159633649720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 873778601320824964) (lf 3391821) (lf 1098999263142838342) (lf 873778601320824964)) (node (lf 2214797329) (lf 8265123215508996046876) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 1098955282677751820) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 76970377838604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720907) (lf 3309941) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550758539) (lf 94563637755948) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509879316) (lf 1004413779926663224) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 81370840268820) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 119852807913507) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299797) (lf 15033172044) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718491165) (lf 1098993765584724050) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 909820588183748650) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 8855211858086892765208) (lf 10537361555) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 8265123247394833252438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7986815079) (lf 990893079265738760) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 101162049650744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 1098999263142936668) (lf 4764917767)) (node (lf 12148088965) (lf 9297978760649094119464) (lf 12148088965) (lf 12148088965)) (node (lf 1695823) (lf 945837291984273428) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1098955282677547020) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 3359103) (lf 5301723143) (lf 5301723143)) (node (lf 11068532865973856059404) (lf 9298167914032467279916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711868569) (lf 122610311200828) (lf 16711868569) (lf 16711868569)) (node (lf 16712130805) (lf 909808495837659156) (lf 16712130805) (lf 16712130805))) (node (node (lf 702645114753925252) (lf 8855193839290336739344) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796951) (lf 136353804124246) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 801717702841434120) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 1098971775352274986) (lf 1958111) (lf 1958111))) (node (node (lf 51129505521677) (lf 119856968712216) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 81370235961352) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 111057654333448) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309867) (lf 1098979471933669432) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 12282306727) (lf 1080956277062467624) (lf 12282306727) (lf 12282306727)) (node (lf 16175079569) (lf 1004413778718703654) (lf 16175079569) (lf 16175079569)) (node (lf 66528306044981) (lf 765693304540315668) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10035172900632860393480) (lf 13087604776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 167128720539664) (lf 981883680853688372) (lf 167128720539664) (lf 167128720539664)) (node (lf 138003542139091) (lf 14966128708) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 801732000385220646) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 138548129792016) (lf 14429659287) (lf 14429659287)) (node (lf 1107986125593821334) (lf 117653516222540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2105569) (lf 990873288056143880) (lf 2105569) (lf 2105569)) (node (lf 3187075) (lf 97863514751026) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 756690504405811228) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 120952655151112) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 666609715228344332) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 115455969345596) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 1098993765584617540) (lf 286739)) (node (lf 1319055) (lf 85767544733724) (lf 1319055) (lf 1319055)) (node (lf 58829979607051) (lf 122604942295052) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960527) (lf 801717706465624076) (lf 7449960527) (lf 7449960527))) (node (node (lf 42332338626565) (lf 3309933) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416524455) (lf 8264979109117012951084) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056095482002) (lf 990889780932476978) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 828743699994705940) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376486105234) (lf 123157785346106) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725718605901) (lf 111057654505546) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 91266713714726) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416393367) (lf 6346436649659320827928) (lf 12416393367) (lf 12416393367)) (node (lf 136901614182553) (lf 8265105228598277226574) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990851) (lf 97860561813512) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 990893079265771576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 945866979402203210) (lf 1409392645)) (node (lf 10805813393) (lf 774711499985092648) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 1004400583371014164) (lf 42336231399437) (lf 42336231399437)) (node (lf 8657969257) (lf 990868890009960460) (lf 8657969257) (lf 8657969257))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204810) (lf 1116987273641558060) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12618104422856248672326) (lf 101162049855544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 909808493555908628) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237074) (lf 6862891436130552741904) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416622771) (lf 13825114190) (lf 12416622771) (lf 12416622771)) (node (lf 105181121517887267174711324) (lf 120953527591004) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974943) (lf 93463186538538) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 810731501447970840) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 9298239996915272777818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7986798631) (lf 111055640952840) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 8117477220718175928376) (lf 3440927) (lf 3440927)))) (node (node (node (lf 91269532598407) (lf 3391835) (lf 91269532598407) (lf 91269532598407)) (node (lf 15369412781) (lf 9150422822457658785832) (lf 15369412781) (lf 15369412781)) (node (lf 12322920488879339945998) (lf 81370840555540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 9002920912068589207564) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171595) (lf 3473791) (lf 1171595) (lf 1171595)) (node (lf 16040419495) (lf 819754093865517108) (lf 16040419495) (lf 16040419495)) (node (lf 136354475983000) (lf 14966161468) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956283577) (lf 945837292856688660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 810733705035423876) (lf 98965710602256) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104730989123407855638) (lf 136354072559706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 909804095508938760) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002839868166017318962) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 138548666662936) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 122607492284424) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 115455700910088) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 120952453627964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 12282290311) (lf 1008898681950863400) (lf 12282290311) (lf 12282290311)) (node (lf 63227757764691) (lf 91266445205542) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582389332) (lf 7748398204264028389396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 32439284441139) (lf 1008905279020630068) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 134155384815684) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 828753598149492774) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1116971880478769168) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 138546787287116) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 765703198936973320) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 909824988243640370) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 8855193845887406506012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 7248535560) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722662989) (lf 666609717644263436) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359035) (lf 1098999263142838332) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 7248609348) (lf 1204357)) (node (lf 1826971) (lf 1134992876326453276) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 945832893937762316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 828739301813977100) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143932933) (lf 3408241) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994736881380184383522) (lf 113261241024556) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 64327135158341) (lf 122607492759602) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 828743702276407316) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 1135009369000869946) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057749) (lf 1098989367538212938) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 801734199140040746) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416458905) (lf 756688305382555672) (lf 12416458905) (lf 12416458905)) (node (lf 1116994424628641944) (lf 1008923970718318676) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7852597349) (lf 990889780730806280) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 101159767932984) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155205) (lf 3195219) (lf 1098989367538286666) (lf 1155205)) (node (lf 15100813457) (lf 6715425583125804515368) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468997) (lf 81370236289044) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255348851) (lf 76970512121868) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315234859) (lf 1008900880974118956) (lf 7315234859) (lf 7315234859)) (node (lf 14430134423) (lf 1099000916973879352) (lf 14430134423) (lf 14430134423)) (node (lf 66528440393785) (lf 81371108769812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86321931657363) (lf 9297861653864642740240) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443154611) (lf 138552290541646) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218653) (lf 7248609343) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 93465468239914) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 100065759117336) (lf 14698373275) (lf 14698373275)) (node (lf 137451504287898) (lf 122605479125012) (lf 137451504287898) (lf 137451504287898)) (node (lf 135255904018598) (lf 7248248840) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211559) (lf 8117513249515194957880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3539291) (lf 22541666230281) (lf 22541666230281)) (node (lf 125355869667460) (lf 11274977320) (lf 125355869667460) (lf 125355869667460)) (node (lf 1071978770998050958) (lf 1099000914557960212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 9003001976861882023948) (lf 2007157) (lf 2007157))) (node (node (lf 1695887) (lf 9663963152) (lf 1695887) (lf 1695887)) (node (lf 15973302438) (lf 12080283700) (lf 15973302438) (lf 15973302438)) (node (lf 67626206978123) (lf 111057050353732) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 9003001981259928535060) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 9664299024) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922204) (lf 1098955282677071880) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969249) (lf 990889780730888242) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 981868287690965016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714816837451367415836) (lf 6375899144) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449960523) (lf 1098999263142838280) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 6979895356) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 1035927981128999046) (lf 9298167911833444024360) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102157552558725185994768402) (lf 122606955495466) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 9002776801278559600660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 13087703092) (lf 5570207763) (lf 5570207763)) (node (lf 100617462112403) (lf 12214435894) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191345281055680184474) (lf 122609640030278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 91266444918822) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1134986279256752144) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 1008926169741606988) (lf 31339638497305) (lf 31339638497305)) (node (lf 843811) (lf 909818389160312840) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 945853785531105330) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 810733700471226396) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 134155384815624) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792429645) (lf 747674507984289804) (lf 68726792429645) (lf 68726792429645)) (node (lf 3522875) (lf 111055641034820) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 990902974870536260) (lf 90117)) (node (lf 221199) (lf 10469605404) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630434348) (lf 6789167508031340363788) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 31338833174537) (lf 9297969755648862617644) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 1099000916034355242) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 7748434233061047418900) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 622659) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 138550679928886) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 7248535622) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558077) (lf 91266713419814) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330320810210796666888) (lf 9298167898639304491024) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107974297) (lf 1135030259721961548) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 1098969576328445960) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 97863783481394) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3260747) (lf 1098989367538040902) (lf 1204363)) (node (lf 2214830105) (lf 1080949679992766492) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 122604942589964) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958119) (lf 828739304229896204) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136398098442) (lf 3178869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 64327672045589) (lf 101161445670968) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 909808493555843092) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 5637767203) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286613) (lf 688204) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718556749) (lf 122609640210514) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 828755796904312874) (lf 1056887) (lf 1056887))) (node (node (lf 6107127819) (lf 94568200896536) (lf 6107127819) (lf 6107127819)) (node (lf 67624059232307) (lf 1080987063388209236) (lf 67624059232307) (lf 67624059232307)) (node (lf 2007269) (lf 101159633616904) (lf 2007269) (lf 2007269)) (node (lf 3375389) (lf 101162318069816) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1098993765584797778) (lf 2617319431)) (node (lf 12148121769) (lf 100066832859176) (lf 12148121769) (lf 12148121769)) (node (lf 12249052438445024641036) (lf 122605479182356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7718199347) (lf 76973062258700) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 7315365933) (lf 8265123224305089069100) (lf 7315365933) (lf 7315365933)) (node (lf 15101255833) (lf 122609103093820) (lf 15101255833) (lf 15101255833)) (node (lf 13872496543863466164280) (lf 7748542319452104507412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190661) (lf 7895963147455695224848) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154581) (lf 16643981396) (lf 16443154581) (lf 16443154581)) (node (lf 138553499295900) (lf 134155384815724) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 9003001993354556440618) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025421) (lf 113259898847256) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 14966128703) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 6979878920) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 9003002001051137835064) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061028098951421958) (lf 3375457) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10847144904496058220550) (lf 136350717116456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1974497) (lf 122606687125542) (lf 1974497) (lf 1974497)) (node (lf 68727597867093) (lf 747678908983590932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143082815497) (lf 10469269532) (lf 18143082815497) (lf 18143082815497)) (node (lf 7583670313) (lf 136351522422836) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825608357357961242) (lf 122610311200836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 765703203097755686) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 123154966773776) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675685277862) (lf 963883575726948428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843421) (lf 81368424022024) (lf 1843421) (lf 1843421)) (node (lf 17249018081) (lf 909824986230325298) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 6641584557038233780252) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 122609103093768) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 6567707499954620760076) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 1098989367538040892) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 990907372917112900) (lf 155655)) (node (lf 86441664369572614215221262) (lf 131951865233436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 122604942229516) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 9002776796880513089548) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 7046897705) (lf 8264961094718503436332) (lf 7046897705) (lf 7046897705)) (node (lf 981902380672499858) (lf 122607492431922) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 9002812830075578630164) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 688195) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 12482871354) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51133398294605) (lf 1004418179181199434) (lf 51133398294605) (lf 51133398294605)) (node (lf 68726792364093) (lf 945847188192903206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345582600) (lf 85772107743256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973658265) (lf 981897974504915022) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892547) (lf 93465468026888) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 101159767867448) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7248609350) (lf 872488965)) (node (lf 6509830169) (lf 9298140883638609985564) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211053) (lf 76970512056332) (lf 7584211053) (lf 7584211053))) (node (node (lf 95117487743115) (lf 3342709) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772115115) (lf 981879282807177260) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 1004418177973239864) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 81371108704276) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 123151745450019) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608782356) (lf 16107044940) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 105181121531399715726983244) (lf 1099000918718709842) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007727) (lf 93465468174378) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 6862999526919656341528) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 9298167937122211463254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274567) (lf 101162049536008) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 101162318086200) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1098999263142969436) (lf 4765048839)) (node (lf 15369412777) (lf 102265856147496) (lf 15369412777) (lf 15369412777)) (node (lf 61028197556295) (lf 1004418175557320724) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 8117477196528920117260) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 11611234445) (lf 9298239971626505338924) (lf 11611234445) (lf 11611234445)) (node (lf 2040033) (lf 14966128700) (lf 2040033) (lf 2040033)) (node (lf 136905775554745) (lf 9002920916466635718676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733705035423890) (lf 6862963493724590800912) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424767508531) (lf 138552827412566) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 828739301008310280) (lf 778327) (lf 778327)) (node (lf 1153058960071049438) (lf 828760191998033970) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 33537050976269) (lf 123155503644696) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 91265840758792) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196222757368004648) (lf 111057922768904) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326251) (lf 4698177596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (node (lf 11342766215) (lf 1134999473396219944) (lf 11342766215) (lf 11342766215)) (node (lf 131956429406352) (lf 945847187588923430) (lf 131956429406352) (lf 131956429406352)) (node (lf 66528305913909) (lf 765693305077186580) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956877) (lf 92364614205475) (lf 9731956877) (lf 9731956877)) (node (lf 167133283975208) (lf 1008905279020564532) (lf 167133283975208) (lf 167133283975208)) (node (lf 121510733439131) (lf 7248535620) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 9002812839971183280166) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 79170474967056) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 119852807913548) (lf 1515577) (lf 1515577)) (node (lf 1843361) (lf 81370839941128) (lf 1843361) (lf 1843361)) (node (lf 3195139) (lf 97863783186482) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 756690504942682140) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 122610311200776) (lf 55531042086981) (lf 55531042086981)) (node (lf 1126030764498567338) (lf 7453151215494289850380) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 1098993765584617532) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 120953259130948) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 981870486714155036) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 76972189859852) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927759) (lf 801717706734059532) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (node (lf 12349415590) (lf 8855274919476792344620) (lf 12349415590) (lf 12349415590)) (node (lf 51132995625029) (lf 1004423675128807474) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980596) (lf 7453313349478921994260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376620322962) (lf 131953878499386) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398229021) (lf 122609103339594) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 1098969576328986662) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715631349909) (lf 6641584554839210524696) (lf 101715631349909) (lf 101715631349909)) (node (lf 833265998702641304) (lf 8265123242996786741326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1089999768121016514) (lf 97861098684424) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 101162049568824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 990902975675990090) (lf 4630618117)) (node (lf 15100813469) (lf 8855211866882985787432) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 828743701672427540) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 76972793757708) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1135001672419475500) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 122607895380024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 945837291111743508) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 85771570872336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 123159127523406) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 122610311331932) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 909820588183814186) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 8264952076524132401176) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 9298240000213807661152) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 115454224334856) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 909828286778523704) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3440987) (lf 13745036271623) (lf 13745036271623)) (node (lf 15369412741) (lf 9297996775047603634216) (lf 15369412741) (lf 15369412741)) (node (lf 12322920488879339913230) (lf 122605479460884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 9002956940865608237068) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 16040419471) (lf 102266661453876) (lf 16040419471) (lf 16040419471)) (node (lf 1794139) (lf 134155384815676) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 9002956945263654748180) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 138553095848026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 990868890009567240) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 97861098766386) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 83568521478168) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658617006051033448476) (lf 122607894986760) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7449976939) (lf 1098993765584617480) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 6979878972) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 15503646887) (lf 1080956277062533160) (lf 15503646887) (lf 15503646887)) (node (lf 63228026216531) (lf 122606687420454) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 8117333085738890510356) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 1135001672419401772) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 1080962874132299828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 111057050353734) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 91264028999718) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1134986279256686608) (lf 14429905047) (lf 14429905047)) (node (lf 31339772715033) (lf 981902372551442508) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 828753594659684360) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 909824988512075826) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084556) (lf 9297915703657241051164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 14966161416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930637) (lf 666609717912698892) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 7248609340) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 134148204068932) (lf 1597573)) (node (lf 1237135) (lf 7896134290838605381660) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 828739301948194828) (lf 1974511) (lf 1974511))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 11543412780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 46734814781461) (lf 1099000916571226162) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 828743702544842772) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496403) (lf 16644595832) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864371) (lf 8265123232001670463546) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555767837) (lf 1099000918181838922) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946164) (lf 801734199408476202) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 828750302635278484) (lf 756688305919426584) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116994424494424216) (lf 1117010363385823316) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 7047258181) (lf 97863514603528) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 909828284765208632) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3277139) (lf 1098989367538319434) (lf 1220741)) (node (lf 1008894837687255184) (lf 98967321215016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 51132458639373) (lf 122605479100436) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 909804095509397516) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124898317) (lf 1116987273641623596) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650839) (lf 6375899196) (lf 16577650839) (lf 16577650839)) (node (lf 70926621122665) (lf 1098959680724041748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516071190675) (lf 6862945479326081286160) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 14362001492) (lf 134702322573461) (lf 134702322573461)) (node (lf 138553499295962) (lf 7248609375) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105583) (lf 93465736675370) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 819738700702728216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451504222362) (lf 14965850175) (lf 137451504222362) (lf 137451504222362)) (node (lf 66528037642343) (lf 134148203708424) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 945857083797553208) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3178845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125356406538372) (lf 117659019165736) (lf 125356406538372) (lf 125356406538372)) (node (lf 1843407) (lf 1004396186532397094) (lf 1843407) (lf 1843407)) (node (lf 68727597867123) (lf 76973062553612) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 15973302414) (lf 117659824472116) (lf 15973302414) (lf 15973302414)) (node (lf 67626072694859) (lf 122609103093828) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615723) (lf 81371109064724) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 747678904554258440) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050873) (lf 97863514685490) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 1008889885857841176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 14965833736) (lf 516155) (lf 516155)) (node (lf 7449960491) (lf 7248609288) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 7248330812) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 1384489) (lf 9298239969427482083368) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 1004423674591936554) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 6789203541226405904404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422740499) (lf 98961684070435) (lf 3422740499) (lf 3422740499)) (node (lf 133602945179827) (lf 12214501430) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675162) (lf 120952655151174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 91266713354278) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301641) (lf 8265105194513416765456) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279119913) (lf 1080983764853276748) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 945847186716147720) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 9002956961756329164850) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 8855247889082935050268) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 666609717040283660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792233005) (lf 747674508521160716) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178813) (lf 120952453644356) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 111057654333508) (lf 155653)) (node (lf 516123) (lf 113260167282716) (lf 516123) (lf 516123)) (node (lf 50033081294923) (lf 828739303625916428) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824868412175078228012) (lf 765688906493804556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092909203) (lf 1004403883919212594) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 8117369114535909539860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 1597516) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 1008906378532192310) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817037) (lf 14966161478) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 1098969576328708134) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598996) (lf 6198808653873847435288) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297269) (lf 1135039055815114828) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 801734195516096520) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1098976173398753330) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3293515) (lf 1098993765584617542) (lf 1597579)) (node (lf 2214830097) (lf 1134992876326518812) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 76973062479884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958095) (lf 828739304498331660) (lf 1958095) (lf 1958095))) (node (node (lf 81000834017453136196747268) (lf 3228021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431499) (lf 136350985551916) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 122607895101496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 945837291111677972) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029701) (lf 138546787221539) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325524332597) (lf 14362001484) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995575837) (lf 115455969452114) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056879) (lf 828755797172748330) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 774702703892070424) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 1135030259721961556) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 909828284765110280) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1098979471933341752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1098993765584830546) (lf 4764803079)) (node (lf 11611218053) (lf 7896026211044618059816) (lf 11611218053) (lf 11611218053)) (node (lf 12249124504285601153036) (lf 909808494965243924) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 1098955282677530636) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 7315234829) (lf 8855446056262632734764) (lf 7315234829) (lf 7315234829)) (node (lf 2040023) (lf 122609640030268) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259417144) (lf 8117477200926966628372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626117) (lf 8043537100045640073232) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296319124) (lf 16912449620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 666609712007053320) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 93465736970282) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 10201235480) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 76972189384712) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860044900) (lf 7248314376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 101162318364728) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098951421956) (lf 3408225) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 88859811120682653817520134) (lf 138549740404776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 91265841020966) (lf 1843345) (lf 1843345)) (node (lf 68727597867061) (lf 747678909252026388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 10469531676) (lf 1140957193) (lf 1140957193)) (node (lf 7583670289) (lf 138550545711156) (lf 7583670289) (lf 7583670289)) (node (lf 104576584825608357357895706) (lf 6979878975) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 765703203366191142) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 131951059927056) (lf 10268893319) (lf 10268893319)) (node (lf 1107986675685277846) (lf 981897974504865868) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304993) (lf 909808493555515400) (lf 15101304993) (lf 15101304993)) (node (lf 1157563659344281824) (lf 945853783786160178) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 88521223348365) (lf 6862945485923151052828) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 115455096930312) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (node (lf 3506485) (lf 990907372917112892) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 115455700910148) (lf 155659)) (node (lf 1319067) (lf 136349911810076) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 76970377863180) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 801717703512834060) (lf 7584211047) (lf 7584211047))) (node (node (lf 42332338626571) (lf 3244397) (lf 42332338626571) (lf 42332338626571)) (node (lf 7046766601) (lf 102266124582956) (lf 7046766601) (lf 7046766601)) (node (lf 1089988771729391762) (lf 122607492448306) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298276040563618513076) (lf 828743699323617300) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 1597524) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620331187) (lf 113262180548666) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 68725718605909) (lf 1004423676739420234) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 990883184466690086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101715094462613) (lf 702645109854011416) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614280873) (lf 1008919572671791182) (lf 136901614280873) (lf 136901614280873)) (node (lf 1990891) (lf 93465736462344) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 909828284765143096) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 134148204101702) (lf 1409359877)) (node (lf 6509830161) (lf 9298167905236374257692) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 765693306889125908) (lf 51132458688581) (lf 51132458688581)) (node (lf 70926084186217) (lf 909804095509331980) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293049483) (lf 3252619) (lf 95118293049483) (lf 95118293049483)) (node (lf 15771984011) (lf 1008900880974053420) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003847) (lf 990893079467360312) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1098959680723976212) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 5756068777307456864272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530132) (lf 16643981388) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 105181121531399715726983196) (lf 120953259155548) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007711) (lf 93465736609834) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 98966247473176) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 9150593986731289870426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 101162317971464) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1098979471933358136) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 134148204101736) (lf 11208351879)) (node (lf 15369314437) (lf 837761895305265192) (lf 15369314437) (lf 15369314437)) (node (lf 43435743043599) (lf 990873288258060308) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 909804097522712588) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 11611226252) (lf 9298276000423524368428) (lf 11611226252) (lf 11611226252)) (node (lf 1843353) (lf 7248273468) (lf 1843353) (lf 1843353)) (node (lf 16712130745) (lf 8117513229723985657876) (lf 16712130745) (lf 16712130745))) (node (node (lf 810731505810817156) (lf 94567664025616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93694038668630720082395158) (lf 123159932829786) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 76969840574472) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 828760192534904882) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 131951596797976) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 93464864047112) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860044840) (lf 1098989367538040840) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391789) (lf 111055641018428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 15503532199) (lf 927833887852838952) (lf 15503532199) (lf 15503532199)) (node (lf 1728595) (lf 1004418176765280294) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 765693305211404308) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10805715085) (lf 11543085091) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862324903952) (lf 1135006070465986612) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 138003542139083) (lf 14966161476) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 828753594928267302) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1008885487811264528) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 123151745450060) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 81371108376584) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1098976173398458418) (lf 3219847) (lf 3219847))) (node (node (lf 720662262378037388) (lf 8043537106642709839900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565911115702338) (lf 6980100104) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 62129722712141) (lf 7748299120674179547148) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506487) (lf 120953259130940) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 120953527566404) (lf 1106053)) (node (lf 1269911) (lf 1008892084881031196) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 122604942311436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666995278) (lf 9002812825677532119052) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42333143965709) (lf 3211631) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 9297996777246626889772) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 122607492726834) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748852) (lf 7748461254658811691028) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 111057922941002) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 1098969576329019430) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805780629) (lf 6862945483724127797272) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740264) (lf 9298167932724164952142) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1876069) (lf 909824986230177800) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 101162318004280) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 990902975944425546) (lf 4630683653)) (node (lf 10805780625) (lf 9150359772062875484200) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 1004403881905946644) (lf 51132458688525) (lf 51132458688525)) (node (lf 17181843694) (lf 76973062193164) (lf 17181843694) (lf 17181843694))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009387) (lf 963864884029325356) (lf 4094009387) (lf 4094009387)) (node (lf 12618104422856248573974) (lf 101162318291000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 990873288056537108) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371454885892) (lf 702640711807500304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025331) (lf 131955220676686) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709890977949) (lf 1098999263142862940) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 945849385739649066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 8855247886883911794712) (lf 12550627467) (lf 12550627467)) (node (lf 102816283967642) (lf 9298276037806919712880) (lf 102816283967642) (lf 102816283967642)) (node (lf 16040911015) (lf 120952453562376) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 909828287046959160) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666164743) (lf 3473755) (lf 22541666164743) (lf 22541666164743)) (node (lf 98967590600836) (lf 11274911784) (lf 98967590600836) (lf 98967590600836)) (node (lf 16040714443) (lf 81371108990996) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 990868890815528972) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 16040386703) (lf 12080218164) (lf 16040386703) (lf 16040386703)) (node (lf 51133398278219) (lf 6375915588) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018041) (lf 990873288862040084) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910035) (lf 102264245534736) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730988573316399126) (lf 131956428636256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827023) (lf 76972793364488) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 97861232984114) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 1008889885857775640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658900734477227950124) (lf 6375833608) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315742795) (lf 120953259130888) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 7248314428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033385995) (lf 3228003) (lf 5033385995) (lf 5033385995)) (node (lf 15503515783) (lf 1116985074618368040) (lf 15503515783) (lf 15503515783)) (node (lf 50033618214931) (lf 122606687453222) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582258228) (lf 765693307493105684) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1812111379) (lf 12080021539) (lf 1812111379) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 8265105214304626065460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 122609103093830) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 909818389160493094) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 7896134284241535614992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136297) (lf 1008923970718318668) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 91263491948552) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 9002920932959310135346) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 134148203733000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 9002677717688710758412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 134148204068924) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 134148204101700) (lf 1138823)) (node (lf 1826967) (lf 963856087936303132) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 990868890211549196) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7453313345080875483148) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 117659287601196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 122607895019576) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 9002839851673342902292) (lf 8121147479) (lf 8121147479))) (node (node (lf 29138736029715) (lf 16912449571) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661834773) (lf 9298140900131284402234) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057741) (lf 990907373118521426) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946140) (lf 9002812842170206535722) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1269787) (lf 8264898033328603856920) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1135024762163740756) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 97863783038984) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 945857082321043512) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3342675) (lf 990907373722501202) (lf 1105927)) (node (lf 319523) (lf 810740297540993064) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 81370236354580) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 945832893065232396) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 3375485) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477723179) (lf 1135001672419541036) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951382) (lf 14965833788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 945837291111759892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 92368640737296) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622741) (lf 14630469716) (lf 12416622741) (lf 12416622741)) (node (lf 123160135155868) (lf 14966161512) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105567) (lf 1098971775351947306) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 122609103093823) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454243881) (lf 111055641018376) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 9002956965054864048184) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3244381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125356406571140) (lf 119858042454056) (lf 125356406571140) (lf 125356406571140)) (node (lf 1974479) (lf 1004400584578973734) (lf 1974479) (lf 1974479)) (node (lf 66528306159701) (lf 1098955282677825548) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 15973269646) (lf 119858847760436) (lf 15973269646) (lf 15973269646)) (node (lf 50033349713947) (lf 115455096930372) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 1098959680724336660) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 9664364560) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 765693303332175880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 97863783120946) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 1080947480969510936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 6375915528) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 134148204068872) (lf 8255266891) (lf 8255266891)) (node (lf 3309875) (lf 990902974870536252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 3825541159) (lf 9298275998224501112872) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020455122562727954) (lf 122606955855914) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 801722101559345172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (node (lf 102816485367955) (lf 123157516910646) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029609626) (lf 122610311200838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 909818389160558630) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 18143619751945) (lf 8855401004873196158992) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279119897) (lf 1135026961187029068) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 990883183660941320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 990889781536456754) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 100066027552796) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 1004384090159480844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630630988) (lf 8117315066942334484492) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277117) (lf 6979895364) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 111057922768964) (lf 286725)) (node (lf 188431) (lf 10469670940) (lf 188431) (lf 188431)) (node (lf 58829174317131) (lf 1004403881369075724) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623227781164) (lf 765688907030675468) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13624369291) (lf 3342697) (lf 13624369291) (lf 13624369291)) (node (lf 57727112241161) (lf 819749695282135084) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 122607492366386) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205941) (lf 801722104512135188) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 1116992771199696950) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 134148203995206) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 909818391173873702) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428896601853558792) (lf 6641530511643681980440) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 1135043453861691468) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925351) (lf 93462515236872) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 1098976173398786098) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3375437) (lf 120953527566406) (lf 1597587)) (node (lf 6509830173) (lf 8265105201110486532124) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 122604942622732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 9002839847275296391180) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098436) (lf 3277173) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129205167038635) (lf 138550008840236) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308438262509879364) (lf 909828286174543928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130775) (lf 990873288056471572) (lf 16712130775) (lf 16712130775))) (node (node (lf 46730922074117) (lf 1008919572671741987) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864341) (lf 14630469708) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 122609640243282) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 93463052255274) (lf 1056863) (lf 1056863))) (node (node (lf 85232590957988797898440714) (lf 774702704428941336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67623924949019) (lf 1135039055815114836) (lf 67623924949019) (lf 67623924949019)) (node (lf 7449944167) (lf 945857082320945160) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 990893079265853496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 120953527664732) (lf 2617368583)) (node (lf 15369347241) (lf 8264961092519480180776) (lf 15369347241) (lf 15369347241)) (node (lf 12249124504285601103884) (lf 1004413777510744084) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 76973062275084) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 3539325) (lf 5301723147) (lf 5301723147)) (node (lf 59927477723149) (lf 9150593961442522431532) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761433) (lf 120952655151164) (lf 1761433) (lf 1761433)) (node (lf 13872528070710125199416) (lf 909808495569223700) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6641530511650192507012) (lf 8264898028930557345808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 747674506507681800) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1098971775352242218) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 117657945423896) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 122604941836296) (lf 68723570860077) (lf 68723570860077)) (node (lf 108807751488355205487820840) (lf 134148203773960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260715) (lf 1098979471933636664) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 92364614500392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1974417) (lf 122606687141926) (lf 1974417) (lf 1974417)) (node (lf 66528306045013) (lf 6567806583544469602324) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2214731785) (lf 13087506460) (lf 2214731785) (lf 2214731785)) (node (lf 7583637521) (lf 98961684267060) (lf 7583637521) (lf 7583637521)) (node (lf 121510733439179) (lf 6980100164) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 801732000116785190) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 136349106503696) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685179542) (lf 1008919572671742028) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17248821469) (lf 945837291111350280) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 990889780730953778) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 92369446043676) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 122609640030216) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 666609714691473420) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 115455700910140) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 115455969345604) (lf 548875)) (node (lf 1319063) (lf 138548935098396) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 76972189843468) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 801717704049704972) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143932939) (lf 3260781) (lf 42333143932939) (lf 42333143932939)) (node (lf 57728185999369) (lf 837764093791649836) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 1004418177570586674) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863540) (lf 828743699860488212) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177462849682) (lf 12482936890) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51133398294557) (lf 111057654333503) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 990883184735125542) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893333) (lf 8855139800492854706200) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 8043744299713359953998) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925315) (lf 1098971775351734280) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 945857082320977976) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 8117513259410799607882) (lf 4630585349)) (node (lf 10805813401) (lf 94569274638376) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710789) (lf 801722103908155412) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194665) (lf 945832893065166860) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321394720901) (lf 3375481) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167022219) (lf 1080958476085723180) (lf 129205167022219) (lf 129205167022219)) (node (lf 47834326425623) (lf 1004423675531460664) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 81368558632980) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 83572547584016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716799950966136852) (lf 16912449612) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 105181121531399715726917660) (lf 122610311299164) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974959) (lf 1098971775351881770) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 810731500911099928) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 9298167939321234718810) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927751) (lf 4563894280) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 7748542339243313807416) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 12148121733) (lf 8264979106917989695528) (lf 12148121733) (lf 12148121733)) (node (lf 12322920488879339946054) (lf 1004423673115541524) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 909804097791148044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187983) (lf 3441023) (lf 1187983) (lf 1187983)) (node (lf 11476983951) (lf 100067638165556) (lf 11476983951) (lf 11476983951)) (node (lf 2039961) (lf 7248535612) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 945837292588253204) (lf 17249018101) (lf 17249018101))) (node (node (lf 810733704834072708) (lf 774698305845559312) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 131956025983066) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 76970377445384) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 828760194950823986) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 136349643374616) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 122606955347976) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860028456) (lf 990907372917112840) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178801) (lf 115454224400444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 100616656707719) (lf 963862685006069800) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618231379) (lf 1004423674323501094) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 7453250299084138692628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87970662170764) (lf 11543273516) (lf 87970662170764) (lf 87970662170764)) (node (lf 1466419) (lf 927840484922605620) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 134148203995204) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 828753597881057318) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1080943082922934288) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 136347495596108) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 1098959680723648520) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 97863783202866) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 8264898035527627112476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868503918561476612) (lf 14966128648) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68726792478797) (lf 8117234002149041668108) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522871) (lf 120953527566396) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1098999263142838340) (lf 1138821)) (node (lf 1269903) (lf 1080949679992700956) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 909804096918732812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 828739301277106188) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994520700901422022666) (lf 11543347244) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 51132995624981) (lf 97863783407666) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 8117396136133673811988) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 16643981347) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 138550948364346) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555767885) (lf 122609103372362) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719069) (lf 801734196724121642) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393365) (lf 92369177608216) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424628740248) (lf 981902372551442516) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315726437) (lf 945853783786012680) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1098979471933276216) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 111057923014730) (lf 10000375941)) (node (lf 15100813465) (lf 9297933724652820332584) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710733) (lf 81368088805396) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 1098955282677465100) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 981879282807242796) (lf 3020251149) (lf 3020251149)) (node (lf 16577650899) (lf 122607895412792) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393833) (lf 81370840334356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371656237060) (lf 8264843985735028801552) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170901) (lf 136353267253326) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 1099000919389798492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 990885382684442666) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 9297969744653746339864) (lf 14698111115) (lf 14698111115)) (node (lf 137451504287914) (lf 14965792776) (lf 137451504287914) (lf 137451504287914)) (node (lf 16577781927) (lf 6979813384) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9002920936257845018680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 13745036271621) (lf 13745036271621)) (node (lf 125356406571176) (lf 113260972589096) (lf 125356406571176) (lf 125356406571176)) (node (lf 13893197967) (lf 122605479493652) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 990868891083964428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 774698305241579536) (lf 13892706439) (lf 13892706439)) (node (lf 11409866894) (lf 113261777895476) (lf 11409866894) (lf 11409866894)) (node (lf 51133398278171) (lf 14965850180) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315284664) (lf 990873289130475540) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910023) (lf 837748700628860944) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 76973061799944) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 945853783786094642) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 927825091759816728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900734477227950108) (lf 14965768200) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315742763) (lf 120953527566344) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 134148203774012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 127005875298439) (lf 1134999473396285480) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020456222141603906) (lf 1099000915765919782) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 765693307761541140) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 102266795671606) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675210) (lf 115455096930374) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 990883183661121574) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 1080943082922999824) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 1080981565829988428) (lf 66524279136281) (lf 66524279136281)) (node (lf 843843) (lf 91264028819464) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 945853785262669874) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489035404) (lf 98966515908636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687948871) (lf 134148203995144) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722466349) (lf 6789149493632830849036) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 134148204101692) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 111057654333510) (lf 1204359)) (node (lf 1826959) (lf 981870486714220572) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1004423672578670604) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 7748461250260765179916) (lf 1958123) (lf 1958123))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 119858310889516) (lf 12550774955) (lf 12550774955)) (node (lf 64327672045637) (lf 101161445654584) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 81368424349716) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 16912449603) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325524299827) (lf 9298167921729048674362) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555702301) (lf 1004423677276291154) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105000128732) (lf 828755793951522858) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3959660571) (lf 8855193843688383250456) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 1008926169741606996) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1098976173398310920) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 990893079265837112) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 990907373990936658) (lf 1006706695)) (node (lf 352291) (lf 9297969753449839362088) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 122605479165972) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 990868890010025996) (lf 8255332435) (lf 8255332435))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403964941) (lf 8265105209906579554348) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843415) (lf 6375915580) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515496) (lf 81371108786196) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321931657349) (lf 756683907336044560) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187381) (lf 15033172052) (lf 16443187381) (lf 16443187381)) (node (lf 1135030266232520860) (lf 134155384815720) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 909820590465564714) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 837753099212242968) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 122609640030271) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500754985) (lf 115454224400392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 990893080071340088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3277149) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 1695889) (lf 1004403883113906214) (lf 1695889) (lf 1695889)) (node (lf 68727329415253) (lf 1098955282677858316) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140973581) (lf 13087473688) (lf 1140973581) (lf 1140973581)) (node (lf 130853293572238) (lf 123157382692916) (lf 130853293572238) (lf 130853293572238)) (node (lf 67626072694811) (lf 122609640030276) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615675) (lf 1098959680724369428) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 117657408552976) (lf 3691175943) (lf 3691175943)) (node (lf 135801968418983) (lf 138555109113976) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 828743699054886920) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 1098976173398392882) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 1134990677303263256) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 14965850120) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 134148204101640) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 111057654333500) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 2751782921) (lf 98967589650476) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222074355730) (lf 93465736896554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320629) (lf 801722102096216084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (node (lf 133603213615283) (lf 131953610063926) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956382669815962) (lf 6980100166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 945847186716393510) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 8265123208911926280208) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 1080987063388209228) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 91266444738568) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 990889781804892210) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 102265050841116) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 765688908842614796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824881924623630630956) (lf 747674510937079820) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309885) (lf 7248330820) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p34239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c25e506d81a241b2213c3e7084d10a61f38428891f0fa424744ff8aa213fa27dc55109f513e62a884f889fb154427e506187ce41828a7c3e9229d43fe2d190fea36306148d7c8670f3b22cc3ce45b584f216d416d51ad89d608823d7c7af041546ae01a83f2a35304d48d3d10d07e5212e436884a8fd722cc3f551a58c3618d28d1c1ad03d9468633b919f87e6467640788a8a33703dc8b451998f2a22a28cbc74b05aa08828cac6eb0dca0c4a8c9c0d501a200a21f9c3df07e5464600d858504b1463e0b38364a0ab06d482a518d85c20b8c4b2448d87d212328c5c19f03ad402e24e900aa313129424e900ca30f06dc0658220a30b1d5c2a5917f08de213c42888cb1182218c422855d03f612ca8c1c7570a3645cc8c0c22710de075c3d5c8050f5545fe0d286e308de138a8bec235033545ee37583b6a2f30aac1db45618a8e158230cc6190c2e164a8bbc5470eae157435f917590ce22c645988b0a2e7151c113851b0ab945c68b8899706ee290a8b8c37f06ea26e28b7c0b303e945ae8b58b40a2db36dc6aa81cb1ad545ae5a3846f169d3946217843d1ca1410676c9017093641028b4c3df006a04cc88683f2891b1954246515ba2b6273a8a3d1471419459e0d580ad03d945963ae871aa2c73164695849b19e13fae7568feb09363f5a246c115091938be7178de7093638a28a3d147154945862c5802104f1457e1068215033545762eb806d0afa0a6c43d87cb90061f2a8adca6306e62c028acc213043a066a8abd149045e08540f851558216123a8a9c5530a9e13428a8c029055206d41dd514f8aa2154c244514d8b6e16d43a5514b853e0eda179c24105e54526117819aa28f0f1458a514587d2042c24651438dd60ee2865c75d219545061f4848ca27f16ac02285cb00c244f6442878390c21e0a89dc6eb077544e60d681f2a26f17a404482b0a26b1d3c332870ea267168c19c825c9c0b44cc70282b91c6944ce16182b51c1141a61609068a263166c2e5512f85b244b6311861f0b250fbe1ef83eea25308fc036829ca24f449c8948e3f085e395a894d127225210b4721512b8b360fca894c433224f393c72584391c75448e8359123159e44961bb8ae2a24741ac4d64b858076051a5bdcb7b170a141c5bf5121851a09fc6ff511f9b020a046ed511d886a10c480a511b8066445a88cc23f00ee0a7288bc59f07e9203e430880ea22b168c346479590c21e52889c03904a9444601c825ca21f0f7c21d81cd215a431c886c8110f2f200c3cb4dcf9b9e376424c8dc0a21710e421d8d56a213161c2c486f6a20f04ac0eb51058e8209d416f5103917e230444c51018a8e1d642af4721816602b4390804d005143fe1a190f0a1fb16743838604a1f71f543c850f981821d6c3a550f780ee0a6a3eac8b90fa943d687a85f50bee2e0a87acaad0be62b22879c33d21e300ec12d50ef822a12421a8c3dd06a143b63be8808a1d700bc1f84307805241ec1838364a1d30b2c873c03904b1439603f8424a1c706bc0d58424a1c3154c83e80290352088286fc5470abe075486ec86521b723043d240c18dce1b942c940bd817a005c06050d980fe109a86bc6e90a6e1c7286ac1a109c9434e03f8428a1a314dc38f486b90da21aa867c037213600a2866c6e3034a0eb2865c6170e95432632a8115061d07de32285930d4a1a420fac1f5041a07da85dc57d21761812863c321094a03dc09a50c586e62be2861c5b3009610023bec8bb0ef9430642188cb0f3142fe3b48806a17b15f485dc889117221c285cc7070add42de1f890b58c0a42ce405888d915a2232857c7070cf11f0685787c08ee71dcc4538678a1631acc0b98364903f207c857c8b9100d42b62d08035094a0fd2855c49d01f204d2854c227041615743d688cb10c51e4e44b8792a14f1394105885111821eba852c79f10da22d2850c61b05b9054637484fa8297054400c814a8c0f01f405b460387ce42822b7c6070ade180a851d0a30326051a851d09b044206340a350a18bd20224213509f9f2a0a4477d509d9d5a0cfc74650998de60eda003c007000a426284dc107020a0882849c33d052209523dbd0930f6d413e2aa862508b11c860ef81e5015a0884082904e8e3f1c7c39b8720a09f02e401481df03ca413a833c33b20cd426631e82f2a12f059c1c1819a9037218440d508ba1161f02409c8b9103d1da63b48812a12b204c849c8b910f9424645c87c090ff175c2ea8f3290771dcc41d48158b560ffa3b6c76d10fd1f6e3b987da8faf1db440a47b98f7222ec3eb508f8eee1f22846c81f211722e4444482591761ee23bbc777104942263dc88bb0f85421e45c87b6a10b1f643e2c8ad0f89420e2d685caa103042c0a7507f90d21e3e44f878ea0fb05b40b88028a0f705bc0b58028a0f305940b18028a0ef1ba40d784faa0eb17ec04b8444a0e71fc446588bca0e30ccc837c109061d41b639d869585420b6a347c6950b061a3a835d06b06fa0dc44dc506b96020dbc4e75069858a0adc79650678212192c1875065841e08540f95063a0c63e7c2188fb0a0c710d421d8f9aa0c306ac0d78428a0bf417c7da843d1f35417e21b84311f45417621e8fcca0b7084410b81f2a0b3127c2498fbca0af415c71a843b1fdd415e21e84391c61415639b82a50775414e39b9051835a0ee2827c04f0441) (ReplayFast.packedGroup 6 0x10c132526d8c4a49b2944c21b06d14a1e2359285a30e0364312913708b14a0e090822303ad43ae11390ea8f3706141d687f30f351ea63d481d6a5031cfc35686b3228a13ea93fc45124fb20c443450cd85e2433293dc519045649e293ac16124e949e68da9277a24a1c3a93ac54b07b61a84178835124e71fbc43d515b8ea6456a938d19305b949be1f483e709f149b606c82dca4d706b40f852698d420d42930d2610311499e3d28834a4cb06cc11052638e721cec92c47a98f521fda463c19f0dbe231c0ec52618f3a1e823d7c7af03ad497e02c92248abf14842af525d875e139440187f6a4b71db43da525784d20b6416b874524ad44ae315912aa4b309a416e925784360d9a92ac29f230f03648c35253814249463c68810a49f1db4404524d84be0a4a925d125236948961138123244a45ca924c1af0a6a07ca923c5810b1a1a4291bc2a5246d49164238866a487048c0ea524190a2219291fc5a30d2148f63a091d2a477210c4318560a47309c491bc303005148d611880b301dd44ee14f913aa467033c0775231815e4382917c15702aa0bcc3ed8770a3f7067c8fd522d835206ac01451fb879247ea915c851105d48a60d6913aa44f1584912d1af0315488e39c873f0e394886052860511271e34449521f8eba18d290ec82d08a1486e355874aa433193c3a5521780760972900c1ad2401485620b87770f59484e01980a4a4231bcc1dd520f8dd214cc38e520d853e474c10b913aa4171e3c434855aa4131d748d2520790c6156a902c7532369480e14f87370e760eec10b91d2a4030a7c8e991ff8e820eea8fec19f23f71b7c1d751f9827e04e401451f784d247d61b3821b214147ce2b091af031144ae3ac912b236547c616b82dd0c3e0ac28f7c23523ba47b610d819aa3d71b8c20284e4a3d30a8c2f551e7a0f60d9a8f2c6f509fd478e0918184a3c302c40558028a3bf150c27e51dd846a03ba8edc60f2381476601b80b8a3af1bbc0d883090779475606791d3853e0b6a8e3c5f30ea214a40d086dd080a1c448e384e48f5f436c3d748c78e221eae3d588c6a3a3069427251cf82ce0d9a8e6c7530a3a17ec8ad51cb835e13f28e4c60f08a1471e40188c4a38b033c16d51c3819e46da8e0c0c508a146fe03f80bea37b076486e91b4a3771d9c40351b9819e0a7c8dbc61b05b5461e31282daa30b20ec406517f8dba138a8aec8470965456e8da912b8e22449644b8864a23b203c3d647cb8f961ec288dc77910c5445e1058876a21f16848d050f78dba215a875c75321bf14848da50d58fee1d4c290886b236902de30380b72197034416b50c78c360b6285bc1150caa0c42854c015003e053a390c0370e41235611f915c91a7151c85448d187be42da467c69d2309233611390de8abb1d5c2ae48cb8aa2461a464c54922fd230621b911c917f10f488d48bb805e44aa45cc6e7219522ce1b79124915b45c48ad48a787be445a44fc3df21d521b601a910e90c3177c87b48578a92435240ac3e11029201601a90c6853308fc14c429d847e0a7214dc23f0535106e1f1841a87f70f841fd440187c210021a9c3dd06a5099611e826484c708f41314261847a0982133c23d04cd105e1f1841686ab0f741aa434f87ba0d3a1a6c3dd06990eae1ed83aa852f08fc14b42f584820bd21f8c3df07e10fb61ef83ec87eb0f7c1fa447b87ca11ea1fec3e107f90ffe1f083fe88ef0f9423b447f87ca11fa23cc3e508f113962a484e488a3153422847a5900a1e923fcc8050ff11fbe40287ee841721b410547a990da1ea2415c86d105520ce4368832900721b442b479f90da1e7a009c8030025200640188008f1b200c3c6478590061e123efc8030fbd1dd643087748f1721843c5489d913e2272418c89f1061210645988408fc722cc3f148479166211a44bc8c1117d21464608850907f230441f4829918220a23f9c8c10fe51f8646087e08f9b23043e64873919621ca3bcc8cb0ef1213e465884e9087232c421482d919620b23f8c8cb0fe11f9e46587e6912b225c453485f912e217a3fec8970ff9069e45681a690bb22b442e4821915a20823e9c8ad0fa51e2645687888c2b22ec30a47d191761f423d9c8b90f651d9e45c8766906f22e441b473591a21cd243dc8d50e6921e6466873490ef234c39a4875919e1cd2439c8c90e69185644a86148afb21dc2be487190ea15f23dac8730af91ece438857c8f6321ec2be47ad90f215f2105c7b304151e963da820a8f431ec410547798f5a082a0d3c7a1034d004e3bc80128eeb1dd400947718ee2004a3b7c76f00251dae3b580128ecf1d9c009455f844e151c2af886511821e940cf81d7117e1b7c387886311961fc419083ac87630f6c1d843a987b60ea21d6c3db07590ebe1ed83ae89c7152427144b18a9612c2259c54b096512d62a584b4889f153422744538a9a114a20ac3e3082910661f1841888270f8c209447d87ca11f28dac5470ab915662a385588ab7151c2ad41518aa205428aac3e922a946ce1169100a233177c88c510581aa4412871c3e721c543961f390e4a1df195487750d387ce434a856c3df215943361ed90cca1b30f9c86c50c387c2430a83bc53720ed424e01d909288b3155422c44f78aa213da215c3e7085510961f3842488470f9c211448987d21222248c3e90921122e1f4848a897b)) (q (ReplayFast.packedGroup 6 0x10b467453d788620fd29e7c32519954ee6045854f042608642a893b8944b289469185530aa215542128423004616342485375a6ea2042512c5510aaa28948728c22944b084c10c808b279e07cc69e93cf1a5e4f5c5b9855119961c2c0e88a2508de28aa9ebd3d7279f4f3c62993ef27da022c3a1873d0e360b349e952218df234f40de80c924414fbe2a785510a754fb62a88555011217a421553eb8c960c429e7cd3d27d633a401880f907ca126c9e788bea7d7072c66553e9807a1d9a257c4af095a11342259116a7cf4f1c69153e58df214ea9e6c0f9234e04ba064cd3d19d24f342178d12818f031c0648766a7c7168c88853e1a1ca344a9efc5530aa24ed29eec43b07e94f6e084814ca7b304cc8ccd1990cf14f5e3a1873d0e394f5634284d0a7a3192c34950b5842608640f84b898aa2155487284230c06308c2e88c7d1a7a0afc68083e10b3e4f3485a88be96e7153c2a9855117124f446978b731752142c5ba4b739a5e154c2a885170a062dca9e9c03b26554f465c48ce927a215442a7853d0aa607ac6118d3d087a2c925c4cce91712344c2a993cd16d12e262a88553172e15545c4840516d14f469e58c52a79f443409753cd8aa215548728c23087a34f29e5c4a5093634fc9dd8d22a7931ad426853c78aa615449db53c582122e129e1c6d722a54f0607b9169277f05dc8a953bd894a126c6158c1b277719248a753b983da14f29dbc10b09154ed61f490eea76720243b688110f0a16ac02285c905ca017a555cab3155a141c55553b18ea61c4a9d7ca250a0e287a9d6c6f503720eea9d5c5d5268f167c9a353a98c821b7c17a455d8a8e1464331855d274f45d436053a5870e0d9a87dd0fb05e94e8e92785c8a6270a3498953a18096098a9a0c06f086a4d029cfc13508fa20dc3c8539b88da14049cd539d8dd213da9cdc4f709aa10d45b5539989aa2daa9cbc58904f14e562f48428a72705dc268539180de10dc050538f83320644110538d8a7606bc2a1538b8a76150c9c4c1af09fd4e1e9398352a70b16b40218262a70716ac02283fea7030ca485781cb11521e5485551298bae0afc894537f86ae09e29bec5ad04c94dee2d585caa6f320943b5537786ae0c3a9bac79702654dce21e83f0a6e31cfc39c936f8d121c6a9b6c08701120eea951c6b325450a9615281b507691f4e3e987baa2ab139c8aa536b85ea20149b4c3c90cf14d9e01180baa6cb040c321847ca6c710bc2ea8604a6c3003417a535f8da61a429aec6d30d1d4d6e44a888ea5c3190c970535985ea1f7c3d853578faa1fea023c23d00e2011c00953558b0216343455353901e42b29a8c80d07e54d3e3b38790a69b421c131534b82fe45a29a4c019004602e29a3c3f5216618029a2c5d70c0a0f2488c50af893a18ec8575343893219da9a0c4d508314cfe02f913d0b914bd61cf92f4a67b21f42e4533b8b56172299cd2e30f921e2c97453378c92450299ad0ed07e54cce01783f321da017a998c28d00c11f2e2ef87cb22314cbe147802f102220243c2876d00c20ddc898532d86ee2a12995c5a306860972994c463154121264188848a64f056c94f9325a14a0612991c4e709114b3e9678a38a33712948cd5321808a018298fc6bd15c51a362c6868ca5bb05dc96e531d81ca1d9c3c3c78701394c6e022817f00c14c5601a83f3262a202298cc44910294c5e40783f0a62b1db4989c62f0b914c464258876a61f496c2e5530d8bae1eca985c29121e52c1e583837716594c263eb876aa60f007405c43fb8b560fea982c4e721a54c0e03b85df08314c063178a60a5ff139c29d52fd8fda4bee3cf8184a5f3192434552f7822a195418952f58006001414e908505e94bce5ad92f186ee2bfa977c88925db165c975c62f0c014ba603680a491a3167c46852e788be4362972c5630a854b8e1cf85d722514b861cf82f4a5bf1b4c1cb52dd8d6a0e5a96dc5ab008a100296cc5ab22614b5e321810308f54b56085814ca5a718f433b52d18c924552967ca3b06e626b2966c5a304b54b2e1ed86df10e5121624284bca05f0fa44828907121e2444486846f080a142c81752c98ec218d290cc65324314b1e34f82f106e20d3a388c6df0e211a5601491930d294b1616d82dd054609b42c952c38e721d1431a52c18d3a056c25a527f845a031493f8560a57f056c3ab92bd845646be8d78184a57706e437a84faa4f31d4c93c40cb8196033401452b9833e1b7c1d652b78d4205841a952b582b61a7425952b38fd61fd2958c529118d26662f98998918f0f2446352af90ce21a4458889d0d8a1cbc31952ad8ac24aa4955c7ef10dd43d683d802905f20d92867c07d219d2dfe03e80be958b2dfc87a8ac4a53b0ddc94e52a986ee056434f835296ff43d45d985fb16fd4a9e89b84ff010a06cc158858f00514a962fa8712a54705cc25e51afa35e1582950c6dd22b54a7e34e86c0951305640ad8a88a53b056494a529b835207b2801d1271182400c21e9034821f044c0878220a533117c30152978a3a147c28b8a24a52b1d5c8f9c22b23e54a4e0d68220a52306b41dd526982c249a2947c6e323a14a360d69142a51706b489d511b853e0eea3d1c7ed06a1074e06a827105b906062a3815b2236158206fc19f07b608943d181d301be03943d0879d03011e8e3d387a30f3a1de4070818084cb) (ReplayFast.packedGroup 6 0x127c019859b07ea20443c6809f03a23312005c57b0ae611d426b8011087600cc023859b0a8a124c1fa8807102220dc3c6815d177a346c5f1840d08fa003400580fd02020324308877718d207244f080dd2666028414782b3212632a24f0d26708a1072621d80330392038c04f4777900e421c298440d887600cc2cd849307ea201c3b4840d270633d2380c0430a630a1c131440d977a10ec2498545081a1844370843b0066166c24983f5101a22542bd85070ce21adc35d887310ee218c29881fd0ac114c64198450881b153c5b6415d89ae17546a184d708ea0044249857b087600cc023859b07ea201c41b84d508ee11f40ae806f081a20243b6880d10be2254408878d0ae61cf42a787470aa214c48d086710b961c24380877713c21b5c1b589d9173e0cac11587e5a5f61f924f0c54f0aa22eb44f0852106f247cc411c059013d1dde2678ba08a63175402386bd0a62065c65b4531808e1af42bd84d508fa03c420685510eee2e140de85310cca2ba23bbc337067a3212008d3c7008e336c6788cdf0b3218ec24a8b8916ee13541f1934110461ddc41d87ad002211f25c4c5ab19ad2dde2ea8cec96c304241884929a78e347a23ac4d708e9248e2a785552666172406d862708d511d623a803319c511d6686806f07c634dc0238d33086e4f1c68f85990aa615446718beb0932227c5b48b6b124611d440348358b5633f226bc04709ae24a441a8b6119c511d623a876719fa01145f54b61886200cc023859b2776347c03783e30aa615442aa8b7716d22dac5b0892307ea11d4403876707f233f25bbc4310066011c9dd8d1f00de1d2439e85531a662e24237862f0c6a2dda5c4c5d50b3610645b2c813100e0fc241ac92900de10d45b2859b006620d41f888110f1a113405282b327a511362a785510a1e113241ac435011620d25b2c4352776022c3a1854f042608642a88cdf09aa4e6c5bc851b03e6284a512c033014a28763c6881107e124a69dd808b1a16343466d843b092620d62a78213043215445b58b6d0a1207cc50844d7a776022c10982190aa2313c62381ef1896135426b8a1f092630fa26bcc47189e4eec62584d5086a1d0c9cd854f0aa2113628d8b78881b13549b241c18c96042419d831082f715442aa90e4819315442aa8b6480d722c443a404799d2011c9dd8d2300d628940bb84931a5e4f2c62993d300760d0c159814d029604240de81eb192a308c6658d3d0066167c21e83f12672204463e878d27da4f0c052406b81924fc403540c98b3e34f2035c0472776348c512817700d603c407c810318a6325419d81c080d70fcc403840d1a02011c2a993bb1a460f942a8855501922e2c4948b97018e0fe43b3806b0aa2154c5cb8a2502b615545c5822b178615143d2883503021c94228840916d501ae2a8855500d601d49f08c2281930fcc4038d01008e4eec691854f0aa22e6406484d709ba34bc68993e517110326512840d0456011c2a7855302ee13443698cb32776348c5e1854501921354226855b10c62fbc0bd87788193289411588370ed2011c9dd8d2307ca2f0c2a28d1327da31f411f80c7019211ec2ba86370c86100464a8a1d0c7e01248534a1d808e154c28085070a122e7450e868524520c4408490b481930f9423980c897331554598492b809616cc1ff440d808e153c2a993bb1a460f942a88555173e2e645c6892b08ea11cc68080c98aa215541fc83f70ece1ecc033840d0ba210ac68940478192011a69fc63b233242aa023c04719d11dc641d8770808f34fc910804727e300bc5f753c380de344a95fc17727e547f61158757236a2dce8ba86c4808f28940bb93f3008d216608481c180760532023cd3f008e18ec2d083f5101a225433892bf0df24fbc6974047838234fc2d083f5101a225440387d5102228945e185530a8a154469183e921de325402393c718a5011e31e87970b420f7c190880501ee19e433b822303424ea417a82f30a2a138c1e4815910a621643f587f90f4a4aa402391fc838334fc2d083f5101a22544088797100e1f541ef8a251786154c2a88b731a460fa48778c95048218f49e18d2f278e314c190880501ee19dc11181c105e64fc42908678a7e3153c2a985450aa215545d48b9302c24ad406387a1908e1e829e1cd3f101a225440887970b424f0c37c85530aa20fa48778c950a9e4f1c29f8c53037a20129e1cd3f0aa615441f490ef192a18f451281770a9e4f243384b739a7e16841fa880d112a201c41b8a2502ee18ec23b847d01f22dcc9e193f10ce24fce35a9152a78728940bb873d0e8e0dac9e153f1944a153c2a88b9f02b608ac3a993cfa36246d25b9cd3f0b420fd431d880d112a2dcc95f867896e716841fa8807106e18ec23e80f9144a11dc40693cf16e64afe3848cca96e7217c44a85a10a564afc3384a25944a348c5b993f0944b2dcc6978d3d144a344c674842f0aa615441f490ef192a4f1c6298035094203dc45388110f2e04bc0e78ccaa7cf16041585221894a12649f38c5296e734f45128d1319d210bc5b987430e7a153c2a8853b0a7a06f49108c2303d6314c38d803527964eec4538b6b1a46204423a8797025d48862a8854f0a7a14ec69e8ce90b3e289468985d500de00cc91082c719951dce3b9880ca7e334bc5128d1309aa4fc42498ce8a7e32894689855116d6))) (q (q (ReplayFast.packedGroup 6 0x318c67885a303460cfc3698291072a096c3258cbd0072322c18e8c1103da469457181cb13c6170c4fd41a38346165c67643958b460cfc9af41a397b600b408c9159194205768a9828f02fe1ad489f411d805a4c6a080c73d0a9e154c3a3915916ed015602a859b19ad01564a180551336335a02accd707be2f7c45d88090eda00442a7855300aa134435a828d226101561ef8bdf117620443cb8c6712860154016811902ee45648b4812f05220c540808d0906523302080c9430b46096c01c8c150396330207ec109029d015607c80f700aa33e432a8c8c80e70d5c1ca40558aa6154407880f9092233e2020c49b27ad00462d58bdf128616ac0088d09171200bc2d28bbb0b5215b42ba854f0a8a1544252832107e6201c408880d106e1e5c3c28895191a4f7c67c805501f211ec097847d037a068402085bf0ce21be428a8541106901562d580111a1216941908c8d27be33e45c4802f0ada12941f98807106e15d408e847d02fa16ac5c480111a12169419484a5023a01cc5dd81790a8a16a42ba802f0ada0fcc4038837064232349ef8cf908f612d442687a5108e20243b685a70aee15e40d184df0ece21d402a86bb02ba18b42e74073805e15b41f988070aee15e401f876700e201cc07e93ed18f100462d588d3002204043698b89005e169418a8bbb0b5215b42ba85730a9e154c2a293bb0d1e134467c86f902ee126c07c83f3100e204440588370f2e1e14446847b08fa04bc0d0804104f616f42d18257056617fc0ae404180ca01841128041007e1e8425a48d3928616ac652811922b205fc2d58b8b1a120a3c5c4802f177615b42bb85790a9e15442aa93bb22a633e435a849b01f20fcc4ed89d713b2201c4088809018e1e5c3c2876d025e01842e781a10a1201043ac88d29717169419389428b4b16945c44a3984f20e0c1c284d08b4b16ac4a185a51337129424d8d09277633e22d2c943006a15b44cd85ab0b5a28e468486d307e6201c3ea85750b4a319c5c593c1191a192c19a830f003e0a4413c4b8b868e0d5c64680f705e528e64a180350b5616b44cd85a90b4e15b42ba91a10d7616fc633803507e6203444a867923420dac5dd854505222e2c43a87eb172e32341a7833106ae28e25cbc03507e6201c3ea80f705e64aa48b44b8b8dfa33025bdc80b111a17f24cdc5ab194a15b44cd93df17be250c67c8b8901f2126c9a549bf8e7a1d1c36b89b18a9e154c08c915909a1266e2d58ca5124a04045ef817f051e45643a1873d04321d1c8a986d716f626c44cd868504860ee466089df134e0f1c4df4b7b8b564eec67c849b1711249608c892496ef1b5c2684ae9a10e1dea4f0c23f056a2182008c6d3002126063c2881c92fb124c216939892872494023894318ae30fc3a4873d0aa215548728c47085e18d44bbc62f16552496492894303d6153c2a8853c928b1c6c2a0494380162ff461380470e921cf431a862f278e306c2a9855122d5250611f8597261924963a1873d0e3a24944a0894306861a3c9e98343099e1d2410f82130432052c16d82cb03e5250e4a18d431a6e1c2c669494392861c143848cd0928734cc3838cc89283249400580470e921cf431a894512862504699862f16b9250e3a4821f0aa22ec43178c2705960b6a4a0c9430c5e309c0bd93c71281250e2a78551128525163a4873d0c6a00ec02387472656251436b89770c5e350c65b86bd16bd25de4bb854f0aa22ec44a1c943176525de6998d37195e18bc35e8bb4928b1d2410f909305b9250e2828b7a9283345c26a8d26924b313c62b800b17fa011c3a487430e7a153c2a8855521ca311c219871d0c6a18bc5bd47778206190c9ac400b8eee002a3bfd24f22611dde9f68749043e0b6a380c66b174d1846011814e82bb16ac68240c98bae4baa024c109028d002e005803300562f6a005c00b009205743088d1700de4f1c69380470192022c10f8553042615445f980ef051a03944a1894508de2502064c54f0aa209ec5f980e50192017c3bf878908ea0272308c2c119a1176606d846a89b3040c17a44d787824da2258c6bd15490576024800b008e1d2439e863502ba10dc2ea806f0b2e153c2a882c525d622443c584b082bb4f1c045821f0aa6084c2a88d0b0c5e03bc5f180e502b912c60528475837a14f221ac4370baa01bc2a785511022202c3c6888d014a18140de86f90a7d10362de87b2839316b4380415d92ee2604237897c819301146824049a772002e02384d70016311c62c8c4f187e022c109821903de012462c8c4f187e127c21a855116d50126080849f0b3200cc9ee880d112a201c3b483e31772154c2a2855109aa136462583e921de30c4120863d01921adc35d87b30bb2102c43b884b02ba12c4259804907fd05762a785530aaa2e442848a1a820316ac62140c98c7a19c43848c3a8023065c8a9400b88ea135c02387430e7a4f1c00883df0b3600cc21d800b0192342c68d84930c760fd440380fd0f661c6468b8705124903f62d58cf4819310ec01980470b360f7c9e3854500de04045df8d2b0192127c45d8807102220243b488130f0a1db420c841709b20a3467c85ab008a112c07e8400820310ec01984932682207c1fa40c9a78e2f9a005c47509ae004402393c70016342c695806f17ce4f1c07280c881fb172c03086b70d764c4495a40c98876) (ReplayFast.packedGroup 6 0x47ca652cc671df52e5e190863d094a00d488786b724e62e5a650d10f05ea0bcc33c86bb0d3e2e5c36f9272992b1d041dc81ad16ba0f445054c8d8c7a03dc17a4c818b061d041688c4b07760d5c1988111061d31f67148df918b2353263acb5d079a2b82639c27b1faa427c62c8db898df4e8c1f84c598b5a3162636cb9d18d3201c84381c898cf07246dc4c6394ca0f444f34c6180760cf412a4c5f819e317611880ee8aef03dc2bb4c5b915e1b0262ccb9d18af010c9a6880698a7493c5f749d98e824db41dc81b90c4a2762625c74105a20eda623c5830afe0d5c9bf801f06251dde1f287769887127469f47cb87c61f2a61fd12d2589308e1159226830308ac0c048d5857e2352183c591060d010601a8040982b0ca4857455d8e9e1572601c59d27012ff621793aa97df165c9894bd38a0e4a825e1c75125492efe3a9927a8abf0f0c2af43ed8b3e0fb24d8c11113612ef62cd91aa9777167c9b14bb9857a4b8a5dbc1a523d52e6615f8b9893af05bc4eb444d8a4a11325d9c28726f91aae0b393a4890b1aac2424bb187924ae25d6c23324912e9e3799178917f0f7c45f48bb87be22ea430c23f10c12e862a890768347068c6394b9d8b36227a5cdc62f14652e6603685d705352e2e27384289713426c0a743358c960cd43484b778d3e0d42568c29f275929be03e807905b529b68da927d08a528e6011801901da07a405c43ed885e0fb24edc1af09f527662f0842a93af09bc1b349bf893e129476a49bb8b5a098a4d8c21924320c424cdc99b087210bc7ee499b9fa210cc7e649239246266c56c81211389266e09581231359248e4c589f70252281a475c5e9011214dc21448d38c3a164a426c0c50c1e114a41ac08709de10a23d0c07d05611e0639d87410e311b862a892648cef14148d9463f845e47bc05780a920f2066a2dec757253d15e668d93ed190515de31e82f28a8b1d5c115923b256910d619a830e80e7133c348400b92860574039800b2776068c02a8cdf01f22f6c0168435194205fc98d87810f2604cc1918cbc886b250c26f82910072304408c8213043232f40f681cb13d501ce005828d17b501ae9d78a20801710d42bb800b00e601aa239d10d026901ce147859b1286057401a80f900e501ae0058577086a166c4a1815d006a03e4035807387e620443cb8bd7178e0c8c2de406b805e01542cd815d266a4c6a005c57700d6250c07c815d0da6002c13d8435034611cc19a807288e700d42cd83f310221e5c13d833f073605dc8b4812f08e60a345eb447383960c74601406b88e6002e21a80550b36002c4a1815d006a2f1c1f9881110121e143b685788017002c0ae806b0a8916f60e581348a8b00442cd800b00620fcc404876d0b961ad44d8406b80aa00442cd800b006205741f988090eda172c2e488110f0a201c2bb80f90cb2068c1f082910af22edc2de87550aa615142aa8a6d14de183c256806b253d16f641b863f08fa1b8447587b28af300442e586b5277e4c822bbc43500aa166c9dd86590022306c005803102ba0fcc403881110121da43c2876d0aee15e42e585c90eaa2f9c022932108024ad494f8843115d15e69dd828d17cd15de005803100aa166c0ae83f310221e142bb828f17cd15de018931b17cd10d602a8435128600d40ae93bb17ce166c1f988090eda0044022828d124510d621a80550b36068c4a185a302ba00d407c83f3100e20443ea87970f0a15dc18a8339026605dc2bc90e9193233449708c808af3250c01a859b02ba0fcc404876d0022153c2a9827b2792172a2bbc03909be168c12d827b17e64c6c65b44df8b460cfc26f4435834610d42d1833f0072137e148825a886b10d41458473851a2f4a21ac59b0022250c0ae93148347250c0ae843518c6166c2bc8c770aee18dc2de9169062a068c35a923e834710d4631859b02ba01542de91690aee15e463b81a307e620243b684df18da154c2a892d90cee2e6c2398ba08cef08743a386d318be0d9c1b684cf137516f626f8c6d0aee190c62e857918ee057402a8c630346166c1f988090eda08743a381770cee454c35a86d325b2317c1b3837306722b422bbc57918ee057463181a30b360fcc4088797100e20dc26f8c6d086a153c2a8847d0aee45a409a8177037a16f48a98c6f0a7e1a1456c457782ba318c0d1859b07e6201c41b843509be31b423e88110f2e153c2a88677025e06f42de85770a7e31ba33bc57918ee057402a8c630346166c1f988090eda05dc8a986b50da64b641bc8c5e8aef1be40ae8c630346166c1f98807101622342bb8c6918c231d41e593628b7b05742a785090a262db22bcc15d18c6068c2cd83f3101a225426f8c6d086a18ec2bc85a5a2d24afc33b4579865231822bbc05507c200449f68c5b128231d226fcc630aa615441f490ef18ba10d40ae854f0b36068c9dd914f18ee18dc19091a122d21ad49c944358aa6154407c80f718da4ed462e41a3806a250a0aec1a302ba04642a785530aa226fc26f84a522c610d463b44df8a9e154c2a88c6319be10d6148848b229e006400f85890b0628e412d415d834601549dd8cdf18da166c01a8435195604645f3915902b910d69dd84a11a3e168c01a85510aaa0cfc148839504b6095c2c6801700720acc693842b277a342c21e843507e1068e08c80550e7a084c10c849b093a)) (q (ReplayFast.packedGroup 6 0xb4477c827d0f7629841258a928f770a4c3dd46b98d721652355c2690d551ae639d87410b461ae2126c5a30499029e34f86c48147029c00180a2996700bc6594ccba23a42b2652c2e114c11eee2fa82e314c90d664a682e7145d09363a0873b0e361eec126824b194a0b0c15c8f2b058a0d647194cb380be43b444f4ca58e821cec35cc71b0d7127668ba856086b316041ac47bb8b02318435c82c505860ae47198ff51fa63aa479591130f420c54198839d1eb6276431e80f71fbe0bd421787ba98e728dc2f98a308dfb3c4c13f8ddc8d732a8c55385f3152d16561298ff30b4616548268fc5064a1ae41258a7f056a32947a246b99f8a1d1439d86d7209a34e469d87410e36182463982b51e8a0b44788827d14ca298c53087030dfa1ae45da873498e71d1439d86d7209a2a9c5528663153516561298ff318e6165264ac7550d3e226e31986c51162226a640c0cf05ad31ce3a0873b0e361604126824b209a31cc16082b51cb63d141acc3590f4131ce1258583154e29fc194831f0cca3b6c7c18aa5071241c22cac7410e761c6c1298ff30b2a0ad416085811966396c7a282e30f42444c1988c948b2b094c2ca8ff298cf21a45dac89d0c651656517859514f73c4413f8dda8f774d4c3ee459585a232047a28c47151a0e7c7c142538b46094c3dd8c670e821cec38d87450e761b5c15c82c30c5e165453d8c73052609ec1688d871e5e3c9c35e85cf176a22142fd880f173931ce53d82b90586329478f4a9396ba2d6c3328ae094f718bc53d828b14c129ee15c82c30c5e3c7c1688eed050229ea258c28d1b41094e2d184b10f761d1439d86d715260ad4129824b18e63296168829298e73c947a48325263d094e54982b504a629841458c7305a23c92129c7450e761b5c3a0871b0b0a1d2417282e3194a318c532893d14c606b49488231079a033c16883b90552088451d825305ee41e48b88cd695271d1439d86d70b0a160c3a08ff71f2a1af41458a63049a092c571831b064e3d74755810916c20c3c4eb915089631eec39d87450b461b5c549824b09620a4c39d87410e3632843a0873b0e3629fc55383cf199627d2549c7450e76168c36b8a9299af3bc47d18cc91b59332e1689290994329fc63eca8d07862a9a258cff709623e52639c28105163bc262cc28d1b592a4e5518a2f0b862a923ddc7bb1526319c16182c504f61604148824d049631646398ca106b231d6716842f1c5131ce549827b0f76319c148824d0496316416182c506b231f262cc2b905860b142c08c731a0231642178e2d0f423ca262cc58118e631f43d08d8718b23b82639cf270f4238a2633c62f15451eee2d187bb15261d0439d871b04f60dac2c08291049a092c6338ca106b231cc1608c751c02390c6ab82e5199131ce7ea8cd718e531b62188e3498cf092c148827b06d6160463382c1056a31d41728c6d0f4238047218cc91aad31b67728f3b19923632633c27b0b2a3f5484f8db90b5a332c63347bb8f762a4a62dc07d01752ece3f38c5a951f4d3c09a47bb8b02168c148824d04961eec66f8a8f19420d645d98dc51b96355c2188a969767093412585a305221eec66f8a8f0e821cec38d83590b0232842c18a7f18da40747219007063e0ca401580e500de3dac75c907102120d1c1c38bb3170a1efc0de878b013931b6021858318da33a418f832919f210c47098df320e204241c3814c99f309ec2c185951c9e3dcc76480e520e24ccc1c48acd8cde19ac5664cf5841a085c0774ce9a03a40ec2188e5e86b3160c3a0874919d201f405f80bb05a606b40768358951f1d0439d871b0b0629fc5478d0119ea341467c8d090862407418f83291ed62d8475c4d099cbe0c7c1948e1316c237ca682cddf063e0ca46ce8b611ad934062c08455226e432c2134cf98b0616043d08caf19ea33e47a4831f06523c6c5b08e7699f3278484481c899eb40ec18f83291ee62d847644a8f95660f0c5474cdf8e82160c2c087491e2a3c0c54b8cdf19423c24218842d1c023c3c674807d017e0b4c0d681e906b30ee49498359021a0c3a674c3bb252206d405f4cdf94fe0c7c1948ee916c239923ddc24d04f60dac7ea909f18e636e42c087bb1e5a337c6508fe1086238d403e80bb01b6332266fc7a1226e335e71a84311fc11eee6338cc90f76036c07287c51c6a218405d807f1fc1332e664908705ca4cf2664c02f1983010c0e48ae900bd32863a0845526da109a5cbc23103d92abe53d8a32952732843178a9305862a8a549cca10c5e1d0439d85a30e362a4c15c8a7b05020a346ba82d11b0d29ee53485fb14f52a4e3178581155e28cc5658281051a2a4c779842f087a3bd46578df895272abc6308c81188e2a4c1ed86df1b5e168c2c085950c1210bc21e8cc10dfe33246f38c09172e3832664ccaf1b61330671b8fe3195f115486c4ca18e821cec2d1871b0b0232bc65082c1056a32cc1718281051a31d41988c95198238043d08ee499830ad41688d8c996732943a08c63035a29941dc83cd066228ea652ca65078e292a650cc610b4616547ea8ff71d5600d425283f3100e421c6528fd518c23aac01a85950b463fdc25283f3101a225440387d5199e3334304825f1902311c7ae863d064203dc6504caf954628bc17385c30c620a341b5894d154a119426284cf15422a744d18cab82b6) (q (ReplayFast.packedGroup 6 0x4a7c9ee84b510e6170484f80f70c761ef444a87db275219e2975d3f525d64cb69968aa4a5d72a94115931510ce22c4304862519f209ec9fa84ab11ae113e5528a8506ee113a861d1af0086219c01688b100be1b14660d0c30ef5235e06d88d69897056494e931b1982029a46bc1770eb20ba454292eb0f9e4a740539087270918e617f8c4a889f08ac3ac8547154a2a64542869f253a0f740ac9315263646bc4338863047a34e4021802d116220b4439884d089e017c05386c10c72177446b877b0b8216ec3d953f599f209a4126874527ea495c927836305a64fdc9fcc2fb05ee44b401291f0a7ef2a940bb93a527ed4fd61b593f527ef2a94115931510ce22c43ac8a9d27ba2a6a9faccf904d2187c311824d0e8a05cc1b492a327e70fa432a8592a49b493498d53f183c602fa9f0c2fb06c933e69f08cf8a7cb140428e8781154d1b1e35081610e821d1442387eb0d8d4f86126861b06b24d3e067823521ce03ba8d8c2fb231d33e630d835908ca33e2774c22b27264d3c4334cf98c3633e45514d138456048c8d891729a17186c5514cf99a16186c1ac80cf049a268c4788aa1153644b4115875919f22a146898159235e048c4fa823101de02bc12c4cf984561cec3a284c5153a056c67c8ee914fd342e30d8aa3145e1d0439d89a3154a2a8454d8d0b0b8608ac98a886711621b0c32c86630e362a9a774c67f070a1b5a67ccee919f14f760ad8545253e12748d744e38dc60694271472384564e4c43388470f3a1a740ad84b5252a06141fc802d00bd1b1e259926908da0bbc32b46c38d8e1c8c36153d78d3a1b129e5c6590e354f1e3a993c6a793146428e8b2286a7089c49941fb8eae1a7c36088b5115e21ac41987e70ac207f40fd845324520d4a9e3c51d0ab14f0e335866514ed4efe3ab8665277d4f0628b851915654efe2ac913590ce219445888970d821ca489a4b87970e19ac57653b989fe085425e53b182521eae115815926d91c3e38787ab03ad4ebe3378ae2947b19943318a3ca7571b7c1d553a78ea647ca9d2c9a306fa29fa9d1c51d0456492a0edc09b07a2048c0ed53a1845615743318729177d4e6e92d933a9a470e3469153998a6e472a992d3250d81076e2fd852903b61eac3895179824245e29c9c7570ac14e06433884109514df623684bca6df22f4388520ba41603a29b6d1b10ab5093630d824ca6d30bdc858536382e60da28bcc3cf22f1492e92593b0a6bf05842594a238f6e47c24fdd35f144627ea9afc12102462bca9a9c1230cc64c9a511c12914454d3e0ac879d1162062414680a6998333048d75181a30246d2522c15902b629124a3c22b0452251a9a5c04525b626064c0805e9a7334e4914527387ba1a8493992b6a6831d4c28c91b4992b11bc25948ef84564ae2320c69f02b20f743aa854d11de23b464a81890b761e643f3882d0ef221cc5bb8451074e03fc2ee864126b14cf610088cc8efb05645bb476b8efa1daa99cc3c514954cae5ad89cd16aa4c7e3ab931b84564ab298ac7590ac14c4e2858b4ca6231d642ac489b8eaa226a986c4cd13454bee29984fca5d72a844d1822b13462a845428aa50eb24ab2971c3cb14154b860228a9395264cea962d09b02e94afe34f83770d894ae63ac8c670ac12af655e851d15514a960ac8a84a14b42940c4505fa0be389470c842f1c394a8638587071f854226914908910c149ee21788a6a4cf06e40d8848ea4cb1e0c02f524f82e60d9a924c4cd08d548ee3a0873b0e3941fe83f80e8a45316cc9d05227a06e396c218901895d32ba40e45221846a48ca8f7d07d252547ae4278bb683f317cc0eec5631fdd076e0ed81f903b946863a4907b252608848f881a904e200a20c5c7410e764dba0c3c18b03f6061a8c6c12b2305449610081d6978714848759125178545e629090eb21ba07721accca506b22a8a2afc7530abd45ae4a9837112a14566172895ca2a32d6c877c2e512cd43b61ba8afea187421c4dd50bd939a0df45ad50b594c242be1bf89cc9ddf013c13c4d739dde36ac1408d729ddf0a3413f8eeea14f298c1718b5aa13f012c4dd507780fe02ea652cca5231a0b9449e507183720ef27eec6d307353416876806486b7013c1ad47e58bea17dc53547b781a234122e4c5ad03921edc2e4432f865e04a43f2479f8cca4e9c2b047018cca1c023b7c69f0ab9069e1628df4824b2d5459a8b5b045a03143ab845324fa158203ac6650e9e03142a682290d8222d4457879f1066082c9658873030a062422880f500ea1b74090812500a6069c3b74f2f84561a7c0ac87571e5d3296652918d12913cbe2b088670f3a1fac4588f2e998300b46604f2f96ee061419086c09e531dec02f4f139d6e26fc76e432f825219ac1974f0fa17a17fa784c74f0cca1b0277ac69f02b2445a779c7571de308ac2b04d099a122a92774c379145d3776217889e9a7f4b2c4574d3da112098a69cc7bf1036430a1adc35b04f134be26684cb072d348e39d87450d0e1b5a689c373145d32565528c951509342e1bf8a2e9a130dc45424d0580fa0b5a680c121235d33e62b081292361337e2d685c899af426c0a34abb843603ba549d13d00bd2a06312846a8f772a0455e866515751ae62888595880a40d2129c28d223d09361298595049a1ae415c82c30e761d043a285a30e361b5c7fa8f931e56) (ReplayFast.packedGroup 6 0x36c31b86090db2029c11880ef01161b6c5818b2f255a17dc12f8c81052a0b2236dc22b2726219c3f588630eb2151c2fa93a111de2bec1ee869f02b24a749568b7710e646bc0e480f70f724ea2053c22b2726219c45887eb10c61d642a389fd11ca238c50783dd0d3e05640538b7710e64b2c8d785bb0b8203dc36d93588db31d6436c88db960605646898b448db30b8c30493a115f61b6494e41d784564e4c43290db072e493456788db046227f41e581d691b7444407741d7959e27f40eb851f15f1234e115939310ce22c43ac8a4322e2312a334c1fb05c60494861824d0e8a19a418289968cd31d640fd82e32186151c3a086090e8a08ac33482e905f64e4c43188d306d60d8c9f090b105a2085452d83bd0d3a151452592cb08da299446cc6810cad234e11581fb05c61d14174939310ca225c43388b10e821cec52c88d314ca1c8e340871a8cd30494861824d0e8a0c141fbc24d04ad0cb60919182824b186c1968b5b065a186c4e683f7065a049430d81fb194a10469268afe87ef0cb4861861b139a186c0fd8745194a0ba41348ae106fa0fda196c1fb21de07ec172892f065a07ec17281250c3632949268952865b07ec172892f03f60b9417190c30c3618943048745194a09a4174832d06fa2542092c61b0cd22d6c3348411280a09ec1b590c30c362bfc4b287570aae186c3128609045a4cac9c98867261a0492334c1fb21de1d640fd82e50822501413d836b21861894304892f12a623644ad88db0456056494e9393255a46bc021886710c600b43f586c7105a017c5bb8d3908a61dec07b80c68823186c0fd91510e8a501486182e904d209ec1b5861b0c4a07ec304832d139a0fde11587570c361d149c98867116219045a393dd16810cb63ab863705ca24bc46c895b12a2236c115939310ce218c42387e3116220b4196895f0d3a056c2a2872327ba0fda196c17312ba0da4335812905de0cb21fbc4b5253e4a548d780f90ef60fdc1fc8669005a20dc06387b30ece11f42088450a1870934a03912d27f24c6c86188df06ee23f2861d4072816430c98dc24d123644b2861d3f9049a44b406d827b0eae237c47e822b27261a7c0ac929d21864c6a9fcc24d281644b400d80cf0e8a09a4a06836327f20972a06c01b049a0e0412e4b73a7261a745b9540b849a44b40fd861b2813245417288dca80f186c0fd824d225a23a648a82e311d1501630d8358a8070dbc54252eb8ea64baaa00c13b03354ffe2638a9ca3630e0c8d853fd845a15829fdc38b028218fa9fbc1a10ef14fd62a68bb70dc62a629e5d3cb279f056434f9324a6af4d5c1ec5385a16213428bac753024245d269fcd3f253d4c363638d38a49b1d5c926470f8a4e1c3a636c74f044e31b23bbc2410eed441e0cf83c1220d4bae11581290a324f3a914c22b0ab91b6611585470d3e05641ee875518da14848da886710c61e743f592cb10e606145bb92a90db2046c01682f50086017c3c187dca2eb148467c5135806e051a892c1ad1a170bdc1dc46c3a2ea1b0a636c3cf18d933e611191b510ce21943ce90db224a0612636c5210cca20fe89a91b483af08ac09081d704024db2254d2b5095220fc4224a9990a221e2476c5631f85234e3ac86630a3220ac36187290c5e1c32310c62111a5226e17f83b890571d3c33186c083f707ec685464182e648a495145dd9fc231b47ea44478036009405f43a7879e27d20fdc1fb099607ec23281fb261a2a6c975874519f20934311861f270a2a9454e93f505d22a149968315129a23b43128a9903f618241d3812313ea2a5c2238aa70d0214e43c044478d3a4cb444d88ed074e031411487550cc617cc29186c10c8222d4072884b1056111c24d92b4874f0f7434e815b018a08a43aa854d030a4c9c3cc86670fce20b442188730ef22ddc4268451256a17741d383f70eed0ba61c082e8a7eb1a740ad894d04521d540bb93a514fe4f9454d46c791621b1c32c929ea7cb04a43359324a5d712fc0fd52298caa0da2680c26b00a10ba613482e895130564115836f1a0107ee0fd8aa0913717042f8889a860b033c13482930702444412e80ef002e083c8f8830506d1113e01b814883f7113c0fd84cf134507ee2278a8903f5427e34087138e821cec38d44e1a62a219444b87590be6147495c86bd0e250ba617d836283f71d1412686250c46187c67c84e1270a036c3ac854704f6268c54c8aa505d22a7435587cf0d3a2a1484387d5152e07ec1b88a7f24524c449e3909f27c948a60b083dd0e8218243a2886710c6211c3f58873096612d4236922906aa0bbc08186572752427e3408aa683f718240fd86590d8e4f94433855889c333e43128745154a2a644d186ab150a1a7c1ee87590a8e1d04304894d153a08b4062927f02c24c54201886710c6211c439877909660674270846d09fe2a7a544c44f098e268a227c44f25d62a22797c73b0e8a0e3433f86d695133cbc544861f0c46093439d8745150a4e1484f836b06de1b5c33f8a7ea13f0934311861f270a08ac98a88670eb246bc54e86c70cfe427a9c2c8f10b254bae262844ea13f29fc0948a9a9e5f33e446bc26907120a4a227caa525d608ac98a886711624fd4544932d19f209ec312860911ae08ac98a886711621fac42388630eb24cb48d78547150a113c1ee931b0d3e3cbc0538b770a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c26681618c362a0405384cd014e1d1435580a70c3607ec126874111b605845aa89130c4a187c067912d27f647745048caf167e2ca42fb8525049202fc03d909f0a8613f43634161814e236c30d81fb049a0cb45ad891b1602131c5a486a102c209243c08594865b07ec053861b11b6093406791dd0e4617ec1c58609088e4fec26385430b2a2c0c4fe85f527920cb47e0444787d216444908447121a1a2c2fa81410cc63b7c822849b2039165606782490c3e47746578625071608d43a0874927f6150c05f802300f6088427e818f091616542fa93c9204e411c7e08dd7202a3b5c81f80450b564cbc24d88ba8b2b2ce45078b2f16a6147c2fb85948bf724545ae8b2b27f64f242fd854314160f447f748d3a0f250040144723849a186c46d80a711c6131c06791dd071608d412687490492239434e872302a608840cd807b11a51c8e39180cf0c3e4774657838b0e8209243c08905088e145c0a087132732457c19c89112286233c47f4781819e187c8ee8caf0e8244b49fd8681017e1e0403d85010a7a4c4427f886708da4572391c73b0e82243439148e58e761d04487872291c71cec3a089150e471c8c89648db814e0934067911123b9234e3a480eb044220fe0ef80be8f9b0bdc8a1821506c91ee625f8a5a8e0300dc05f86d9804605220edc22b06fa076a363cb29166615045a684230b2919a69fb8798865f41cc38843058a364db20edc6650eae20fa0d3c51f2379029e30d81a7139a069c05381fb05ca272c232892e834f069c2328304834f069c0ed80a70c362d6c1978b548c73007406a91f0865f1d140fd861b06b20934a04912d0d8e187c3128965168208a425f8b4702b618e4161832f213e2b8231ccb2b0c72282c09185250ac619a231ccb2b166a14e43c0864917422d3c2118638834f0c1423281a68d8f0df497882e915c1069e312861b03b62cd42a68b5d049a07eca04912d06b22d6c18287410c121d145a081a70d8e12fc5a346c78cc62594114874f0d3a138457082e90db64bc469f8b1289c3056c34e83f786fa4f920d3c61b03b62d045ae824d03f65024896835916b61d1450581a715c20ba497883f715fd0c160ed80a70c362d520edc4e108ca093427081fb014e244c8968b570eaa189459982e314be033c0ed861f0e82182459f8b290bee0c1411880ef01524364057939923422d3457e850b080a0f7434f83771f6a4fd41cb86db16210c1659f8913225a1d1450481230d8e0c1457e46c784461d0439d8377279519a63c08ed70d02052a270c1fb05ca43bc30d824d281244b405389630c4a256c0ed861f12ba138449985390f0219245d0896112b2108c2fb86398a161652270c1fb05ca2574126861b281244b43aa83590e821cec3a2822302461c6c27086590c964f3c993895312be09a49b144e186fa0ddc4a882e912a5076e0ed84e1014e11945ac8625166615345ab8755122608c406787410c122cfc07780af0152468457e869f06ee056441588af0fce4b2c5bb8b1105de4142270c74103f60b940ed8969049a186ca04912d0c72029c4b184e112b118e61e683c712a21b6c4aa44e183f60b944b485f512ba148c0ee41db83f6029c270846516ae28245ac8b3f0eaa198c0ed8b2889c307ec17290ef12d224cc8ac87550cc6076c4ac43f78e9e0fda0d3c24d062a07ec4fd814b0e021a3c76f9111034d0fde11181230cc64f3a092c22323c5029e30d80a7139a029c30d8b5b07ee029c861861b0e8a138417492f10e8a0fdc86184e105d209ec05381250c36036c57f822b2726219c45887571895138627080a70c3642d43ab8aff1dd22982270c3f7024a430c12682fb03f6439c067874501de083c1b482d1082341a470243f7814e0494861824d07ee186c2708397082113863a28304814f029c4e780a703f60494861861b049a1d0439d8745214e0c1431c84e10e46448a270c6392186427c31c81fb014e1d14126861f2186049430d90a70c4a2cdc1828b01019e1d041cb8669141a08c40778caf165a4e642fb84e116a119a65718759151118e60fd80a70e8a093486181250c36429c1828b0104561d045af85f50c721b1c50683d10a4219a45e9915b06d62d4436f8b1505fe06e414982d107791b1e36d8b15078e1b7c8e68b2c8cd305643ac8d13168518e65af81fb072e448c57183cd1f29075e28f88cc814f07ec86187410c1219a405389b90d3e075c8918639213e274231cc7590a8e17d4196898b1382147436d89bd078e4b2c9b7432d8bea1d641e890eb178621a435e8bb483af04940538669019e430c0eb909f03f6430c09280cf0cd2029c31289c303ae26e430f8741072e0cb44c5823101de32bc4e093990bee2724270c4051f690cb63ac8227135a1a7c2b0886711621b0433589c483af26e43ac89d103ae262c11880ef015202bc4e0851d0d3e16442a387490c12156443388630d8e4b2c4e391ef1379075e113876f1389029e33481fb05c6049406d90c311a6029c1b5912306ee075c149863915ee0f1c84f8b0283af427c1bb822b0c122c0c2708af8814f049406d81fb05c619a446980cf218609340eb909f014d0b2668982010659029e18a875903f6033c31b861f0e82182416482c3056a1b64053823101de02a436d87a123e20a4479246db85fe414236cc3d111b50b2618a822b272621943e68759019e) (ReplayFast.packedGroup 6 0xa2a40c21709fd47960dc91e4a8ff1bb43788592a8f300bca3ac5a128f11b6600b86d8882b15342a4841496cb00cc5b29474a8db104ca36852aa8fb007c0a44b698a8e2da425f8b6c96d3152c5b44415902e1da44108807082a000c1f854758a9a1524a3a547b893e14ae2a485470a5551e624c83f3230a51de2a4854b0c7611da295c7050a5500061448000882715342a485d508250fee2a6854b07f551d60378414a8e700d424d83ef28e34614a37c5490a9603e423c546d9026216aa35c04507f90bce32182f2a8d300ac02f44b5a62a491425a54678e0e16742ff54658d521d2aa31c25f05b94e560449394a6cf00649b351fba4320c323d4c19f0f5247eaa30ced71d7210b4764545f81aa09e29d7c663275d51763019457084d516e328864d0e952dbe5b88ae70cca2dbaa2cd0952675515e06882daa8ab191c322874aa8a7168c34954518dba1434386544f827a05148c952778ea6146433786df24ee15629fec235016248ca860c123030a430425953c38d4a1a8c2c9531ba63604d2032c03b04a9018e3ac93fc800301940008062a0871684402863d233129d69e18a7494fb124c24f9042835704fc09c9193044206ac8fc4a7595c629d43378a7ca89b0f0c587544b82ce066aa24d013092e4032a23c6490911456654d915916815116a16901aa2a34544552515d8422085c0598b9722ba051406554438bca108a549c7410e6e18d209bc08b0599002e0058046826304dc0028130914301143178597051a2a4a101c4050c1e1d442f985110dba18cc4508803106613941018450961b4e345cb8542940b281458683c9167151064f38a650792292aa1fc7590ea62d7260ac59d1829300e0188c02919f140c467541383d6504a85ec75721794c36114930c8e470ce43914bc38eaa2f0a9e2c33727894bee37492faa7c31ab49f042e98d5a0ba23bec3770ef919063598640a3631ab48d846db8dde1b6a9ccc6e92731493e359924e995f1784657448582da1212257c54d095d4d661209358a68b0af49a2502f87ce40ba917c159245d50f652a8b2d06ea2be2a1dca55165a0dfc4e054398bc2108a9fbd3f7225950de59f8a070a122cf242ec85d101550d6289851f173d50ce24e8e3ca85b410c24d8edca33f168401a84a5233e19ea053c465014d3b0e2378ec2814f029c91080a70e821cec3a2871b0d0a299ca1693e4a8632bf41b989caa85f2bfc1b989cca85b0fa4a0a542b85ee45ea633c75918ce46d2a14d2a309a1509e6aa82851a8d3606a138ddb050a3602a13c28f05063c42182c22702460c12a12cb5706ea2bf2a11c49f0926374a861c49f221d029e053818b218643a46405421a0f245f2861c7130d0a0cb40c5873b0e821c7405980a70d0250843a28339225a117c07584650b1e45848c790c2a8430cfc3894e959d1e3a7424c8e94a83f0dd4542541d81f2126c8b4541b805e443a664c28719915066a0c84a509363ef2a0ccfa5093a3e72a0bc63b0c7a365a6b3d4171ac6359c24c8d6ea82f505c252849b1ba5505e6e3849d1b7d505625e84d0a82700dc82854118c7619e2682c89f005e3412a06c035094a443a8f7c65523dd50061e28af682c3503450440a7814e133c266824302c1029e1219401014d43be67a84fea18714f4268874901da436487790c2a81f4cb44d1540d96220f14550540b849200a2a04c123264d4f3e091822316930ddc9e748e39692238aa03c3c516155016087848a9d9b3b3424c8eb491b31d043a288d8a1871344861853ca8031cec3a2838d27f14fee1119242a7f31a1436b53f7853e0bfc8bd53f58216195a9f8c82910c94f963a0873b0e36062c340912ca7bb033c91a53cb853e4a429e4c1b323bd276634f83710f3f1d5c3cf487b8eae27642de47f98bc2115421147ef87b61a7c1b882f110f61fbc3fc912796ee08041d641a7845a069a86ac22721aa47ea801c4bf164923068939003118210fc21d9006a7730f0c58541a7812a069a03ac37d0d3a056c03a5393a16e4a8a852c15b214a4a7a86fc74f21bd4dbe49983c912a94db62f98710865f0cbc8fd534f87820f0c50751cb8a6a472a997cf891f2a10bc7c6532b87862c5298dc797110d4c462b1904aa61b088c4994f09915e3c224b6c52912d94c1e572837116054bc61169392a55b225c386507fa0fe46d2472c74111ca062c30c4b738eae2dca94ed349226947be08a848ea3c725444b3837d125d45ae8b58966a37b05048a451af92ce24bc1bb895294db1d4c53651ad802a4c1a26cc63d09b146860e88938a2bb04f40f650ef897246b2861c7410e8a4ee285ec74f16b142d61e08b14a14f3f14711843d1f41427e7ca862f1f2541ce5048b1107922d62834c509164d41460858148869b05641a64e05808a4ccc7d14d3f88623ae267cc5f322b52c0628f8b0098971d0439d83950e352f4e5708b130782282a5e1c75716a903360668050976b16ac5f74b5186fa31b25a7c5f316592d26113822b13152cd659485f316b12c063ac8cf8957742f45704a67841e2aea4e4c01d002a09bc83d8050938f0c747a849c396ba282c1e48b1291df3e5c74683211e952396340916491c7272c1118a0891b714a428a8b788f03178421347238c9644522fdc07b00f20882196c32d0bf65012363c07b27e117ee12680a7065a4d3a2cac2f124d1111e28f8a66865b)) (q (ReplayFast.packedGroup 6 0x112c489846309ed112e46e9509120e24142c8858507ce0fa4116902f0a022edc48891e511fe1c9481a89210ea61b7c8da8865112e49bc225950b1236243434586630e1a10bc8005515812a0762a85d20709ed49be817850111ba5424483822d206a24843a991b510c60fa41f38bb71222479447f84f70a9a4b2c8f5891b240f1d848d251eb87d21a7c34e88fd2546243a81ad20909ed1c96817850111ba08b4a848907018a40d43928451105a481a81ac8dd205e140411691eb176e244427b91b510ca436c81a9209124140d61f483e723ca23fc28081d9206947ae46e8905176e244427b83e707d2025481ac8e715264e225dbd509120e2414202902f0a02237411684f707ce40d48f591b510c62edc47880971c9e0b0c71651eb8e9a46925dbd509120e213c5db88ff053e0b3281ac8dd045a241427b8025003602ec81a80b8a05f2374116890509ee009400d902f017602e49378911206b46942829509120e1d3439b91b52796218c8f588fea05f0f9c4604e4b893640fa387c12b0cde1c3a27bd50908d6241446e8907004a006c1f383e92a2e40d481788e70172392c48886e90a6613da725c8dd012a0f9c20285130ac6392a817d5150a7212fc8175035920a241c48a89210ea217cc81a890511ba009400d83e707d2239c05c8529012a231c72788ff080a542a81ac9150be6241c1f395151222101428885632069545e11484cd11bd545629a926eaa27132c48d551187921c42a87c0270042009400d950d880a4942a84c6252a11542e8f28910aa130f9c06c8458aa0f085410781f0aa0b40f424d8ed4a4df06bc937550381b2413aa80c2f719252f062bf8589178153fe0d4813d03e14aae3288488a1bf08ac86f92ab0ef953f61179292a9f70dfc4e85185a30a11f2a7cc74b09e22a42197c3c9065d2a46a2d848e95172a443f38a8a943f141428f8517143d53de290822722b553d628e851714ed53ce1b78a42a9e30df451d54eda9da2b82a77c99705ce24baa76c95105ce28ea4c7c9fb131e04ac4da54eb8e6e195aa73d26d0f02539aa65c95929962952346c5810d1953a6156861f2389539e30182d8a9cb2bfc4e6836f15c1538e324848ea9c319f43418592a9bf27441e189bca9bb298c5ad82e712cd536e9368602a9b30b9c52c54d7879e2c5aa6ac5a306861a4a4ddc2b91375534e01983f09377175c4dd8009053553462248602a1730b0c85c54cf89ce1502a66d3c90a8152de2c694b6a9970b9c59554c994de02eaa63c03507e1531631e82f4a98729bc05f54c1815a1b620dfc1bf01ea04d29b0c39f26c20a72a5fc03508761284239c47307e152f606782dc90931a740ad860f018a114442484b2a34f17cc56a4131a34e04c2a5dc1fb0c694d8e35993628eff1dfc5ce54b989ce47baa5bc2a3225d52d619f8339216152ce21e8f69087a3d846278d9285db1f0c3e882ec989f00ac62754b18bca13b421454afa72a461c21254ad8106115c21254ab89da510aa54c4ef03c214f2a53c4d3272952962249382a9471924273848e94eb0c5453a54a184d20b72a4fcff1094a3f42685c6f51a15422e15e8605211644620ecc19f07920762a4ec5810b1a1a4aa4dca6505ce25a2a4cc9f7269e27fa9fbc4e725a1486e2c6848e90ab154c90d4137852a04da189d219062513960c593f683fb101437181a5176e139442a81fd10621142a4bc19f075152560b986b321620da4a31c26907354e7e11881f0a6f315c49cf524187ba05643d244e5a36a4904272489b8dde226a9b6c58d21b14cce3a8936ca663166c9994e958afe162434947e787861f9a5c3c4e9091128fea0c8e94947b28f451f4b6f96de4ebc5c352c5a3de4a8a928c90500510bce08182f29a6f396c699c6bd1cbd347e4e08af906de2b52686d2c5044133f692880a299c7167c2cd85a12099324e354836498f70be41b04c1f8e820ee25f5d22d03d92f0630c863492534de413145c581ca02822d2c03103960292298c3c9161513762eb8604895f28445b8852116d904be2578ce3128600d402380110b360f7c1f9812f100e136c0058d37292e137468693ed18f6250469944dd885e34ca26dc749043e518a257c94319c624a424d949b1a6d04be5f58ce3008e166c4a1803507e2201ca4a83df293204bc68693ed02f631ec60f847b847e01b43b3412fa932338c023859b128600d41f88807210e00440978531001504bea4c88090eda203444a88110f2e201c41b876919c6250c01a9495008e00442cd8bc10a9e154c69b94970b4a20140978c9302ee05f49ef8d1f08fa11ec26d84dd09a21ad467e85c50ce20ffc3a884ae8b4b011c4a1949910221e1467180350b4a048499845a59a6e525c4068895128652540238ce30b361692a4dd3bb1a3d313e07288a09253129424c8929189d494e929889ea933011467e549581f203dca4a54978c7a18eca4acc9327be347a925c7532495449e07c849d1ef718ec23e4f099e123a2c24c8e829e13129424d8f7a836706cc08b4d3d9a7a0a6a3f3c37105e21a7c36f8f090fce1fc489352798a42089c93c5493835e08cc29a81f0a2734a340d6913903e2524601b93da8cd3214442241858cd20612a41c6230e9506de0db9482a91f0ce41dc5489837247942469488a91b150c95d548b8372522637a83b8a90f349424d8ceaa90b083c0f654838366) (q (ReplayFast.packedGroup 6 0x8942949514a4e7172c96e80608ddb1bb424389da9a1706e4685527183721bd495d848d077149be28e9100a4c3100ca815251845e457c0f652438eb61aa436b40d781ae00a291cc0af172d48de15393710b2548c6117821503da2e6605480af20f10bb605a80ad20f90ade15b82ed173111f607c847ca45f1ba438d522d8a4e2e0a41fc07b107d48ae86c91e4988f1d1439d86d68b9f0cc41488c4704b507f632585a306724fac186801903f917362e7856d0b9919a6334870e8037006ca704bc180362f02914c01b24e1483e00d93e4a417006ca5b51f9803651fa0dbc01b036d2fae00d8beaa3d7006c91851e7803648b28aec01b22b9478600d93c2a3a3006ca2741ab803606aa8e6c01b23cd471e00d940a91cb006c47251c3803648da4e4c01b1391234e00d88d28c43006c310463f803618fa34ac01b0d29032e00d80ca987f006c61f50f5803643d28dcc01b23f1433e00d90cea25b006c8965193803648e28c8c01b23c1186600d8618a25f006c897472180361c8287cc01b21f1438600d90e083ef006c0fb40c18036030283dc01b20f541e600d9078a0fb006c83e4029803600a22c9c01b0b25462e1e190cca303180ca57943928ad45e621b843d1df945d607b863d26b13ba63ab8ee891fb089c47e44698a2211a25b2c43116c9340606a8d00a2c30e14a804b878ca22e1a892c61b294131ee0b58c7aa23b006c8c94ef587ba3bd2883c227230141fe116907ea1ef1d4c9d14ee986ee3ba2877c241245d0b263ab82c8a12f0f3c8ba5085844645e281ac54b24e51f2e11f87ca860f1ab4183502f8a4a50d2810d4b31c1d40260ad92609fcb1d7c9074f3f88663702761c19f034d232636f8511080a4742334c669119113de20284f69cb3048402c818689cb006c2724e51a9b632026eec01b28411e06312878099d31b24367874a999707ac5bdc07f23b1266e2b98b7a9243128424d8fb88d4b1a942dc491b806a4f3248ac211042e07c2489d4171b3e190c6e949118a1e149c28d8bae921f0f24572490d89fe13e43748542920f2d04a6c895c920b53bc4e648ff8b420fca387c6a10e1d23f628d910691f31d8436b48f18eb64fe2474c6a906cd06162a481230309198634e820188de12cc100917e8cb7198432d8cca917b1a7c45e48e7a0c6388246fcfd109323f9246ecce91ca2402421b8e44917b0ddc91448ab93363f847ea842d1fdd209e34e8a9911911ffe05c82cc8e1f11bc9af46b9a12a4dea2fac0a7297916462cd8bbd0b5644722c7c37906fe2b8a2c5c0cf2941161667a8b968abf0f248c54533a55a21921fcc64307f111fe3078c6688d3101487b444b84321d2a20bc5a10c7a0bcc3ef88ab26850fe608183e9873e0bd4842911887cf06b41da43d78a96152423f42e3845a482a0fcc10307de201c40988370ece105c1fc92d68343029c8e2409b8baa10bc30040278b3e3772012c6d700431cfc38d401baa120b8c04d890711ce24842a681f9122a183c3a881a1003623fc36f89050a5217cc99988bd29ee4b2c48991eb2a25006e0d0809b05c624840fc89152a12241c47380270042009400d83e707d247941eb89108343112c171809b034223e449088e7019e0f241e888ff11e2475414f82d70e820edc17b824322c107e604d844b05c6248447381f907920f4447f91b911e107e6171844b0136239c2348913044e470c14a8921004e0084012801b07ce0fa486a88ff23ca46e448888f10dba473492841a185c6026c47383e907ce07e48f289110342248436e853312261d4c1e782270e1e2432299c44b08d20b8c04d83e907ce07e48f2891111ce24841e79509120e009c0108025003624541ebd1c724a107e6171809b11ce24841e783d70136112c171892111ce11a448289150a5207e21ebc2e3013623fc49088e70abe244a0fec26904b5026e17188e72a12241c013801b07ce0fa404d890503fa2444202890d099a12fc46f8149121e048c76141fd8a66237204dc2e311ce5424483844b019e009400d83e707d207f44788905017e026c23389150bee393c2028911123643ba0fec0270042009400d92511226542448382e311ce147c22583d711fe067c11380cf0042162c1f383e908ce245430787592202219486d81fd12221ba427f890d041a441c47c80a705ba090c13c9233044e022c46692430232425c46f43d7819e164401385850036475414f80a705ae45ec12d8269061d0b8e225823105c602cc91942e38896033c17183d708960b8c0678585004a006c4748269297a47c43a0912504b90f5e30d94a123210b8e2258467089623c4a848907122a17d448285f707ce4e6448886f911e206f4482840505c63f841f390072042036c2c280250b1e0b0415a8e4f1e7e444415883151b960e74022802f07ae017c3c187fe8beb245447e892111d2112ca84890711e217d413d87510c1e0f742a680db07ce0fa472c82c1078e23fc8f289110dba1ae42808905080a080c8109007088a209c6e58873005e1a849a54e598896542448380250b1e0f9c1f48fe1205e0ac48e2874127123962817d509120e009c010802500360f9c1f491e52a1a244272cd50f122123a647488f08d730f9c35c8904976f1d1416c45598eae156248dc0250b1e1d0437582b105b523761f383e92739215e36f94f68e4b39640728dd889ef472491588568897) (ReplayFast.packedGroup 6 0x77432484d108d645040b1917c97bf36e45ed878510223f542508bbc97b70a3c08e4bd78b32420a5e8c5a123552f3e1908576900b1294402910d11fd2f1e0bb817f0d7a3aac5e388ff10121db496c8fda978f126424f8fe928263fba5c4c02302992dae2aa81df02f52a465488b6b1da6127c7594b6b8926125475d4a919d9a3b6250bc08502f5278e36f83c924f1251621384250bca13ea4a1c0ed09b524a60dc83bb0772180c9f991e48017002c6744925801647ea470c00b19ad22e600594f89047002c548474b801653f23a4c00b1a191d1e005938e8627002c18947438016520a39ec00b280906ae00581aa8bf7002c2fd47218016516a2c8c00b28a915e600594648aab002c5c44551801648622a7c00b2525136e00590ce821f002c08742bf8016465a132c00b117108f6005914c8443002c390421f801643e210cc00b2145084e005909a8347002c3a5417b801608820aec00b015e02a483c80b3045e033c11094fd23ce09ac511412f8016077c66b4101801a00140504061893218eca0d4055868e0e62005c92509b6002c08040479136164a008c3e3047a01dc494400b8016087c3a48746801704bc02a80111286011c49280610426086419f800b03da304465e815d17b504be13280558e861cf402a40118e861cf400880558072173c2bc40418596444a008c3df1286011c0088bf3178e10f40208be327da153c5e78bf9047e0afc2eb80550c76068a020c03500c2175402a80f9093601044088797026a072c5eb405587be2f9c0bd93bb27be09045fc8b6b17be12942c84011928600d41ef804700aa00446138551025e345c64c843100de090407b91bb1739004600885518a9e099649282648a9f15442aa85cf072a005c2c6842a8023250c023892500c2084c10c812f00220cfc9dd800b183607b4662815d850e072c4f14011808e01544a1803507be00440ae93bd094a08f421e8d1b19b62e7403791ba8023011c0088c53117511363b68bee825f00d4030844d025e153c2a880f9093622ec408879708ea04d23d8c63b1281173e19f92cc8af31c6c22693ef025d154e2d0914e84cb11340978551042608640f6854f0e7a1d0c4a2421d8b121a420d1c59700221ecc977417b8aa615445e893b517cd0186030817b03464eec9ef8c9a834705ec03081a31936323c5e880470016322c1438011124a01844118c3083471d0c10c8579077605ec10e89430062011c49281a31a56320c5fc8cf122c60f9407c823f00da01548dd88ba843b1d0c10c8579077605ec0238011043a249418a81a31a5630ac6418bf919e2458c1f280391176173c6a1880718ee421c4a0828704ca18dc1a3830c8347087418a864b0b46068a2bcca1702f6249410982190f6207b4023894309b615e2411c49b18ae22ea020c59b0081136e26d800a8af31ec414a857918562fe40e5803100de34ac07c83e5043a249402a8823052231dc11e82c12639208e02a803100de34ac07c83e519e2458c2cd84311176201c408891b0ece1e3441188e0942f24946628c3b07ca03e450b87b118164fb4661806f124a30ec0bd8cd317ae00b4023800b00220154143823d1251285e0bd8cd30b46192c10e83150e8608641dd81a3a7d60c3400c825b07120cd20bdc9430652068c60587b118f208fc0bd47b1843a0c543a4821f0596444c3a3c29105b905ee2a88553124a1d1c9da89430652068c6058cc501f218ec1f280470b32004450b87b117ae00b402a801300ee05ec66141a38aa2154c4928747276a250c1948cc501f218ec1f280470b32004401881a318f208fc0368a170f5a1dd402a8bd6942f175c66841a392860ca465e85510aa624943a393b512860ca49f68cc300de00c466280470b3201045eb804700aa20243b688110f0a201c2a88553043a24943a393b512860ca466280f907ca011c2cc8011062a1d9c11e81a306ae0a34939474780c2321c1948c30843b466c10e8cb9193a0ca44a1421da3360184642864b062a1d1c10e800b04be0d9c187801920ce0c342d1825d186a011c3a487430e7a084c10c8c9d07764fb41658ca9196e301c8d18635039610dc3178a1680c3018418e894280c3466c4a18321193a334c5eb802d008e002c5eb8043050e1b4c8a98177198201828cdc943064e0c8c8cd800b19a5466e4a1832723360c8c669519b92860c64191831504be0dac64385a30e8e08741b3864b061e0064149825aa29f0c848cd4d27839a52fa098c03502610fbe01a8135221a0fba64cc5530aa232649da8d26a0d319e42bd90fca0870c84821502f8b3600d41fa4ceda15a00d49ba4cdb8aa6154407880f9091634aa5b5c6370c7618f48a78c8e889b2dac2264c7b965a27041be8ad496d714041098219124a07c2283c5070a32140c5be450796e2141c5b54a1382b64af2284c5090a422df2401c4d5092e2daa226c8030aa21134461d0691426140c50840558086011402a48039006230c68b842d19d9230e21c843319b5200e2a8855521ca200c676843f1821200e21c843b184d11362a78551089a288450a850b145111362a78551089a40bc5b642e984d20ba4124824b18f644b49144201918a200c461884704014d2e350935e8d0f1a1c33f8592a68718f42ce87070bae19e445190910faa4d8235cd2db051e1ae2453c5a1093e10e43828773114d4b769b18396a55b)))) (q (q (ReplayFast.packedGroup 6 0x133c61d42ad85220acc1568619055a32e420882d125920acc13682cf04d6343489b824904d20a44631809302ba0b845f5822f235e32a43b589d1078e26f2170c2b31972104489b829118c64f4c17088d3058a1dfa170cd3305c10ab6124826b19720a44631809302ba0ab45f5822f197a1dac48682c51d5605fc6dc476b85860b046f9817f1aad0ab61598cb9082209b4167826b1a1a44dc049824923ce092c134829118c605749e98141066e04f461891c7098a0ab43a491e10b26079c36b87370cae13f424542e1962a0f1c5af42379c6638d414582e0812708dc0ae8ca5197210448d2875d08ba330c30180931c6638d46a6828d05c32a2452a4093858a024c7ea8db91fe63f841468431127d01566a68e29005e0152049c2e10126279a02ace331a9a38a46f38e371c1a12942a9863d117605dc88788070d6a015230cc75d0c6a093419686190cfa311a11bccb908220b44134829118c608dc0ae876b11ca4b2422e916b1a2f180c654c8d3190b0b140728db891cb318c1598cd311ca0b146dc80e5099e45aa472c8e527a6168c26791590d22192471748e5990a23923b5c76b234a4b243ae868f18770b041618d331cbe0c9457148e5899e45423b5ccd3099e45ac17292e3187510263ae88e50c6908de1598cb9082209b413582cf1a1a44dc168829118c609ec11b91a525921d7422e84091a3632e413d829118c609b41358411059e3434159913705a208dc96491a50eba1174469840985660b0c16091471cb6355c7278a051a660f8c9e983391be6384c7218e47005a03dc1208d17008a2f6c204876a846f0acc65c841104da09ac1678d0d226e0a4463182371952346e162877f102932a665c88d39c6a2a2468d423782ba32e4134829118c60acc208826d04d60b3c686913705a209241258d2b1952179c1568c351862234c11b904f08d534365f18d0d238d34ce16182c11a6d34ae2c982b305860b046548e5b19321a0469991509a3709ec7198e351a9a38a4317802f18de16ac7154d178b3600bc5ce93b31c8d318e63182c305823892642cc851c6532a665482e5138534360d88cd69973057415980391972439c66dc24d29911dfe6dc877f1fe5334ea728cbd05ca254c1b78950997b24bc17289cc986330c417291ae99730acc0ae803919d25322631ce17058a3e52608c5dd15130b1463a490d9a9a05fc6f34815902a3fca401c90d0a7918c66da8d67095d05867e68fd11d3e200c7e7415d82c20acc0ae845f0822180c3188a89058a38cc7148e2d1a9a0a342178a54951336e47f98fd51c6a3f84146843114a918c6159816102ba117c23384110c06119406780db04f60a4413491dd01de08c41598c111b723fcc7ca8fd51c6a3f845fc94e50862166c3188b291a0a280c57c8a8915a930461628e331c5238b4317842f16552fe66dc8ff31f2a3f5471a8fe10efe10c42cd8c111d550aae017880482c30acc067845f05820b0c15a815d1c12396c5338cf501de355c3018bf904620a34727816114aa318c721802f0556389452b899713ce10140bf83c514ba37cc52591e500764142155c2b30556095412b8393002e16041ab914305610aae1598c611be6390c198833f1c26450c72f93391009058606782b305860574077823114ce33d45fc845f05820ad4704860305a21194148826d04d209ac16182c102c2052c4918df282c30b0c15982c11c86389415a8e090496092466b816119a6336c8a382ab29d21b6464c86871be632e42528e5e855700a415885e70556533461ac68512871d6c38d42ab9182395c27e88c282bb03b40ae8039019e439c2bf8581049a29bc8e280bf05623344027854e82bb03b401c80cf08ca117c148826904d633a453791c5005202fc4a181a902ba43840f8817b186a0aac3d085810bce44441a2800b09a10aae01c80bf04d600a4067810f055632f4915853a99e338147d54ce9849a0cb48968f2f2221336e1bb898b078a26f266bc2ab008d334ea0089fc808f092c0234cd184f2479c83d817a99931cfc39b86d6998b07a40f1817a9987318c1708ca88adb00bc021856c998300b4450494381da250a65ec0cf015e06b4946854f232615dc83e9079186932e65a283d1140d32de265846a995324cc1e88968993b461c23549718bce002a2b6c05f19661dec2b6934c92d725c44b5866312e5326e64582e51991250e01b8943107e15da184c3090b2532668f0821e991f23ac2b1845988b211aa637c59b18dd322e146859b0b91321e02185ad267d321635e8e36990717ec05d4c79821200a263bc2170436045a38cc0c10e312bf61b88afc98af342453f4c3b85ca2b8261ac10d02e930c697989cc8f6b17443da442b8bca10aa615c5d72115309e0da8c1b836200a2608c17f051234120aec231019e05740774c0b842247b2603c13b028644725fcc23517e7033c0bd46f1883a1bc4a40845897cf0e0c8de4be3855206d48ff82da97bf43b45304bc7a23a0b7a3bfcf9527a63fdc35e8315066e3d7431e8fd5005e506c86184991fde3fa40858fdb005e1af42cc828f0b5644fc35c877f178e12ac71a848b0862139c7f04577809e01340bd40558faa01542bb488785964f8a40aceab1b720a3c1b58fdb008a2f6c3bd87850ed22044443881525b612ac5ef8fd5089216ac08c859b177a44c499d84a509361ad43138ff71fd2) (ReplayFast.packedGroup 6 0x46be0cf9282a357272c56f837914bd466e5ac8b290a462cfa8ccd07b06c9110622093f12369425e56a8a5506f62cb2508cb6d13a6284484b8b70a32f4d6c2ff517d91562c8a808c33716c2160c12d4ae9892e2ba48085163968a0f3c503515d9b6a0a347f6437d86fa2d0a8a9c37115f1453e2178fb0854f0a9c1dd514d85fe0eda8a3c1b1194944fe6d4828d1f7d27f6506837513f912c62588f92a263298c5218a4b14ca1f9c51d51159b4610f46d65111a2ba48d2717ce2f13a1443e292852917490bf617e83b4a21b1c7c87cd22f0a792bde1e08af6861342d457142a7854e0c241dc490f921e2b4a876d34f29ad410656a8ae508d22b72805c519165d372e11589c09aa3372c6a8842f1aad372e21e84311b952a268208a8920162a4284dc557252e426a867c10f2321432683e8050a147043c411509b895e146428d8a188a671d4c29991b4a127147428b8b4497834e9455242e18eba4b0c5e082e104ca006a42ac8550345422e53f83a7874e2a9a42bc3c910ad420e3248116a0e30dec552505d810e1092827c0a9015e00a255ccabd157107ee02a81fa9fc305c46684fcd87922a32795c13d028a00a2142c2851b6e0a0c77c4285851e0a146ba4efb894a12747e7413b828604ec0144ee5a83e2a92770caa506fe268a766caa1154a268c55393a115352af69e08abc9caf3f4c7548ff50aa63d6a729c7231eb539466d78f8902fe3a7a727c3cb13ed391e8f387489c1314747044e2f94ca0dcc5814e2d85ee3042715ca1f16f22db42878a14943f287c4614447888e27a428b89ea888f146c2234e0d8b221a2a704c52913dd273e290924a8b1f163c704837b139d38267048ae28d5f1abc2dc4e0986fe26b2702c01b0e35380601b85549bf3198c52c4a2b8a0628aa6a1d07b20f20e62643c287190d345e2bf85890d1527fe68b89ff078e283a69fc2bd1c0d34de2f381a29a67179c3d04c759a6631d230bc76117824b0c31a86d70c2e1a1a695cd2b1fed34ce21b905c9a573f5475585531eb9346e58583c7165d345e1e883c5162d2c1e1e88ae487970f2c1e68a0e865b27041968b069a1b056497e92a89a0b4a248504ced894a33b2674c7550d89336e50689f706e227f241fcca5006e20fa661c73f1985334e922934a99a302a48f54cc38bd60b024fdc6f520e127762dc859282eb00740ba498f93f6263c4ee4cbd8b22445265cc945118132a601d90811005329607680eb02f5326e1c286870dad321616c82db009a2fe2631c0af19a1316e94c905e98771aa41c288f098631d6c2bc4c118706463a5fcc23d04f12c36155904a95fb2cf45918505167d2ba62508a9095132a4425290409253045c014490d871608da42ac8550d5e164a472cafd16ad234e115892e902b006c623477f81ca34123b5c03929851cde2d5939a8de700e462d46d18936129472946cb8e4218c608791408c0f37a46fa84991bd915b669f8ec8882337a46f9842f1bd50cb61bb8af8858b0b1425084a31f490b167cf84a51f850b0e24f8e9685831ac43568592857317940d142b58b021e82156c6cb0da2068a155c4a5094640520bac02302e9097636686d5034509361468c6e846f084410d8c070335058611781ec82bb466409a40b7902a3e5204bd1e10dad024e0c7819502f501560498097056600e48738055049a0b740678cda812f01541498093056602dc02a8039222209340ae8096816f0154159838d065a0b64159838d065a0cf412480b700aa057416e922904224a6a0aed4bd18b5024e02a82370556024c12e82c51fe6326c7ea409780aa0ab404b816102ba326c79582b91fe50ab615a82c31dca3d146c68c9b1e7505866dc82b91b0d057679382b91fa9011e1dd86f3008d02de0ae827b0566015493680b70822180c11b809318220aac0b08c8504b90aae6dc82c51a9905860b0856d005638a205bc039016d09767198c9b1c510586021856d00be2ba47e9415d82ba058211bc2c30582355c72d8e011936390a0b0c0db056609ec02a926d297a320406784650e761d04126832d0bc6188c8968ce904ba485c46b8cf5002e39448f883b912524324325871b046e2c340498c1102c215b4318415d80aa05741494257986a1cfc478415d849209ec159838d067a0cfc196815d08ce118c204845d056602f420886030c6a1cdc02a9229046e4f24a668c11056602f44ac8c851652230c718415d85660e34196833f067a092413d805502ba49b416c8607046e180c608895905ca2caa11bc2c30582396c72f8e011aae37cc2cc81c9008600b42e487bf05ca49920aec2b3071a0cb402a94bc812f3b8415c8efa812737e41628efa80ab0ab40498cb902ba0acc208805504aa095c00b803b0b020ac40d68ca503da4694117845d0ec2180c1cd8c6323c631ec3b58097046d015665c8411055a024c0ae805518c632948d2846308ba1d8430182ab18c60acc928943b0ed608dc5448c8517f11dae16182c10ed6396c14589968557050419b93851159015618a8cb905660ab404981bd21260cfc19882ab00aa0b147558fd51fee3d74018880485570b0c1608d571c86397c6f982ab1c250b8662392c8855b32e41488c630822024c0ae826905a20ab4170925119a61866964912285c30acc1568cb908220b44134829118c605749e982e1259211748b58c3b1a2d0b8663188e519a6)) (q (ReplayFast.packedGroup 6 0x4aaa831c74120c5508e00f937e94fb1c848a24a6b94fa508a4f9c9f30a4e149453549f393e6148c4f45423a01a125480d503da092404c24c903c91bf237c7f84dbfa84636fc24a8dc6a89b51345a252678e724d4a328d3ad23de0edc1da865124cd4c4ea4f8ea6a4a74c4c5944e2b9c56142c2928a28a017145c8055073a4a60e62488d073275a2444516ca2d0a1a28a2510c5c323f512be51084aea88b0054a3e5433a3de4eb485b541fa3de2b4485b492b92563be29a9c73f0e8a2152983c431087a40da6fbcdf7145d455e17b8e2d0e7e0eda885d1b9229118069e0860094eb442c6e2843f1a9d1b46a2291891d9e126475b42c5a3f213fa141c2c5099e0b1414191570da128f653a8a3d15c51b463688283058a4b3e9a992508da30b14368828322af04fc09c92ce8da30b1414186d122ad2ba69838b5e8da30a4c57446078da2181aa03cad915f60dc45a146d18da250cc72253a383c244740494ae995d20b14141925102820192574c2c5050607ac6058ae89c1327f44f34dfda37629626c0d40714050a0e90482829917279c04a893c85070b14266945705060a4c162941f08ce189c96191cf287a24f453289e71c1202542a18e3f1bfa39546458d5285070b14a0f82831ae64e8c14992c31b02473c21e943ca8af0a4ca0f8d7314aa11742a188e70c06431aa2ace4d085e3902a0fc2c5283e119ca1091d8a89f01e404948e591ca2b7aa1ccda101ca385a210c42100511afe3ab86bea84f509c193831b1cf9509e75683191ebd505ea139416a86b00d40178d60a84f05049a95421832a063c2fd541f858a302c8504ae988ce2ba2a0bc14124a14d4e05a80ad22a741e48a44a17965a454c56a40818102285a59ec74f26a514565038b3d0a2a2d128ded1bd1279502e1bb8afa917312dc45c5405a1b231ba162d2070589500622b817aa7f3450451f52a1a5423f243848fc0a7e7522c29d51f5951249e2162c2c5052622b496191f4a7e310f46e053efa49e13429a3c43d268d453e02a8a2e858b0b149f7914f218d4fbe23386f3218d4fb62cb85c8a7cb07ac8ec42c59ae60a4c52a42c3858a3a3c1618e9c9a6f34dc3d05115a22a352a15bc0e5056d4f7e28e8532a79b1cfc8e64f4d86423d329a3c033268d4f0e2eb9346a78342cc1f853b5a76a3886710843b087a3f02710ce25087238828a7d05f08ba180a838c1f527a61c7a7e8d291275a510a7dad0571c523f5421f8fd09cf70c7c1948e7a9a37346c54b4f9b865241c2637cc6f1f3610e48a74c6f9f463f042168fb493370fc44cd8c6ea77b28ec52583c314c924b61168227125922be45786bea77702d405691cc9f373e7c2198f9aa77317ec05c53b59f463e7c21f8e18a76729644e2837f168546f68de892ea74b186c93953a384fa0a246bb53a1827a08829c2c1bd02614b3e30d922886db0db49c292cea0e31c1c6214ee59dca28ba639cc73146537fe0f580bc9bef41c453f42839bee509c14782831bfd0d8e16083628bb311242ec405d805e01729cec5a321cd4e6e2cd859f1f894e3e01780351abd37de7118d4b050e37da33dc21705bd113e109844e8ceb19ec2b88674a70b49944cb436d86da26b41b98ace955f044418849b994fe26e451747e58fca2aba154c3b707720aa460d52af82f6043c957535fa882270c2e1935e9457244428c8a2aa6eb4ee4597535f941a2c541e48b5ea2c7458c56c535b90f62a729acca07168a0f2458749dda25a0b7c15182c113b94d3e5a18b410b8629629a6c1b720b92636095812913194d0e56a8b2f079e280a99fd33f1c7e073c6f4533f83a2072c75a4215842a521299cc1b709fd4c760fd94bca60747e427d43cb88de0f2a661c74519854b1696284d0a35300d48d452fd822200a28bcc2cb2389418e35780c095d342841ac4a9184260532544ca891522128c57448e7a0c6239c8bc842d1c3949961bc94f2882310442b6c56d086e10f475850f984e61a92088c111021a05ea15cc2b9085126e61bc89a286db0de41b689b89e2743e42a14c318eb61b5a2f0cf1325fa499215cc5e1057117962f085e504b9122e273848a8b1f163c4cb94f114c52fe661883928af315e45fc45e38d06087a156c5e70bc60ab28bcd0631c3137ee8bc8dfaa5fb3c4c4df84a120914bcea459394a5df180c16652ed8ec611aa971c1fb23894b6642a84d0a55f13ac247524b8546492a94dc6a921e94a4e9498a2ea53329848578b5aa52f1194a655293950a0dcc4d1528985ce258a941c21705b549e652c8afb06e6271293bd50308d549ce0e98694a4cb406c2519012a4a74d8c268524b84e6164a922c2c1239948ae83d8360a4332cb459585c314a9423e430908f26050ba61c082e8a1830c7c9a142018a1a080248dc49b123506ae11781aa8797088c86043a787960e9a402c0351009142628f8508a42f0154a5d520b8b02482a821c4a52085453602a92ec85d70154175501180764042377c6ef22991bce16586f28de3187437844358c9610d25f1c0d117c52f9e0b38be6a2e71d5c8b94d0182ca34020c2c223030947fe0179252a3f71d5495750c182b643028f6c3c324ed1ea61e487a88b930a1c2e451eb80aa2a5a8f1c0551dc1443e5968b2f0cc62c8a510d09b221e28828dec37f12cd3b867708a2e854f06c415351bb95f60dd45a150838c96420a862d0c51381) (q (ReplayFast.packedGroup 6 0x45f4233833104a2065c1b581771cae4ff49a7909d26253306a9b84cf1c0245f4370833104a2119c0c8819701b6330491080eb194a0b2c9afd3fd0e3e0b6c3a083b726bd4ff62668b838a7a150c2758b82a2fb4ff42e746e1846a48840758e01284e117c2c090d92a6e0b2c0c880b1032e13348be954305961b828bec235098e3804a1385830c62065caa28a8922f9551611a9537059602c40c884cd0dc314f42a186e10e264772aa1c71f22c55506368828d1acd33067e98e9f1faa3f2c6608daea19f38a47e98fd51f96313c6d7501586ae09c486786569c0354dc11a8243202a091491080ab01d638046ee5015aa6e08d406792331ff70a4416582d689eb404c3179014889737047fd8e3f2026313c80a4087810e13d42254db380760cdc2aa44179b66105c6d7553f8dd6250aa9ed2ab0e354d7e9af85e126b154ee2eb8c74aa73398c785849b1e0154de9108acd807202fc03e92e295074ebc5668a82aa6b3e3c7cb84991f1124867cf89211d2d338e67185970b3a406a556cab921362aa455644f589ea10a210ec57f04392c365868ed6a4cf499c25e545586423fd299ad43f119929a63178a68a60f338c913d2272036167480c52278b2e166480e50b398fa366a63ac59d0c0a42cc856405d80ba00bc99a44ef89de4172608d22728aa272e98384372009177663a85dc8ee716843b9443f887e390472d84391ca910fe21f90190876411a21fc43f087a404a4ceccc31821258e8c88a66928f272c1148962925b24b44a3899caa273f5c7a983211d3d509e01c825a9397234c4e54d3f9a7e390aa12c079236d466e79d806d1c85424e8498fd29a8b00cc6a24f0d87c21cda6becf0d051a0a046be4d999b3a10e46cc5093a0363da479c8c7d20313cfe6e28f3f1b793b1621c842f1d89402e6e28dbd086e353a641c0bd03d2320a563c26924d92a2e5458ac69ff32a745428a9f0cd22a32283d19b21262af459145058a0e14742824abda016466a469c22d11a52ac69b3929a879b0e9c1e64aa9957a148c5644a87928a13e24d2c9a5155a2acc5438ab1117a2aa25c8c3df07c23fe24b9c5470a9615345c849399712109a49bc5210a3e25ca49ac937126a147449c529b806e0532581c36f1605460e267868e86ab05641aa51758e9e1c32494d1e712512d4e3a790a48a0b141c2828b52a1f3509c56f50c99b6e09fc77c4509a5f2045a035c50900d5306e1da82a5183543060cf83b0a1170bb425e4441845a110281ec1a30b7247e25e3cbc71b6938c609c822098ef28ac8c18e08978f03947184a6b8522431a4ddc04f2451244684d891091bf29ac81e48dba882237a16fc2df18ee2f1a181c3032a25216614089ba8a13142446d4333866621627e8c6031fa1393e31190f89c0b0e1494d4c7d857a43021dfc3bf18f907e61f081f898c708c46314cd7802a432232dc3df0cb5326e3548c9a808f335c0234b6b806e2daa097c20d025d2bf61909174945b1d6c7024a2ba84a297a281c50315f90936017824c80d701ac5158a2c962f182c30687b2960f045432a951e879b422c5838e4e877f0efc1e68b16892307c40d481af09212c1e583908a8ca704243295533a0b23e92329d06f0ca60c2aa98cd81152d54be02a940ea50b536ca459284aa5b015454253ef84d24fbaa95c055178154a61c3944aaa4f2d8483781670e95549602a8a7eaa4709a4927552184d207ec16e551fa23a44b416d551d83a609c43a291ccaa3715dc13c5427845a25424c4c9f3095d24c64f2893100b226226e7c66329b90d4e11683529b7f36fc6e748efa84e23baa8cc7550c65545e01d8554a4a704441854b83a4a60b6a496c9471259236e46d8b829223244459f551594de0b6c48a80b8aa274154014549ba9362d72a5bc333296d53e613594f8aa1f09ac34a550d80324dfe9bb858926fd15a62b48764a93f128ca4f4781a4da1e029a9c76509a24d4c25e54a1872e52849c984d0858b06dc16250cb854253f23c0d0cb0f01475e89791d729f93c366ea827f1e192e0e5c18513175d19062688641072d4b161cb92c525b9542e0a2907d28c954268e89482aa0349b423554fda23a0b5aa7cc2d10d29360e140828d1b0553de11385609c8f051472354f3802e096a360c7570d8153c62b18a88802316b400854ef9ad203946f754e99ace039430354e198d222ea14bc39f052d432e30190ca89cb139490654dba30e4e54a814c9984da0b4464c54d9a136466aa6bc55b167d50dea329444a26b02b405a8028809300dc89a8049020e0ed2715d135253a04140838ca4943f287c7159436a97f4d2c52d545b89a24b74a2d8396a9772c3c1e08a06a6df270ca20949b05ce4dba84ec4a1093e427242cc19710b152de0cb93daa9430e1c1c492dca2c7458c06b86511511527e24f8e9e9d5b3ab42508fd6a5bb4b74268549980764c2c9fa5485a78a2e140828368a907085c10881eca7eb0b6489782d70e8a1d0488e810927e9477688e82da8197032c8ee54819712053483d810906d151fe8c3947f046a11aaa3fd233193943b69d682a50851243e03791fe81af035c876949881af243ca4c40d381a6035aa3ecad514060f045855401906a50029c6c543271a065c0b0546583ce07840bd4b89802e2e22a2dd4332545494e46c912c8ca7194c9484503a4a6145c2818b26a8af41ec1b452ab8dd2) (ReplayFast.packedGroup 6 0xdf60378bbb1126484a0f0c37d016616141be82310e3e07845f9821b24690df60f78021186213440a2842b282a083c10d81711d9a0df401d90e0938f39ec4e38e9c885710ac3ae81ef0e261c7c0108c3109a211ac25c8dcb191e03646624c8fa906323c1664dcb81b23772215d3dd0e261c6c868871f03de1b0c475842a86fb2e248b34025828a0df4891875b1b9600927e6cad3251e2b726e5c14506fa448c1b6867d0d0630fc068912d0eb6435ca578dcb0b2609b41494dcb8dce47a236bd3bb20ca0d9a1bec14503de0df49f7858e86fb1d6c35486d70d060df438a80c104e61aa49dd906511d10df63ad86a90dae19f4341912d03450b7e4e2837d15b105166e581451f9a0d1438a87170d0209440f782df047a164c9ee91a5054632727f0d0910ff50b7e0f78dcb04ae13440a28fcd068a1c5438b824f04a2483c0d18855096e0a8c16f4fcd9b9614dc8f78339028a095c0f7802109a23bde25e8ecd85da08526e5c409028a45bc0fa81ef08d61bcc8c341459b9610248888145027a07bc23580d303d60b341a18713191d3b16325833b2a4e4f6a6eed4650e3d26c639e822f09a11c66389921e8d87540c2a7d20908d514e63618ef280431ce401041ef88c6116c6ee856b0ebe14e425f8ecd17421c640f788c103e21c7c38e92232476153c3448ec48a9f14e43af871d0dca37742b581f1035a085c91d92232a0e13344d884cb1dee0d94a31854e9def132c697912318dd3b363af853925561c7238cc5390ebe132c7668719099a15ac89c8ddd252e3bdc0fa81f124761e840d480b529f248a238cc5870b02491c38c4ef79bba15ac29c81f124764a0a766c75f1bba15ac29c871f0d1207d40f8871d244648ec762c0c10b7209d401c91e69caf090c4564e2ba8c23b1475a84331d613826740842f1cfd27261cb89c907353806318817a8857461c16d80830855217642e83f49bbb3774265875f0a72087638f871d043a168c0604ddd8a72372e1a1871e9b6704146524d3d9fc2419219ac6d306693236974889309b907be872905d03dd102e07c802d0b561da441b8b170f664e0c23e840b018e1142639cd9d1b221c1c6cf4c4b825e350c6524b998a52147c5644b838b0615fca11937693d318ec0068003093246141fa47b187ca1ec24becf8d1f1e3e444be8f888a9f153c4f4499189d2428a3cfc40523b516f60ad88450ea608ac2b08867108e4b0445885450d3a32ac5b98a130b7a15743cf80570b324cec07c931a908b01641bf93a682bb18f407b815c840b1a7436e846f256a2114423885110ea08148bf4985930a26541e2899096d7032c0f58e2a853b175c14e47499b962ca2025c5b3009508ee11d87488bfb16743ec87db0faa22342be88a30bfa2c362dd8672959b119c49e4a7b8cc61b0c9a04a23864232320eac225012a07523f2c7e518e51216242858506ba121411880af01d602a453d907b194a153c8f3827114451216097835d08be2b34971860300aa28bc54b8d51051a30421aec35d08ca29ec58680a7059a094412780cb297a49cc268848524952c361ae846514f604bc1288a67059a0cc4233876501960a8c839935324960b443904a7b825e032c1cc45dfa44e40748038eb91ed63cec1f185df073e2bf2129c25314f52aae864828d050235d21aec12f01960e6406780ed04a20b2c64091c506ba1d0480a912c825f2aac118812f246517d602f913d26f504be5558231025e0e342fa80cb01d6084c94d4aab825e0e3455585f495531ce4a75412f825e17d40658aa918be052a55cc1fb23b92aae065814a825f2aa42fa8037019603ac0768e2b025e05ec054907b072d2aa619e85f494574c7c5424a118c5e37522fac291263a17d41658291190127f64e4919093d32abc1b44631897218c24d2cfcd154d012e0258d3c8c833524a598d9c8beb33d45cb829106d619041c0838d0662090c67a85f508ca119c2b480cb08be20fca6c89e90c06230402a89a493d3119c0658055076a3b349ac89c30bc218bc586499d8906442241fc5631e251906148846508be20fc32086d51e261c7c1e694d91fda433c9898db529c23bda320ccf501960a4496e92c50c825284a2d83b30c06477c62594bc91b7119c551483f88be11941b580cb059a180c41f86d51e261c7c46094d926862b549898a10907f0b341228a670522033423280cb25ba0e5c8e194a08dc30a44889463fa51a4fca11ac8db1555032e3708235019605049108b990c7d032e11a80cb0dc248c40cd463f81d62daa065c197133a03ac37080cb03221d2c37080b30152439c2c082b125c5032e4f486e10c7e00ec09c883f01960594827483f8dc204e409f89fd107e032a4fec6e10166032a4f4c191032e1b844ce80af194a479c14880cc933b161437049118a863fc246dcaa91571233638f87648dc354dc3708e01099e133411a846708be488405580b101d641e46ee817b033a084c08c855501160b2c87f8db304a223345c1871f1222236c65791dc91b7267446d943c922312c4488913e91b731bc4fe91bb1456149499a48cd833a022c5c1871f14b227cc46d8a5f1c1250fc46689e891b727cc86c90e509e6426446d4e09933a297c637943f119a38226a8cd5120153306a2381168dc354dc0c88e0122fa1b84660922101d6329416583312a6e0944267917d08ce065c9af9537099e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45941b2845d0a864ee41668603118250f48a58a55030a12c2040c5fb01020b320c2c069138219a459684cd11d501a61b3947d07960e040c2806916550f2e1b38177079619a41cc43cba8fa0d9c1c28b2d11d60d9c1b58a030a622cbc7f28b23164e12fc592869d07950d9e32e8a030c1a2cb432c8b230f4e4f3c57c866704d254c4a3e865d1406183459686590a622cbc59187a7279e2be433386810d12493c1b3850109510d9e911836689532cb45928a031646048c0bb8531165e12a42378b271fca13421b3c367043630fa3d3c755030a2caa333c60d02ee50ec5018b23024619645968223030a2cac90c8755264e2c9485881c11d3119763068b2d02ee51f42988b2f2a621c7c280865d08ce2cac121943b243201a4333924f164a1a748fe84651651199e32e84672a6251f42988b2f0e262cac03481a103a60c1a32ed47d2a62090c0c294ca8c1b51f42988257165d182e3718549104d143e342832d8eb644320c2c463118501a657c81590cd22cb434f8177065a280c58583db1202240c2988b2f0eaa25dc7f28b2716464f3c333865d024a06143ce850f0dc615240cf83db0f4e214c43a93fb251e183c305860d00d248524bbcaf90cd22cb43aa815902ee0cb45018b291a262c8a461c66911d62cb2334ca0316160f0456a8531165e132c5948c350a622cbc37488c30a622cbc3748b2714062c2c1e08ad5098a2c8c61d8b250cd22be2475ca0316160f0456a8531165e10245018b0b07822b54a98824316562ca43ab86b51202280c48185311b02295490c88eb2996032c4e0943b1de6288443388630b3a22c44168ce90d361a6485d85d51646344c10391c908be2c82475c6b524322ca447588f98196532a475c6b5138250ec29c45318a62280a424c0cb032a063c9dc4823894a2f423fed37b26764e0c96d884926411f4602294688f130e1464943ef8fa23d7c3c483ef1ea201540fd8a7f06463a2c0328f851f0e18bc55192c32592496468447d19f0a3db43e88e150f123e1c1f78f511ebe0b2c01c882325862a4c8b288f9076e035c05691992246285c83c87fd2291208e3c48f870c5e0fbc7a88ae106463a2c3fe8b2a814b0fc4052880a8fa3367c3e894b31f0d1f460158f871eda09347c247898fa2208c6cf8f870f123854a5983ef1ea20394144893e860f094412782a1060e492a411c0db1f0a3db47c3859f1b3e1e2470a94b307de3d441478cb3001247fc1638f5e8c03167c30047d184863e1c3c48e15296647aa3c4cf870f12119c41182430fa1208e3c484671f0e0fbc7a888eb10463e12475c78901d603b41f780cb0166113c1a247d180aa23ac551478980720fbc3c4825105960d149fa8f870f120b2c1f78d9f068a4e847a88f1d05660a245bd8f7510c21f0c3e882eb11d718bc7c2482385161bf23c4c3ef068a00e47c38f5f017602f46ff86f300fe1c7c7c083e71eea10cc68d43ef9eda3e1c3c48f8507de367c017824d0ffb52cc21c842f1c2a3e047ba8b6b19951e267af8f851eda3e1c2cf87891b3e0fbc3fe82911dd618bc2e447fd9d1600b4a138581049a0a3421c842f1f023dd498287fc8f133a2c6cf8f871c2a52cc16381cb1eda167c44f88110f1a1e221f7c3ef1ed91e2607280a287df0cf47458f5f0f1238540e58f87058e0c542cf94b31d162894006806f00da0fbc6938f751e3a3c247c087c789ce4e523c4cf851eda3e1c3178d9f051a00e419e8e8b005a3d7c1268439085e3e047ba8caf00fe52c43c4824305960edc3e380b903c607a412e8d4302f652b427387fd9e1229623e3c467090a02cc4a189c28f1302ec233812f0df90936317859700aa09342b98600814b01b43e28789111a44a405283c909b91bf602a8b9a8b0b360c37e452f8eba0d62215cbb9073e0ffe3e387fd07b10df61f8889f1a890b8601a80331be9099670990431be5078615c802310450516148839a804b051401281e106fa099421593b483ef068c005924703ed09961ff837d03c200940a281ef016602b4297922318de099422485a3284e0b847d08da31f3216ac9c1909517dd0b8613d939b08723efc6d48fa70c5e0b82297c1ef028a078405985370e2a1b0c65790d30016491a1ffc37d03c200940a283ff1f463884215d05f0a6e1c5438b87f90016164491f43ff804a02cc6d68fa303de3f14146939b0de60ffc7d582e18b56011499d887d0ed24e0c2008449095611ac17084d087ff189c64e437d83c21964012814503de0df47d18fc527360ffc3a48dad173a201c40487690eda168ca13827b1f5616ac022937b080221ec59443ff804a0df47d18e2500664e6c50e837d004a06f471282b3014603946d6437d804a0df41ff8fa086fb0df41ffd20912ed0df61be80b5004a051437c83ff1d3200d415988d10bae0b2c79143ff83d64b547df8fbb09262c8a1bec02527360acc37c81bd0856388c019837d1f66323479188eb29a6201c408880d10161da43c6885f111a02940518605001215cc2e993951f7e1be40de84d321ae14bc3a6927f07fe3ea2215c2cd004a4e6c15986f9037a16143028891101e2e74215837d1a9516162ea842b804a07840a28b23174207d42c2849308564e649688fae9743009415986f911d638745d088910c5e15ba5d0c033004a4e6c98b4585804a05140fa8fb108574e545d0803b25a909962358265084d) (ReplayFast.packedGroup 6 0x1ede065812f07251ea60678c3e8f4f015454d478796561d44597465da60a139c2c694ad091e28e408744d59d763b7c32e84391db2158c6b78ec11dba3b7c75d84d50bb300bc31788a10bb2105a32ecd6f1d763b7c1268edc8c73166c31c44d59ade3b7c26a8df51dba313c7604653887a093231cccb3001247fa26ac4d51d963b7c6b78edd1d7617ee217824c89ab3b7c23386f31cf2175c11f807f1dba165c6b7828d0c4e3aec1ef802f049a10e476c8ec12676105c2d5887d110a11243d98769101e109496d83f309ce11c4769449588ce253220bc59b051a51649c142e1862a0e6a052c2e1087a02921d2c04526124b6a1b9d4df135901368d6804d009e33121b0c6490c610d2e10d836528bd063683e926680c301840c680bc85ab05bc1b041f983f254cc7e141f983f23ee424c8f9e83f3416424a8f9c831b01840c681e503be474409e8337006e07e426d8ab883f315dc31c8c1f24510636379814282eb05d405d414380c24d9c01b814300c2444c14894fc8287050c0f281df00c2444c1498577031a513c8dc418d80c22ac20a1c0610179021e824824d1bb1018602880570522091c12182cb29320b643db93e524764d7202bc0572842014402b91d9015a34048dc405780a20b2c92b9187048600dc02b806103d6077c056865d004a2cbc57292d5010e25144558b0329bd021e05681e503be07ac01b92d50f4e2a42030c7ff00a1015e028824300ae4a7401b805104861be40f282930d1e2a44a6a82d50c8e002a02bc051059606341219257230e4a740f586e5196e448a028c3b7067a094419b805700c20b2c028803716f61b643c34061806e02b49d0922a80af0edc19b833d062a014487f818d059600dc0a18087230e13549b7949b03f2015c7fb8dbb0512194a02bc90500c20d2431e80571b6a3fbc1448a610be6532a02bd1710e0a36e4144893d00ae430c7ea43499eba1c147ac4061a2e204642809413069231cc7a980611ead0d268b88905261a0dcc49e8a6114ae1d442a6860f018a290c52589e707ba0d241a586df222e0e943d4437385120dcc20b41f99e963c7c3728f950bae09046d08f8b1996504c7c4932f1f1a3e3ca9a802f00ee07e20a1c3b700a206349d08142876f014487f818d076e17ec0f5871f07260db4372949a8bf7014494e43b780a243fc16585fb10ea163c4618827006e1cfc010835f076e4a740f581df03ca02b4372928115224b54a57897d0f4e4dd4576424d805e0932461c0510bf60b2c5db93bb290921d62fd80510d52209e01b93db298246622fdc05107361aa4a1385830b0243fc165803727b6052c94d92d5298252040f581df03ca0f9c109871f230e0b5454386f704b901460cb8051066e00dc08482cb2022509c2c1830f029e00dc05692911c624f32028c4cf00a1064e18b832507dd01460c781950bf643fc0c682cb006e537426a81930796209c10982d705b600a4138871300a244c2413d0ff180e53b4483866b1fee194e9808ff489ab306c06a8080832743fc165803703260b5ca7e82d9180e04e438980d6832700dc26a418d8326063401b828309ab38c4424418d8ca602b40f281df0326063401b92c32332135441393a10505209ea1382830afe546a26ac18d006e064c32980ad258646645499207004a07940ef81eb0596090c89190c70442042c109868f13b61e9c37294ad16de2df47db8fc309aa3ef2329c2cb284a47620c9c197258600dc903833d072e0e6c1489480831b0b2c01b8109104e2a4c43a818d0326194c2fd901100524a448d64875866e5242413c109006e21d4413884890eb042419b8b85104f08841414653806e06340c9833705960e1c32993b88fff090c94e47a798de115c4a241f78e721cfc3a281f68f0f330c8cc471b9f123d4c18d8fd68dcb4a847cb8f910e0a3e52334c1a524b9199e15082d10e8a09148e64369a8ae0da40588a6688e712841e3c03508e50efe1df8ae50df232841e38ad28cbb06b432983b48c1b403c80e849d1d71182e065812f073515962d086788a6301b401880f7039611ec3c344a987ba2a121b3c52326650b4e1ed860a850b4dc4160423b8e0e10aa0a1c23b02860d6412890ff00764fd414f82a121d2021c19e833724160d8c4828119050a04f48e880291ae6297ca1f92bd19ae2912142d36f1b4250e4776827f127908ee0a1835904a243fc01d93f5053e021c14a833d066e482c1b18119115a08ec87f803b067a04f46239228847738bc482930d26de0a144c489e70f52292a0a1c35904a20cf419b920b06c6050c26588ac82870d6412890ff00764fd414f82a121d2021c19b833d120e050c914813d02164dbca9a41438e8a1d0489682d30cae042c8288029175a335c9db408786b20cf401283670546094487f803b066e021c82881430b2600842dc836700760cf487f86d9288a414401090f50e3e05240838105059e12f4109856504750d9e01d83590db21ffa0a1c6e515521c6a043d12d20a22362040d23d229501461ac8195031e032c0a1814121fe0cf419b84cd099e0d9c603817b033a020409d890729ba131c08c805104e2021c39c873f0e8a00848a58a7d26de31dca9a40878196050c0a090ff067a0cdc266818f032a133c1b38c07010e05ea1e5c4b105160a246db4087819611ac9dc947f2a06189415194a9119a021a1b3ca932586)) (q (ReplayFast.packedGroup 6 0x2804a498b1c86fb127c739839f152a090c52983579daa0a346b440fb8e0e31f45b88e73087239aa071c33f067a135406e8707066239fc07180fb0e3e3a1419ac43916e103ee19e833f066239fc07180ff1cce175c07d865d1d0503ee198833d067e135406e870700aa0c5431d81010c5e3a1a071c4d51e12127c32e8e8481bb0cfc19e84d5066203740718ea31d5203ec74f41018b3a465c33c40ff859617a497987a081f7358473e863d048203ec2e885d721a639a4a4582cb0f4103ee1ef859d051a18bc75085ab24b62882071c33d1ac23aa42fd8e9e81bb0cf474f833d1bce0374734806d1ac20cfc26a80550b3a10f407291fe81bb0cf46f38d611d3e037421e833f067a13541988e7d00aa167418a80e501c6243c75140e381ca18f401588a71d4e10f414a859d080617a4044866917163a944f491fe81bb0cf46f38d6100560cfc26a83311cfa18f461b8c3900aa167418a843d114e0df440388110faa1e3417a800d01f6040407f921301ba038c3d742e38cf2467445d42619b5e0af46c4423f9ada36746ef88051b890636128951e8183030438e414981ae090ca20411f920e373ca4d40838106034c213405b821203f40a68b611fa2034c4a34001800210bc219805b202503ce07b863d27b1016e0008437085e390401c804b02923ada025c001085e10dc7208fd302320b8c3798f39057a012c7d0832300b6168c07986f90be604347b483f9073e403432486930ca24be430b8b12821b168c19c93d081e71bcc79c80f301ea0e741cf8f6906724fac08693492292009457240f5a2323f841ea40f38de63ce401c80bd226606f47b4839f07fe446202dc001085e10dc7208fd320361c1c171804b1f420c8c3798f39057a04646e1817f0512158c46c8c0b00b61c4c38c845880b72b945328243154d012e6e1836b0de63ce403b823f1fa600e46738ce507c600b4025811f09be173c780827b008627843e487c30f061dd4412805b01e603d407b826304c20384073820b0b621e8a08fc04b005a3f4c3798f39057a406c671870702363da41988fd320360ca43798039023e06640c893b9037a310ca19900c823f158c4db871924ed046e19480f707d1012e7e9804b06520c7480d83351ed1012e01686f30072046c025827b04fe173c780811f009a06f4091934921260cc49bf411b82ee00b437980bd037a046c08f404b8ac605dc7e986f31e720af403b81190072175402581bd03d2459c08f85a3067e1b4c1ca924709a219240c6411f9fa63ce415e901b19c61c1c621900d0ca20d5c8498f69023e0fa631e83e886af0cc485b404b8de63ce47e98039017246b403c8ffd00963c0414884df0b6a0d5c8498f69054a048c1cf89e485c710bc21b8e4100720f8c0758dc30ab60b2c05580b31e7201dc17185af09be0b5a2d7c05501963f4c7d0817f05120c8c46c42e380aa370c01680eb01da032c7e9803920360ca431585af05c63e822d7c0390b5d18ae80d8f39047e04647e986d1201a424c07c8c150222228c9f480288b5f158c41f853d0daa13ac625455b9b8600b407580ed01963f4c01c86c703f6329408a81bd0152046c80d8ce30e0e0ca4621900d021e26ec014411b80aa4e749f1827b062a0cfc7d0817f11b104560fd876a800300044e58e4c80bb159c38b8542800300048028439206601740de8177200a2124763859f022a40e42d184c7099e246c818944727324be208acfdf037a2124763859f094a0ca4098405da00a10e481985630002032c05e9349235a00e426385430a7a1ba499c93370e261a52000d005087240cc000805d0ac61b0c2a1405da00a10e4819800110923b1c2cf805d2072372408a849b20623f7c324811b03d200e41ca8a7d1f660acc171c17f0512236208dc323072a3eca08ad0331b92158c7ef81bd0236045466282ed097240c407c91a9062a4f8a08dc4d10da63ecc191817f0261045601a84ab018640cc2b1901f008a0fcc403876908020ff42d78451105a218c46994d680bb401421c90330ac63f7c0de800110923b1c01a859f0116343c68884a506521c1c621904320623dc408a8655091e18c49cc80c312f2277c5d282290ab60b8c4318179235203d43bc4001a00a10e481988491d8e00d42cf80ed01d6372402a805d000206f405980a9015e33142b18fdf20fa046c81c83290e0e310c82190311ee21954318411b934e13440bf86d31f650176252849b207240c43248361255d000680284392066212476380db1b92167c01a83f310221e140008fb3101a225408d805c800305fc000411b862a0cfc24290391fbe1ad4383867480bb167c01a83f3100e40cc6e4856307be01740be817f1f662a1c2338af115e627e447d845f0ab618ac08d8aef10c6031c90e4a879fbe0ca418e90391ee20cd62d1833480bb372406d805d008a407a424c037029307ac4248149020e36cc9a4484983d600dc424463183d218c46624a7d8176320c03c8630948b007466b46698dc619a24f4c5a113d1026e2cf809a9443166c99d49478282549a413c519104d0bf60d882fc91a7234c4a34a1d87c62e421a9c55711c6032c1a949db8282391a4cdc5971335270e1188cd092ef0de472c494586ee3432475d09921d923664d689a30486265a466d37515a9230e1c6825690eb14d4938482784564812066c17101991ffe1118225125d) (q (ReplayFast.packedGroup 6 0x1046198833f07de1c7c00184a30e122dc20c4cf7d1f0616747b484390311096601c90e500fe118405c4189894a531c40688951016223402a83e8818f129431e85650df64b4c3a787d5179e1a7c2a98159100a088c511819f04b20f7c1ee8db7018e06241d7879909ba25021eec8050aa6088c3ea8a23033e2f3c31e80f7048200d41ef80c7075e175c3d9803f0822169c77a403f807e01c43b340c78d3e0f740ac80f7048200d41ef87f50fee1fcc458820b10f24afc06385a70c52174c30a432f833e1c44463832f118a11ec01f820a8b8b12ac96d8f6e8b674d5c51145b18faa288a2d7c2c70baa01bc87e88930b4915b614686fc8ab70af41cf8077053909662528258813f313c7e540138f2e1e34096801300a6027a26ec5a72595136616383e8891f410c0ae863d005a19e46e28dbd1b8622942ea888d229911d67f690490e0e411a20ccefb1fd502962cf80a48823490445b92be881b35241638d9c87f316742d08fd484773ffc798823b1c710fa6383859d20d10f660d484f3243641821bec3d90af631d215ac1cb006203dc31e839f21f604d212cc5a101ee18f49b541e18ee623fa071c0450be9000e19f833d09aa000c1988e890c7a038c1c68d6d1db63aac35a83151d720374a0d8ed709321b3436a8ed103c2096476485e52609096676d84d51d563a2431e80dd1dae01547558e890ac6096441f90e9059601f431f93e683c33b6c6b6828d00aa3ae46f980e50c7215b40bac4e70ff2078206ec59901b9038e071833d000635b476d8eab06623a2419f84d51d7205d41598243059639dc146839f04b23b244758a4d0932127c768865d1dad096673b839f09aa166431e87cb0b563afa0bac33d000635b475c802f067e1214071803909aa3b6c2cc907704b20e041c582911cca5384634849907e23b4415a84b902e90966071833f067a000c242803920ee35b476d82590afe01541468a3506fa39941ad82b514610df626a828d00aa3ae4017859929c231a424c866307e23b4451b82b5097214bca9e42b5990638aa071c33f067a13540018edb0b3235b46f9802b051a039424280e30ac63afc02287d125c21dec3138769263211aa071cdf31d56135476b871f03ea1c248d040dd8e12127c171400785960ad2001c33f067a13542ce805501ba1c1c1be8007087a00cc00193c10add000e1be833f067a135418a80dd0e0e038c00383d9093200cc21e8003080601542ce88d107e217442eb88071022203440487690f0a22543b6867307d239b473a8d5d0b861ff431c43e9867e0cf4044862f0da22e2c4df43d98b3a19e48ce88be800f0cf419880071bc60df4001833f09aa03743838055062a0fe46f085d707d231f41cf82f30872181c3fd8def07b20ffe2b184e708e90fe619e8331000e378c1be80e300060cfc26a80dd0e0e4e541fc8607093e139c6f743f989a613542ce83150cf2228c41b93651bda139c6f7871f08722cba1bec37d067a001c6f4437d867a3adc6b18c4f1d5d038e19f833d09aa0cc431e8e7f0af6015419f833d09aa167406e87070662001c31e8de32966038c3024003800e0cfc19e84d501ba1c1c02a859d06621044001857b0c7a18146f18e7f01c72244019931680070cf40038411067e135406e870700aa167418a80030cf222a4452880f111a18142ea8deb117e3ac2001c33d000e104419f84d501ba1c1c0018501093e07d438f933f1431000e19e80070822000c7588ec7049a3592001c33d000e104419f84d501ba1c1c02a859d0baa1814448878b000637a403780e31ac5000e19f833d09aa03743838007082201542ea800300662342001c315067e0cf426a859d01ba1c1c02a85d50c0a22244098413000e0cc46f180031be1038e01585c4800f038c01c833f067a135406e870700aa16741988315000e000470482410c7a0df4165807d0de6044c05f8467025e16040de87a1073a4a341ec8a3711e62b2c3fd85ed08190df631e87070b3a0c541be8eb11cd621fc1cf82f30f9622244518b0d28cd0df618a842f1cde175c179888901f718bca33400781f61404071833f067a135406e870700aa16741988315000e0df41fc84dd07d2222484888611d010fe66168e671cde000c735400780720cc419f82cb02261b1c559858122861e82001c3df0c7a0904383859d0baa2eec2fe90bb1112223c2d385a91026225433c867309321aec2df85bb1336000c0028007083253141ee83a31532138a1f4c7070b3a175c26e888905e742443ea82f286fb3a1c7638e75073e30aa179c63d26c103ee19f80e3067a03ec06e41138de604bc87440fb8e3e13543838e2b165d038e19f833d09aa038c31e8241066203fc20180dd0e0e01542ce831506d603ec280811318fa19e473588a307be1f5441b865d1ce21364179936525ae134c94790d310a617443f58e6d0f6616cc95b4113867a0cfc02a80dd066203fc07180fb09aa0df424c81130cba39c2089c33f067a13541be849907be01fc02a80dd066203fc07180fb0c7a090401c85d707d24c14273858d295a4c8c247907d1472044c0bd43e9867e0cf426a80dd0e0e01542ce8ebd0da216ac3178f0e86fb0cf419f805501ba0cc407f80e301f613542ce83151cd6175c1cf865d1d5e3acc3bb85ab0da103ee26a87070e3e03ec544865106fa3ad4735839f1632145c292850b163e) (ReplayFast.packedGroup 6 0x156a052c62f00620a3419f930701b61bcc01c803f000600b402580f7062a05f479e824d087210bc0528f431e824cec2b1807f20ee32bc44285d9017252c4121825d0f2a4b0c0de865d1a8604b40bb941482fb4c1c06d803901ee0c5404f80a5a002093421c842f2052408c03f80b9037a19748d4849b2049027e2eb839f0c5e0a3402a933b10fa424414c403f807e0cfc7fb8fd70b3e000c02580f7067a0c5404f843d087210bc71b8ff11fc600e403f8caf2962097424280b9037a19747f591a8813f00fc19f8ff51fae3fdc1268030807f0c54001804b006200fc1fc80a502fa3f4c18a8003009600c401f83f9014a05f404f41c5850e2f5a0bec0f7094a10f41e381bd03c1029601f80310096000c18a8fd5100a022c7ea886d07be333466783f90c7a03dc12081bd038a029404785dd02fa1be4130417d9fde00b40ee94cf0a823f6c7f484d3008a1dc489340a5894a0f7c31e802d01ee42b46768807101a05e43ea889514464b4c33c874f065d00fe0528e35199a333c025863d000600c401680f704820c547ea83f907be12947f982e3117620142a9940d0e9e201c0de817d02f21adc3ea81bf14464ea4796819f065e00fc29491170bb6169c32d40c7a30e4362052c59d009618f400180c7094a08fc05240c7818e06f42ce804b0c7a00c4001831503c208fc14d42f5851a29ca11fc5d7047d078631e802d114e078409986f925ca331a14dce29037e3c9a099c59d0c7a00b40f08823281a1bfc37d880707ba2022063c59d018e175c099804b0c7a08fe7e9803100960904146862f1e1a3f2a099c04b100a000a063c04b000620140018031005a012c07b8315014a04d43c887d514460e7471480071e4d0296001833f067a128c24e93131c523c9c7e781130de606fc2c18071819e18c2018c04b00060cfc0188ddf1b7201c46c6839f14461f7440788231b8901c60188db900060cc419f833d047e06f40e581bf1aad00c619f80311b7616740258bd500060c541b58daf1046201c408880d10121e5c44a80c68063012c0018315006201c431e859d0e0e09840528d4f03960b1c132842b094636246e087c71aa216bc6de40a5862a000c038804b0c7a1c1c1308031014a06f40e781331b81098601a84a503c104ce0df8d8904c2046c32e8dbc814b01c438380310096000c18a8805014a04cc6c4826104b30e7c2d9413380720cc416586f3000e06fc36383b903d2414c067874113210296383859d0096000c19883151b82128c63e8d8901fe3cfc24740718062000c02580f7067e0cf418a8071066a00e46e380350b3e02940de81cf1bb204cc0df8d8f0bae0a6ca6388d1100e202c37c9091111a4d146e684e704b2533a14dc42f1b9a01fc273842508be02e20dfc03905962dfa099c2b3057a02fc03e8d8e814b371c2cf80f7062a46a42508dd9026601540524133885e19746e640a5862a531c408880107a501c66ac81cb058e371c0528d8f0b3e10f42398a251bb201bc3e38dcc8063000c02580f706620cfc19e83151226359c14d8dd300e2356401881cb026a1e4c40688bf1b8d01c619f8bf517ee000c02580f706620c541b5833505ea1f7c408883d25ae01c46c780ff1b9a0fb46e3407181ee0bd43ec87c50fba1e5415e85d725ea0a740998135037e01c41119008866b012c19f839d073e001c6c7429b867a0cfc6b3804b00060c542ce870704ca1c1c2ce833f0662244c0258003062a31f433c88a311521f544078a2310460e746a78d89000f0cfc00342658062072c0ae4007800e044a0c4c43d09b1012e198833f00060c540c4804b1f0636747b583ef0b32129445d8807106e20443cb880d112a09947bc8769005a158c2e2829b01e2450431b940d03c21ad437c84d10a8605dc9c2429ba35245a40de81771e261b542684265805a03e47bd90ab2822134c0de86f90ac61502025c331067e0fbc13287070312000c19e83150536366c7b4802d094a0cd435a84850096384421e82c706f9012e7b483ef0e0e167401c86f31e320af4a9d804b00fe02e40de865d18863dda19ad19f1ed10a6e198833f07de0994383818900060cf418a829b1b260cd41a484850d6a467a1a4c0391b2600d41f787070b3a1bcc6c282bd2a7610bc6ca807f017206f432e8c431b2d0cd62528707081a3524320837c85370cc419f83ef04ca1c1c2ce818900060cf418a829b066a1ad424283490c5e10447b2842d1c1e4084072896f081225aa216c62f051a1bcc32e887f0bfe222c3b6933b1ec110461a48707093a18ec60181011c1e175c3798f1686930af41638f170de6383a19ac31506620cfc1f782650e0e167402a828d0c5e17344418881112a2234339857b28cd0a6e001802d06620cfc1f782650e0e167418a846084cb0cc419f83ef00063d6c6c882650b563d52132cf53094a00b47ae859d18a60fca0c4c331067e0fbc001871f03123d741a48f5909460cd47a9418986620cfc1f781890e121c1c7bf4189862a0cc4001833f07de0624208833d04ca36646c942658b3200b422682ab1efe3dac0e7843b085a03741f982651ee615ec8d4880701fe00348488f1b00aa0a6a226c47b094610cc21c90211ec603fc78b80550c5e175ca338101111615d4226447b9ece00b42cc8461894a0b8c1f9857518a5104619f871f06620fbc00184111efe1c1c5b884a51ecd)))) (q (q (ReplayFast.packedGroup 6 0x10c51187dd0fb6009c155860d00de01c403f8b8b1ffe17442d583e10af901c60018031005a012c07b8241200e0f8c3ba80451ffd01be19e833f0c1a004400182ab0096010c51187dd103600c40078fff0b564e0c57e85d1081e4c1480340278006004402580130086288c3ea88a30fba1e5419f9307007200fc018802d01ee0c54013813525a6019c0de86b5017e0d7405c4043807e012c1ce839f000e3cea013c63d005a03dc3c888a3026a135c33c81bd14460f440df87d91e761f1414b40138096004431e803f000600c401680f704820cfc18a93070026009c0e58043203201bc15a81351e761e443b48fff07c201142d59383151e1ecc224840f0c06401a037c013062a000c0258031007e004419f930700860cc419e8fff062a4c1c0138043055618340379019005a03dc12083e1074a12ac038406fa33601bc3e3900680e3183415585631ffe40640e5802d062a2e1c038848509a205dc9c6812d22ca1e442358769294901c680c8fff0b5601141f086b50daa1b3412e8175200e177c168806f1e061dd444281c48087009c0e580f7094a46a2013c63d005a03dc72d8e43094a03748d483f304c2071c4038703118e16c2009c03f00221c1c19f93070096000c19e83150026009c0e582c704ca10ac02190432312178479c87c72009009e383863d04c23902009c03f00221c1c19f9307009618f40188003067a0c54009802704c2381c69f807118fa0e7c71d84a30c0e16cc1ff8e3e80e3381c69f811a804f1c1c01680f703960b1c60182650856410c2518f351e6e009c7998043886e16ba013c63d0482139c11d80270956122c24480230b1a10a2013c5ab07c20e9496d80670fae1ed42144013807e004438380310096000c18a801303960b1c2d9839d004e44dc1218070804f004c01f80110e0e012c00181cb20860b1c0188043004e0a44038c62f01ca0a3456681dd13e244445194043867e4c1c01f80110e0e004c1638043039200c2021c3150006004401f804b039616cc1ce863d006200b407b833d0f7e1ef43ca878b112a1f6c0968673179e05dc35a83470732090c14889f5290647c403380e50139009e6fd85af1df9004e01f8011067e4c1c025863d000600c4120833d062a0dac00984a3094a181c71f87c71c760f8c2ea802710e2223402a80fa804f16ac71c40138e0e18f401680f704820574079867905c64cfc0bc88a3114a303c60687d5111a2f3c51183a3078a004c71e87c71c760f8c2ea94670f6618b458b85a90b5a4e1a009c8370c7a09041f28f7b25ae134c9ca8e3b0baa519c3d9862d162e16b481a4011807e000c018804b01ee090419f8315004e0044021904d1cbe072c80e9307002646a4693849b2096411427393110a79010e0218027067e004419e81f5203a000c01f8e5f039600c402580f704820cc418a904d260e46a424d904500e2004c3e383d91e920f9c5cb839f0576252a009d01d07be397c016903b11ba01bc0098811173901c619f8027006200440728e5e8087009c19f8011067a07d480e8003007e397c0e58031009603dc18a82b3260e46a424d904501ca40741ef8e5f00861f1c8168f49008a14c2021d01d1cbe40ec46e890e8023009c01f80310006012c07b824106620cfc18a836b013e03d403880a50de63d241f3839f0022090c80e83df005a4134983828d2352294449d849b0942039c8229311209640b432e8a4f207621ec03b83a480230cfc0138071014a1bcc7a480f5013e00e40018031005a012c07b831520ee02ec81d807901fe09ec1488f15209a010c00840ffa03a439c98385832352126c25090450c62412a038c0f5013e009c19f901d07be00e401f8003006200b402580f704820cc418a838d071e413498391a90936128482293112096197431f81e92076001c7a4839f01fe439c2c1807114f903fe03b82b3016644643e4828d0eea2654029893a81eb0cfc013803f00620cc40df80f501d64b8c82681a101020a340a440f5807e012c19f8027037e3d241cf809f007200c419880b9017a01ec03c82430e8e0a9449840a5867e0cf4242409f804e0cfc01c803f000606f40e793112096150c38994c3004e0cfc18a80030096407401f81cf2622412c0de81bf1e920e7c198809f0a862c3c24d90450cba40ec37c82b301e9027ea45917b0a81009e0528039013e000c018802d009603dc19f833d062a4c1c01380ff02fa0a3431788a1190e07741488f0483bb2b344a4417da036000421c807f209202e40de865d285a46a207fc33f0062029401380ff0006119c065812f25c602cc055817d2036000421c904929620d74657825c82fb0a3431789f1133e048c53940ff80620cc419f80ff0de60b2c000812f08ce15b2013c0a500aa009c1658a96804f027c01f803100960cc419f817d25c6029419f8331009600c401f809f02fa03ac2338243246a009c1468a68804f406c7a38027207223ac0c2417d80aa253c121893f051a406c7a3839f004e255c4759038814b027c01f803100060cfc9838055005a02940e5817d087a33f444f417da036313c80040a59cba2284724409f807e00c4025833f01ca0294722859f1cba18bc12688dd1c92027c20b94d11c15029606d86f3007200c401f8003009603dc19f833d062a4c1c052901b1e8e009c81c807f017206f48d485e10cba50b2013c0270f82) (ReplayFast.packedGroup 6 0x5741ab84af213648b20c4c0cb138105760918b22820301549ee8a968193481ca6540a38146487c0518b2d2996015454b920d0196033c91a8185297a471452a83cb01921a1433e868324960e4a064d20d019e48d40c283cb0e3e033c91a825d0ac61ba429e40a3965a188c30f8741145902860de80a113a626344d740a18242048c573406582960402028c23d052501263d6881b0801009e06b80e70799003e263848c801b08bc5f54007801a0a2c6b98281001e166c0248027000e00cc02a827b1556094c31788bf087a4d1c5fe8807101a202c9e1857b1af220dc44a888d1ae206c42b785850e1643fc2e78d7d1ab60064a518d7b294e11f2006c049004e001c0078d7f04fa35cc88f8aab1afe00cc045805504f622fc21e88071022421c3cb878d00a2161487f85cf1ad645b400c85a50146002400682e7026a4d1c18e85731b36099c1a3843480a322fc405888d101a2254408878d100e421c21e80030066015413d83e900a242e487e831f1ad60b9c2b98d9b21e602842c1800920de0d1c1334049804e003c00382891ae60a3413f80e50092398c02a8aab03963c4445f843d19f90146194843d0e0e0df2024c0030066015413d803b21fe43cc78885850b0222fc21e8811101a202c3c68895111a028c9c881bd1e0e2aac0c481d1063e35f477388350212020c10c4027801e09ec0138289051a09fc6b980030092398c01d90ff0b0a12640bc8f0a80930464252953902fa1612013c00f004e35fc13e8d73009235ac252849b0b0a05f46e84049800609ec01d90ff0b0a12640bc8dd0804f003c13d828b050235cc00180271ab600ec87f8585093205e46bd4027894a126c2c2817d1af5001e007827b000e0124028828b0502009c6b98d47094a00e42e7858480a30124007800704f635fc6aa827d007235cc00185cf0b0a05742528d6a8093003c003827b05124484146827f1ae600e400185cf0b0a05742528e62801f003c146827f1e01003e6e182811aed001e13d81c51556001c0138d7f1aaa35ac13e90ff1ae6094c2c2800318c2010400790b31b15009e555827b05160a046b98d471ab6000c03280510082094c23380cb016618bc0248bd2800f071402a827b000e009c6bf8d5504fa00e46b982530b9e000c2c280410e0e54ec6c54027838a015413d828b0b360a048178d731a8e202c001888d0082094c0648d70800f071402a827b000e0a2c1408d731a8e000c01c8041284e094c2e78d710b0218bc21784390b0a175ca338d791afa1c1c013807f171635ea003c1c51aaa094c0038000838b015413d828922420a3413f8d7300723be40018f1104b609542e780410b02160c2c28ee30e0e31f42eb8ee7001e398c63a8001087243648698d7d08ae4eb45578a39062106c638390fd0ade15ec2e1867082fb19241ca4179832e4b520bac00305222e0c12d415d806e018406580cf029a052c0f2821282273a7c0898d60825b337c43e811ba122421c42c41139d56167c0808ea90ca618bc1268de7085e1bcc7518113000617247308291018d044e7558ea90ca6379c126842f1d4601fca7381011d563aa43298de7049a10e4753842f1d4600e483b8caf02263a34379862f018e0b6c1348c0b0c325392063d4270b02031a089c03900fe02e40f186f30486539c0268029295e139c16d91870436109c08b858705f209e2080c0db1ac23a7c754802f1d56228475040ff819e0a7c16b9193016233d207dc29f05b61d0406e40f7853e475a07acb23168a17cc5a040f38a2613da073c29f076a085c04040dd853e2f8c1dd81b1048a00a405fc26b29f902ee00186e0814b000c1a2409f9686502c4e2409d9a6e0b448f840778c362a02038c6bd09a901b603683a480971ffc986898a80871a7c360403f87822552018d123019645aa013c88f112a22242cc863b0f6216fc33840138e2a1c5c11e4011a84e0b32007c3b7019602cc9e2400780fe539a001c04b002218f401f8003006200b418a8013004e1674383807100860984007800702ba19e40de88a3037e1f5441b8f3714460f1431781010ba221fc869807f1716134c8938f34801f1c1c2ce863d057a0e7c2eb8a2305e61f6444488a30f8a17fc339829d0b76003c57e4007800601dc09181bd0062004401f80270e0e010c0098039067e001c121862f051a027405c807b00f21d1c4cf87191341027623380cb133d001e00380030022127418a8031009618f401f80270e0e010c1308f350ca201dc09181bd00260cfc05e80cb025e0a344c24077800e000c00883150062012c31e803f004e1c1c130802d00e201bc79b80070006004424e83150062012c31e803f004e1c1c02182611e6a167400982410c5e0a3432e8f31143a21fc39b406f8e0e0af412c40078006004424e83150062012c31e803f004e1c1c021826100260cc419f833d037e1bcc00382cb0226119c0978231251a1b6c2bf87e524d6033c1438cc50c620d6c77f404380de010a038c7070b3a128c0e7815c80df00fc00880270e0e012c31e8003062a0982021c03f0022009c009804b00060c540218a230fb21f1438380550b6606f40df8f390bae0a62021c013007e012c1ce839f000e3ce2013c0110096000c013804314461f7440788228087012c008863d007e000c18a826107922012013c33f260e004c02580110c7a0904001833d2032)) (q (ReplayFast.packedGroup 6 0x482a03ac127165e015c040815316564f744ac807515f203dc0af8b0a80eb1ad40808127165e240c4808081158e09a40e482e916420b644e08ad50c1e0a7c58583db00ea2c949c9949482a702040808173024e2cbc02b846325862a4c59493cb1616057c57c8ac704d207241748d05084e270456a88cd216e076c9c48504820304040a98b2c8203049c59780570e824f2c58586df0c3604041b587870c1202040e88065071a2be44e08ad502b249d45928b2325d606220a9c08100ae049c597874127962c2c0a98af902bf1f9c0d84153824e054c594808100ae4f744ac874127962c2c1ed86251642182459789031202072417489c115aa01d4801415380ae4f742ab8076824f015c0f7928b16522c2c2a383db24120404595836b27ba256411681270e8a1cec3a086230c4a187c389923b21ae28b459086590a022c9c59680c510f646cc0d28b2510c621bc3d2884f02a64df427141278102482402b81ef165204041b58b2b024e2be40b9815f165a01943ad88c31382435c56a8b230a064ec20b9c017004603220afc05703de2ca404093dd12b208b4148869f00ae07bc594875925162c2c1ed854724da539c16e8b212732030c06a860f164e069437188731dea218c4e091b52372140448a41278102482402b81ef16524f744ac8b2b0eb24a2c58583db158e09a40e481d105d22c8405094e705b2270459680c527320a547798b2710c6069437187f103020ec459282ef2929028e0f7846a8143005c0b940878202015a032c0810722021a02bc1dd0146015c50180cb01420192051c057010203ec0c2405780ae280c37c80a303ba2b5202bc05701022cbc0af81dd15aa2be40938391165a1f9c07b8b0a824f077456a812714050776121808082bf280c02b808103920e044e08ad526860484134920b0702091c16094850225049e05183cf062a2704090812681ef0a44123824501ed028e0408b2f01ba028c58540df8d0619f43d440a3965e028c06f81d115f1037e0f08af9010209a4090831502be037c4ac8c81297a0a54150874503ba0f040cf83a90fea1f8c19540df81022b1c590854d04d204841e0839d062a037c0a9815b164a1acc9b190b7097907864e081c915f10776177836882bf0dac0438c7a81470c541a381dd142e078405189c101962562051c2f1033e0f040f0821924d207a4104815f04461fdc419823d010209ec4e08b2d164a4b1c12f926d164208fc3f78757014508fe307861305d61f4c131423d85e249a4394834f2412097c9368b21010209ec595823b9a722132111c2f10782067c1d490cd075a0a54394834f165a2c9c12f82d905ae1e0410b92fb16464634594421985e201543f687e910661fcc1d490cd075a0a54847872b230e270459080cb238225620f0c2f1062a04840ac88b303c207a65bb8b2c83bb0bc41e0819f03ba021c4e08223024205641b781e106a21ca43cd41e185e20f043f487e1065507760ee8081072227020eec3c1062a04840408391024d07460408389038a015a0e4c081070e021a0e3c6810d12164a07dc0cf01f5071692b82690cce52f2080c10100af47ac04080570363090c56a418989822ca20a1c295211e461c8ed8b20824f052c0894057a3d6015c4ac406984d20a4a02bc31500ae021c093929d010e270402b8081059a0a7c034943918f6347c354866724b1049e04389c100ae280c0908081024e044c0c280dd8dd60372093c0871382015c5018121062a4d0c0894057810e020402b812704d2090c56a8d1f0286021c4e081291645050e6af8e9b1d32093474741278526020202bc0810526020404393dd024e09a413580250486091c12280571712032463c92d5020a039c46682cd059e30fca3286ed295e347c4be4127a7ba0b4412181430599021e02a8a970102049c267845d08c60a4c135861b0196487c121824501922a4c0118163221602e43478b6f25de53349e4806b202e021c82541278196049c92441738046432a093c17323d6461c150808124da09ac8dc812701b20654a8b4173899a05cc597812723d6460c2678c0b16de135456a8b23165204ac8f68a0324022c2a0b9c0cb23d6457c89d8c0b024e02041238c3f02e61954325864f0d56494c185822f26922c8ca74895882e747ac6058081048e30fc122915f2276049c56a8173230e189415082cb019241e40b09083030a23ba0b9c0cb2491049e040824323d50326a8792288147130c5944081819223e4040817307962952040d1eb010203240d882cc8103049c06480a3038a461c2358b290072033c05581891902020412f919315f24c7c4e041c5819206c614f94cb0313033c91a818482e7028c35a80c92996032c0aec0030735049e94b80c9a34a295439c815d23d6118c0518127019105768f580a30d6a0dac84b943b287a463c17c824f2749049e09392031615049e3ae8b2f0dbe119c5948959045a1d7459787390e9a189c35a80551646443c55e8a7b0aba4d04299828d0e5e1a744338863164a21044168173098e1174a0a89c1108a308c590846d040e049c22884a70baa1802064c46301461ad4a1e875d08ce2ca44ac8b2f15f208b43b78b2281472cb405180c90196033c52a8007020247ac265818902ba04640a5944516521d2484d8a0316462cbc413886521b6157c58591d5053e1cec311861f193616d20aeca030a86) (q (ReplayFast.packedGroup 6 0xaac692905103be48d47008ab709022ad2155d47900550a76033802b02320a1c016829d04ba0a6e1558d0305760a6a14ec287053a05fc01583270196119c0338ceb19c2128c02a8ce70c5e0af44da824313510a76143846700ce00ac14e8ceb19c2327c251812f19ce0af631782f4853b00ac14e82ab1a060aee21c8cfa8557099485f8822853b00b4015811904ba16841fa88070ed20994681829b805616841fa880d10be14ac67d428780ce01e65ec807900ad09fe01585a1052e309460e80bd88722174295407997d210e45f84067805609fc675829b00ce32ec3838849187a158c2a685490a96151c02a8079015a02d405e8b95175e2eac83e8ba5198a1274069848319b902f62a485470a6e2d3203cc5490a8e2b0c29b8ac880cf0a6c01c85630a7a150c37486f904fe0a6c0158ceb0b3a15342a4828719b2175414e8067003a01e420d93391026222415580bd056617fc313871308b10aae2a5854701da232c05584b900aa2afa14ec5630a7a09fc14d8849187a00ac05c80ed01d601a424e8cdd09d63804240845f12e50a1e13f829b109230f42b1802b0a9a151c03f865d0172337422f849d171909fe14d8849053600ac15a9475053a00ac15a94750ac609fc143865d18910a1e252882305560a1c403427f80560ad42b185a10576129413f42878ed20a1a15dcbc918aa3114132842f082909fe015854704fe2db40008d3a853b158c0158c4119ee340c25282ab053a33ca15ac02f006a2f2214dc297181e0a6c5fd8297006a00ac2528c1304fe3082155c5490a8e139c5cf429d84c6207c93d429b852e0a6c60c802b093251dc41d880d052e308445d8bc485370a5c14e829b182d0a7614b8c090a92151c27387c7297245543fc8bff0ca23004390839f0ace2c6a14dc297184a175421782631026222414b8c250056302402a90fc8533152c2a38b74852f0a5c6758cd519ce313c5ec429785320a5c01585a116ca00cc14d8d151a0609fc252849f18aa34c408584e70ac6122ca56853b0a7a12e46ee429b8b422d94019843d04ce201c406876910be0fec679829b28f633ea14dc5490a8e139c2b18b78853300cc67f8d3b17da099c85f8264852f00ac01994751a4a099c403876919ee0a1e1fd8d2084ff23fc13ed0bf07f5098672b912284bb127c2528c4c805700ac6a0409b885e104c846809a8057341c5fb854d0a9601141fe88170ed22084403802b185200e4677859f005e098c1f88d190872098469a825d237d00ae2a6854b008a0ff43b48807005633bc133c59f26e509962a6854b28d5098e217841284c30b2c5fb8057087234d401c859f00fe32bc12e91c50171097601781eb09aa1974694849b28de20ec9a842599aa20a3c60842558196119ca1742538a2e142c5614241a0c2024a11fd44d15b108f63a08caf239508ee0f7868e807f24cc01f8950844f01a4483416d82da4642111c9c318b908665088dd683d308c4795923925fa02920f0c8c100ad07767ca8f891c2e068621e8056833b1d4495840f581962a4401b80ee813f4364715406980d2032c04f80f5140e052c4918b2300aa2a6c06582df08ce2d0456c89c5033a03ec2328b0f167e0f04580419d9686032c16f8467168229641cd85c31d3103d602a93dd1535027e3d384cb08ce2d0459f8759019627141158ad927ba2c8c503814b1246147c880886521b6027c0458cf5033a2c3c89d80f50a863b5a0cec3c1235d027e84281d7168a06740cf913b161d01a60348b43099601540348b43167e033c54d9235140e027c312918723aa0a54587850f21aa2d1204fc0691686033c54d92350a1e2cc42338b410196271459f822b0a0e03d423f80551536090c9ee8a590a860a3414580031b5101a635a80cb03422cec03493b314b2027c2328b3e813f032c4e284671682170c1158b7280d3119c5a0890b12121ad406589c501b609ec2328b3f00d208ac0ad869d0eaa4c5425a91f310ce218c02288b1105a0772034c36b00d2027a0eec15b0d3a08ac25a85450eaa4a7c5b98a1323e618ec2e0802d08163ca20d0c00301961ad40ee84671682117c598860f0eaa27140f08a590b86119459f81e904564ae498a8afb10ce218c02a9369216222c43f88a9b161e0bbc36293dd0e5203d450390c1052a06820f4cee9167d078606589c508ca548c59f924d15f507761b593b32a46027a0edd383008a26020ecc35322ed07464fa8225129907260d6948e83630cec07e41a585de062632c811901490616290822721d643740ec415f802e1842080c9ff0201049e9d68fe5175a04064d289f4810f02cc0808087024e050a043c101048602cc05582cb049e09440af81850dde021a0c2c0cb030a033c64094450b6906160658185014a19fc043418586724bdc8fa415f80061aa4702815384e247320a1c4cb0a85049e080800304ad040612882cb0006093c0558243019622b483d93e1010f44b48e24081a0be015a03ac31d063e1352032c315072d015e02a8a9700ae01949ee895880cb020403a8b2d010e0e3456a81d115f203dc58582f1024e23349038b2b00ca27041b58101165e09ec0a18595069a097c93682d916420a549d587f7106608ea0a1c08100ea2cb4043838d15aa074457c80f716160bc40938b2f0dbe23349038b2b00aa1fb43f488330fe6462c0a183aa80eb021c04080750522) (ReplayFast.packedGroup 6 0x114033405f80b600ac02f806782fa32c202fc28917d90116022802f0012017c08e80db0425016e02d802b0c92166c2d583fb0ed221f4033831507f61da443e8807103a20043c2859b00b600ac004854b02fa0d0c19c82b500da0fcc02280791866044c61786b9051e1ad402f8a2125f2036c17286f90de60f541cf8c2c80f30fec40b8821103a1e140048bdb094232b432e8ca704c632d2036c3fb102e20840048bc900f212845f4865d17c2098c5f84067801200ac34894270d6a09ec2e5405b8b4600aa002c00500ce016c61e406780da51bc41c87d7000a019a036c0050056151c02d8c3d092e33842b18cbb05be3224325806d01a62f641ca8339193e05fc4d940d3800a016c61e802b092e338465d82df1912192c03685630056192c2a585470b460ce434884c915e901b60158323072a327a02dc00508da0024424805b04fa20e43eb806784ca2f6202dc119005615242a585471912419c08481c12546016c95d84cd1751016e004802b187a00dc0a6833b191100160028493093611b416f805b00ce01b413287690b5621f45f78c5480db0024015854d0a92152c01b88491922419c08481c103624a8c95d80d3171d019e0048c51109234b202dc009179221245f44005800a201c3b480bc800b15242a582c708f211dc002857107e500260048563057900262a485470012016c514854d1726019c22f829d16f1016e036800900561cc42a681ff04121c9c2a5854702d2016c5ba8b67039619242748b690a86017426384c5096e27545c081a307ee18840c58aea8397151c2a58b75098e27549518b050056196439384c516da4f3c5c0405b80ce05a413f843d00b631540e58cce82d3019c13f85470012285421e806d00b605a42738c551a06521c03c8d3a80db07340048547055601b450a41cd80ce068413f406d80b6019c62a81cd1a61002602d81f500da016c13f8067005615242a5854700122ea45bc843d02d2315422a853b0e2a1c5c5cf81a3096e521a004c00902d2015a004c53700da117428081bd00b6019c13f80330a9a152c2a384e7052e167c21e8267158a201c1598769144a00241fe8c4128e633da14bc05b04fe00ac32c87330e5a1c9c2a38c551a06521c03c8ba3174a18cc881870c80db016c13f80670a9a15242a38b9300da2d9c21e829709ce2e34a438c54852f15342a382ab16cd01b62a3854d04fe019c0368b6680b709fc033805b00da0a5c2a6854716ce016ca81429780b615342a5845b02d212fc5b1416984fe019c036c431087a345202dc05b08b601b2081d355084d01b6015834300b601b4155854d0a96040c0a584c316c5040e015805b03de1334a4e893880b701b4155854d0a8e2d9c03682ab0532016c01585490a8e115422b810302d24b449518b0882d30a6408c802b0cb21cc40ff82090e4e151c58292a3216213c4279800b01260dac5c0932513a9040e22b845500da0aac015810325a213c42798119005619640ff87270a8e002c0498b8116922752081c06d05560a6408c802b0cb207fc3938547020612f43538b811692131c4ea410380da0aac2a38119053200ac32c81ff0e4e05a44ea8b49098a2e02036c563295201b422b8455052e04640498103005619642a481ff0e4e151c5bc89d5160a13b45a4800b1701040e01593f700b609fc171806680db00ac9fb805b00ce09fc01983df0a9a152c2a386030ac6249c5b3843d1a06349464b8c7f1a762fc4081806c852f00ac9fb82f32546019c2a685490a962e3c4b98535052d0bce01593f72546016c13f80670a96151c22d8b7505c710f46818d25192e0b7e13e82c790721f5c05e405b80ce00ac2a4854b0a8e419c325833b03820af49fb805b002e52c4163845508b6117c9518b75175225ec04a8a270a6e002c34742c789de109c3019210857b015c155c27f00ce10f421d8d3083633b140d8429d812a25fa14dd4b100150a5e2a6854b08ca116c50d8b63012a25d2143c45b0a6a109213fccd504bb339c1fd876910fa16ac5ec8bef19d502f61fd826517d9019e607806717f600ac6098bc5005e099440e8785017a05dc990827b21fd02f6610802b00ae309421c8c1d18262f1413288191076158c2cf806717f602f460c825d09a24a8c8338c0104fb190c08183d684bb00ac2a586b50da61ae460240679842019c60e8c13181e128403c4067981e019c24d8c19184202f62b1802b0c92304c1fd8817104230941318c172946139c99180230a7612dc38b82b880cf019c5e2407984fa2ef2033cc13181e09943b48807177a3082015c2970056019c03c80bd04ba303c67084a300c230f212ec0bd00f2019c14b802b093e09740308c1c817b0a1c03c8067053a00bc13f806100ce0a74143802f00560a6c0158c4d017a315214ec07900ce0a5c01585490a8e303c6758ce10e0a0a7466c807f0556216c29681bd057700e405c42ab8ed20a1c1328cd4853b10cca36421380c2314203cc06700f2019c14e82ab052e303c02a8c3d01d603b41098ceb0056338438280cb0a96113c0ef9235209e1c7c2bb8a4515810aae06582970056152c15582bb093e126412e8c1d1a3a00dc07680eb20a2043c0ef9235209e1c7c02a8cc70aee29143838ac0857700bc01580bd19f6099485f88fe817b168405e42ab98aa0a5c6128055005634c424f803701d603b406585490a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c18c8e5285eb0c7419187231e9d0bce0818113062e1c8c74342eb85f60292171c14b1246040a16fc5f318ce1af487b427184e20c1a16ac32506461352158c217223a420c15842c7a76a439463742c3a2460e5c08142bf8002411a15ed4f514f2148c53840a39096028a15acbf9073505ae0b5896285630c04052417d833e05f43fb83ae855f26d42f989b6855726844cc899e83b3313c7e441039d1e3a6c9c78d5f1d32040c404876d176a3a420e9c3b30561069e02a828d0c71048605094e68207167c1f883f302421354747843d085e10e46f28e931d2e01fca588caf0016158c7488d5f1d3218bc2ec8417243e112408141218cb23a3c51f82c3087a10bc6f2865d1d25027633784d480db067c0d38056808b01540ec84671546011402a806d09962a82036c055055e076498e92e3059e07ec1158759262a219c3f5809d00da2a140e9827300d204840458a6f18c600244fa406d80aa01140ec931d04be4adc036412180aa076498e92e3059e31744fa8a67008a0abc14a82ab2a4a0484509806c8557015461d916104fe4354546409d80aa28bc02281d90196027414582892526376c61d827f040f17cc02b404583b2015446d8055145e01540fd81d9055e0aac0e9931d25c60b3c0658ee1040e017c14e822b0b862dcc54e822313ea036c15a8045024642c49e28e98856b01a40ec42af80ce0762155c1d9040e017c98e825f00aa28ac14ec05515490a6603480098246146c0044297808a01a2103c46503b30764297921706b107660ec83590ec2485a0ecc35900aa4ca402a820713462a943d38aa70cc62534517822d0a320a5c4fa89e3151a0a6414e8ee5051638b434b81d8853b1dbc2ae8a850d2e38b214cc05514fe0274636429780aa2a9455387a7129a08b410389a30cc60a5c04e887b27fd0a5e02a8aa5052e2f9c772429780aa2534116876f17ce2a12103c055154a1e9c55386630e9e2534517835904520dfc02c90a5052e2a745508ee9252a14646119225150a081c08c812913ea41fc53f808b2a1207d402b92a31aa21f1c8db429788c60d62140cb7305024ada13fc055154d09f6151951e836b04041e681b51136164c1579210827b0dac09e92c323ee04f413e92070486448a13ed2072a5e09f4174813c84fb481ca9541e98ac64e2a09ed20706d60a0c04d88ad0b1e478c1388251049e4e948f3816b027a0be40f44277a862297a137c15b1929099e38a87170345099632382be84c700ec1a194d50136053a12ec4fb02a23a548fc40f58196052c11880f482db299c0b8816c84a710bc7f1421385fe0292105c2711c0908264558056840b482c92241ffa17a1b120f4c5090149078e49a893712da260a0e7c53b09064e2a0e6cc6f00ad072e14f9524839328ec4f383c11495070654e8aa110f62a92099c35f0b6e09e400f8312800b001409941b1800a08120c5c005259505f6002820a8183001439a40a3800a21da04dc17d243e026c0c580c101464f8c838409b818206c40f7809b250d06c605186eb039106a69da8056831714dca6d809b02fa07bc90f846a82fb07ec060c0c102d30094051816921fe4b3a0b4c0c1004a091404d8169259e04e403094f9059905a614980c181460e5406080a30e2e026c0f780770b21030605180030182168c148930b284e07d203cd05b00f22452060d23b243e0302098cc79233104768c3918081471c64051871f0a6e536a051c09b0145034e0fd94c88183026c0f79500817b00eca4040a991ce015a04ec9b9099e37da04dc0bd01360274054939f035e317c11894ff209e02cc06581ef00aa015c06082530e3e1a14a7189211dc2503c137833905a90306233931d04d6089a05ec003013902a662f809d0462026ca7f904f0166077c2bb931c813b026c38f809b019608c489c8c5f01d602a4057809d20f605ec0d491e72476488c9f59457233209dc2f189c8813b317c05780b30136032c118913901d602a405e875b0d06034c8f3922301821c7404e910481a7317c0758231013603d40f840bd8196491c1cb912300ae4b9c637409b83de317c05780a901d6331483e907b0166026c9f180cb0f6e008461884d08137317c05480af01d633140f7809b20fa032c9ea409b98be07ac05480af01d6331483d907d03c6032c0f781e9014a007c8ca8c3509a101e6067806080b7527c756404580aa253402281fb0b16000c02d817706d601541cd805f060a056c036c4c51539017e02a8aa0808b015402f804480cf015406589a280bf01541b58aa100aa4a94182405b80aa011601580cb129900ae02a89a280131d6499e8304800b001466a805f00ce011401580050012310403c8cf70cba33cc02d8d028057001467d805f00ce166c0158005008a310465f8ca302fe0c8c25081cf0261019e0028cfe80bf00145ee405b80aa18bc04d402b8056002401c85cf04f6017c5f6805b17e21f3c31782ea80bf019c02f8009005600e426f817d00da31c403c8c6a80db00140368cfe80f3126ca3888ba80db166ca7085c90c5e521a033c009005600e426f8ce700ce33ac31793ec80cf0014632405f800a0114620405b801200ac01c800309be221c5e58bcd02362fc2022c009006e00ac03093d30686032c07680eb01662382002c005008a34945f282650ed221f45da8d20808b097402d802b00be02f45f6881d0f0a) (ReplayFast.packedGroup 6 0x429a04cc4650286150c09f408f8286032c23288e300ce005c02b909b0be6117c633847f0e5618248ad91d51409002600b8467287e09ec033814301961ad42e18009011e0dfc4c590eb10d22274a1d85f310ae18cc4de860923a9023e00b85c3031a00262e18067002e0acc0a1831508ca032ca7d89d1123a247c5078ef30a7247ec43388630b3a1e7445887f103fe1ca434c869b165e17b43d987fb114619e41648009024a0f5404c808f0386235419e418d8602015a00bc465071e0e1403380cb07020dac13b86a9002a05ac9f0836505f20e5400b82a103190e06232838514be0e341c0846516690e3e1c08143070a0e3c3a8806708ca297c5048b570b86117c5998b290c1e080c2f98529169a546444c88972a222b44588438f88ca2d621c2c24300cd0e06232846716a90df633191748287444403340e3871e119423380672222090c262854329b2038c1c2814314c2015c27a8381010e0df4533916128810df6043905682870e141219111227e021c53391610f12123419c901122ba2a249ac40e3871e1194033911129b2150c22f82430d6a032c00180e3028644fc862837d1c5d038e23294d90a86032c471846701b6298402b8a5f043213d41c0802f1c5e295c93c85f308fe0fac0719026872b093c702438d80060e321c7c09b08ca143a0a1c465028653647e09047051e375a1c6cc591f890e067df862f1f810c1e1838aa486fb17cc12a4369a49652f2096c62f0b2e04b21b1c03b18f10d86134940e86bf476c93e91b286bb14643379381104d0d6e7908e03087a3c9204ec12901390d6614f89fa86af544c03a83ef065239fa157c2af00ad087e33e912d043d0d4e9ad8aa486a300ec470434f8e2e1a3a1a4c0cb28750d1e00f90a927f10d1651f82268683020c8a4433f9a4644b2006c08300190cf687783b08677058c08b43358cde1b7c1e18bbe863f0a7c8ab431d8f4e37f4121940682a71a8c32b4015802a00740a943138c1e1d6493f42ed806e476215ec62f00aa2a8a102d25705420812120c0cb014e4b62112c0cb08ce263a0bac00302ea0054a8641e5863e23ba0cec225012a06720efc05703be026c0f241eb810608bc0f841e583ca0af40f5852308c6526a0f5c2bd08c6089a0f2c1df27ba01120efc1df13e627ac2948a7683bf077c2928a5883bf27ac28589ed088e3f944f741ab86d604f40bdc083259d05060419250827f29d409f407d95c64cac5af403780fa018401b808302171194268407d8da60184059812f008900de0f581df03ca00dc1898bf2806f00dca5b810b03be079404184bf098a05048e8817b20fa01f494291b708d50506a4a8396821707940ef82ed02f6020c262810b21161acc8e88396821707940ef82ed02f600dc085911c827f354c9f88dd6827304e47ad832907dd04e618e9454810704e409f93a300ae06ac09f814104b616040658061027223040418240846b1a3c17f82351fe10cc69d785190aba1ca4299432f845a259a0d5c18f1a0206aa195d3af0e490c9643e85c681a7119c01c80d2834f03940d341338e7204ca190c0152a3902fe00a80be863f0b544e34313841e0c4a18cc27b00890c5e8e29514836314340d84271800609c2189c21b1a790ab610d8360852f0a5c76a8eb709263b3a14bd4490942541211cc7cd28561ac43569236830b147467c4137826e06120cec5f3033908c611489cc84472bfc570837116b508362bf858704e60d8a0f4c60303c1074e5238a4921aa29020e0c76125d906fe26384c50735068e88d829f0cf502f67a68fa4800b0c8400240af80aa2a9400180551542015405788b510d63bcc4d140af80aa068c05e80af13e902f653f8b51134502be0fd8045072e09a416c80af06d6019c07791250422085c05e86f303d902f6022826900aa0bfc3608697017903be033804501de45441c8802b071254b40ac838d2a4a017c1b580af04fe4bac8ac40ef8006549407781a3815e09fa077c6b50df21d94033836b062a03bc0df804503f60e5ca908269292a1acc06882d90346179c0e941bf80ce017c02a894d045a01141c389d9150903be35a805f00aa19944a6822d038102be03380af24da153a057c2910089019e23280af00aa019c04d89f501b60a5a057c1fb008a162c05780cb00aa019ca07809b238a015c0df8c5a815f07ec8e28045297a09b403380af01de03d6664894281df1a1434181f70bc502be09782ad0035019e03380ef062601140fd94bd04be162c2338055265a02bc0978659053a1a7c9548307176502be0fd80450b1603bc02a8067265a471422f80570c0602bc076905e815f07ec8e28045297a119422f860304d6033c91981bf09b6270c057904f23ce043c0f440ef80ce01140fd94bd04d6033c2c5831701ea03bc118822313b503be18b80cb0e0207ec02280cf238a52f4135831701de08e410680f5071a09b418c801902164f4c0238cc9226e4a9c29f81e08633032c36c91c7008903be26d80ee862f01a418b846500aa2ab44fa81230a863b5c76a862f11b50c5e02281fb08ca08c406794bd04d63174827810f015e479c11191c508be180c0f4d39f0a7607a4a448d32862701540fd80450b162a12183c75515450c16397951886034f1c2f991fa85ff2a0c3dd42638216192413142fb832e0d040a5809b26b90bd60a7814d0136460a179c2f305ea)) (q (ReplayFast.packedGroup 6 0x41dc3798035296232bc14391a907e611ac18a88070892004405587691fb20a4449540ab80160bca033ce3300ae3fcc00286f300c2044c01c8659000210e403f90771fda02e4a58929100ce0c9c09c8f9301120482033c00500fe02e40de8113094a16840338457198a41ec40291a91eb603e497b8fe680cf06f4089803521ca134c27380671fcd029e133854281330c543474089852205d2034c09b15c9019e24d80f926f246a2028c055211100f617e899c804f01fc1764021848a091c1348204801310640894005813200f404c8027000a01a43a2802100ce002406586a90f6e0db402891d501ae12c2028c099001201a435487b7000a032c1b680270e8a019c23391d5019900f6013800500d21d1403391d50111009e9ee8066800b019c9ee8027013204bc0048467014e02ac0288103000a3e8405e8fa30c5e2b82013c06900ce091c32787a8800b00840048027013204bc05380ab00a2040c01e8a3f1f2e3e546d080051e9501460348067048a091c04c873f0e7204bc02880a70156008400480cb028e041c0828ca5054e035c0ee40ab819604bc0338009038a448a053c06900ce091c35187a8813301a43a2873f0e720084004800b197900f6034864d0e8a1cfc39c802100ce002406580db019e4f748ea82db297a035c15185b70b26168c12380890d521a9c2bc87b706da0d1c01e8f931b423e2425893308113002401080d70196119c305858f014d01a603393dd00d101ae06b811280d3038c03481e100d2019c166806b01120262053c4b10199026622f842680d701a403381e10bd20b32034c069014e026403380b30012008406b80ab016203ac23280cb0a8601ac7ee92df20f6451c4fe406b80ce02cc0048021268603ac06580ed06a2119406f806b21a631bc71582bf06460a2c07d822502fe0862071c4650042150a053c06900ce03ac06580b3001203b41a8802108ca119c05380e301fe015c0858f951f1236847c585d91f25042e08983cb021605fc7288db9085e4b9c6d8410b8226019c07680eb00420024065846701f6079419382cb02223fdc9d691910556275c92940fb80ce02cc010800908ca032c2338993136626dc157898710ae03ec4d540ff8a82434c10440e380ce03ac06580b3001203b41a8802108ca4d0c06f854121a6248c71540df80ce02cc004802115a2035a053c0670166002405580b100421edc83d8ca50132035c07f80e68133019c00480eb019602cc0768351010f248c08940698b1a160403380eb001230fca1340218042021c3698068810f019c065802501320024043858f014d033653081c9213d029e00480cb05c5021e01086830cfa44b406580670012008433e8683013200441b4836d010d0266033802101be01a603480cb0042002423285a3014e026434886492829029e065810a813305b40334069804201a43228009247d01a6364802180d20dac00480cb004203d48914021813611941968021019601a4004836b00ce11942c7809906ca505485b848d23de029c917406988be01a2053c9d721620914181406980d2019c00480cb08ce029c38f871329560ad401280cd09ce052c1a240cd884610942c094f2814f026c00480a70c16119419640a780ae417c033871322f101a6053806881533f247d2842f1f6d01a603380cb025e0094004814b00ae040c82f80eb01da02c403494190e26043c06440a78c06019c065812f004a002438f80a709ce052c51f8068814f019c87282cc813305bc0b5408781360b8a040c3cd035a0efa009d0a7222a18bc678400980060e1402280cb00120204342846509a2117c1c280a7296a22b4043809904f2161c009945d0399026604080cb00121a1423284d1296a093c3408689003e026438a871704fa090204cc0cb00120204342846509a205c400f8385115a488c25e94e3039a13cc071408781960024040868508ca134406680090102032c232868509a20e1405386af038e1a2483194b5115a093c19c80870286026409b80a921d217aa09bc00901960e14040868508ca1344a5a88ad049e117c9a680e3041e0ab40a882c700ad038e0658009070a020434288ad194a06a204cd0630e2e14f481e81b7097612dc27f81b30841021e1a180818006026422f808701c60b34301808081c7002404c8251070a029c87491c4810f117c04c80e3070a021c1a4812525de237412c86bd14c504969778c1081330e140224009870a002200bc4f50c5e392a004c0e30286005c004809914c6299406589e7024a04dc4cb8ef310c6213c290846511c6117c52b80570c1e11a416f8a5d1a16510209bca630196265c7798865112e279c29081370e52015c52c85f306f904de065846511c6157452c4125932e3bcc43388b10a4222b452190df0d3e1eac17781890d81026623380670012090c5304009802e019c0a180cb08ce00245ae89cd141643ac43388630fd61fc404c812516260a7c0738c8105de0bdc12f834d15fd049609b90d4813309ec065846706d6095494c86a9002a05ac3c4916105de2ec4589408f969e2d7a004c009051618bc1c640098286023c065800916be005c23288e300ce09ec597909b08be2ce423f8099016202ac092813f0c06000209fc0cb13a2119ca1f8c81041638bc65584c5169504960478b2f0286032c00b80990116283c4e882890531026604c82890006) (q (ReplayFast.packedGroup 6 0x30fc15182cb048a3264064848702a60d8c0218009147e015c5a0823f0066004a004c0670012359c0bf837280871174081811305aa01ac03381f5025e070c5c594e8807f191c664403d8d921b3c26585a3007a1a4c03b8590807b19f410f912d0b7209b400a4033806a004431780e51c69006e01c80b880333bcc43388b10fd61d5c1bb81590efa010c0d292bc802b481c11380150006133c1c98151028e1b4c022801900760ccc03081790296037c5c4907b01ce0b3404d82cf04820714a3283c311be36fc1468a4a8033481c0a38129013a044c0e2809b2a7e006200ac01521fe006c00a86c90d9e1d0c005861f0d0e481c0a384cf02a2089c0948815038a0114081803f06f2155c19a835d098a296c525846d08de4f2ca468a5c8037133c00a9207008a1d04019920b000e0b6414f81511496089c352801b0d0e07140a383350996297a019c033002a191c01e9452807f040c26591aa807b00cc00a84cf240e011401f803d05461a1c13a8647008a0a8c37b82a1049e07f487f82cb009e05d40fa821509d224a2027c03501b64c0405b403d808a00fc11381510c8e1d0439f82db042e084410d824f03fa43fc8ee834b022e442401e84e9092205d408980db0246279a01fc10d01cd00ce3a0873f099e0054903809b11e2178c0a58151028e248c72792650205006601f81c8802b133c00a8c47008a0064128824f0212025c9018c4700660054022824f04a200640848097230e0702019c045002a09446238019049e042404b8763240e00cc0b68257038a0a8416780db02ea030c11385191e5604c402794648187011400a920704a2311c00c824f0212025c3b180330186089a098c6e5051611d2061c0a525ee550204bcc471992321415180968067292c00a82570066510406141098416008c93940c3a40e279c0cf801504ae29844f381c50ea20544113898914be048c88340338032311c6648033230e0b6c06a81c10af100ce00a804504a200649038257038a332415082a3059e09c48f080c3098a00ca061c019002a011413882cb014a4bdc903822729d204b2019c04514c21d44128815120223cac0278275286e164c372865704ee11b47788a4319a6296a00cd207008a005412b81c5000e311c66481a314961b7c1ed82dd043623a406182d9052a482c0a882510596025ca848763031a51044f381d302b205f200acc471992481c0228015000e0b6414f803312864ef200ac019008a481c92181c5188e1aa400a8131099e481c0a3822102a100666238019044a0064084808306da481c04d81c5059e43c42bf86e504f23bbca1b4109808a33246238019007604241129207008a250c06b824181b600ca112c2db28be15fc8784109a7960a7c85491dd184e04241de4019988e33240228225053e474c10b945f077a15fc2c4830f0032096a112d207028e0794185830d003e4e5a110c09d044d086616b912f041f086c158420781f60b9c5a341db8b1e0e6c530820f1f8a076c04d82070389083e096858f0736298c53081470c5e36b40ed80e5013638940e294270cca168c7e441db8b1e0e6c171403394c2015416580350c5e3f5471a80330022039431c85dd0c063f6c22481da807f2f4c173803e80e301c4081413180761a540118130840b170c67441ff859e30fa0b6c16d16a907c6265802683c7158c0764027a30e03b2002c005004d0776002892e83a3001419741c1800a07020e6c00503a100fe002803e809700140254077800a01da08fc005023d0136002804c838b0014a4d4061800a01820e1c00508b106ce00288d2835b00140f141a1800a43e20c6c0051259062600293b882eb00149b74171800a322a0b7c005237905b6002928882d7001483b4167800a53720a8c0051209051e00294ec828700148a8413f800a456209cc005235904de00293488173001405c412f800a2542096c00512790486002894c823700144aa4111800a256a087c00512b9042e002896481ff00144a940fd800a24ca07dc00512bd03e6002896681db001423540eb800a25a2071c00512c1037e354948081b700441468034819f09e435990f4819b0af401a40cb8282150a008c0111b5d02f601d833701fa020c9ed40118022032c6a640119b72015c0088db1085e36ba008c0111b4200e40668035000a41dc03f80b90c5e0f2c0bd81ab14c2090c55d40bb800a1bca008c00500221bcc6c34011802235d405e8db9025a00d2008cdb9006a18bc02a8003000a0a4405d80411b5e00446c340bd80aa02f2066c035000a1ad490380cd1b72000c02a862f057a0b2c6c380cf04f600446d740cf9b7200d4317859714c20a446ba85ad02360c92066c00500c2044c6dc8da1019a36ec1938daf094a481c35a919f040e2d02066cdb900ae36bc21784391b6236d4657807f0535032e0d08db8817b09ec01a8005000636e46d7862f063200446c382cb03423532008cdb9052a0b3400880610b46044ca1a8dbb094a2ff40638db0816708cc0d7853501664a040f840b383e607c4a7f82210dad02c60b3834081573f2415e8fc680cf271457d836f15b100d602b8ff31fa610f4719800500ae3fcc21c8fed000201fc9f281130b3e022c0338ff50cba3f9c07c849b0576026c01a9207037a02648d44035800a3fb403f93e50226022c0338ff50cba3f9c24d80f90b4600e405c809b037a) (ReplayFast.packedGroup 6 0x436408180350d1a00b47e380c300de3eec5838f4e812302140d5808d88ba015c04480010c06021412282cd00ff01fc05c4089810a090c2318fc52412022472d8077006a06ac31a811f01ad022604292091bb63f14121846301ca0234267803101620222046c13d011306b42a19046810b02140698141010a015c09e90a6810b011c08a805700aa10fc23190a705060d84073854280a300048158f45206e0144788406995264f2a014cda31b5a01a403080690206015c21784391b4a36a4014849b0cba369a014c08500ae10bc6d2807f007210e46d4804d005203c4a5880bb01724a44040816b004a06f4008938f0206167c1f988110f2e513409a4085850636ac0038293260101a688a805680c718742f540538e9e1a741378085040251444218629115d0026029804900121124076405395b2014c4fb804915c2132c0318ae50d1e149c9d791a72621018e004844900923f940a4405395b2018c56d812f00d226b40248ae10012022456f8313080602349cc8ae500aa29fc0298ae3117a2b3c951848109062b44188949480a7018c029408d8012112402481488113018c25f8ada80c702240f78ae500c62b74255887515a61b7c1ed804915c21d4403489ad02b60024307809108da023405184b2811b0234044409180922b840f78ae50ea214d40d780090c1e04bc27c840323b620c4060808d8d3a132c571408980c62b7403489ad025e012457080090c1e2b7c3ac83131de2100c43388632732211c4168ae5109a0b9c02a8a7f011211b425691e503162b4a044ca3b15be26b42a2934b15c6027456740638012112402484d30291002656b8063099602244fb80d90c4a068456f804915c254940a3926d23a6026c5698ae50dbe2b542f993df0cb20a44004408981ce0124570812f15ca015453f8ad5033a054a031c08915ae018c8918ac70b1d018e0988ae3025e01245708755099a2b7c031886710ca211c414814700d227dc0bb804915c204bc5638acf2696540c56a8403012a147c22284430bee17c453f941d24aa075c0cf8ad281132b5c22d8ad715c62b7c044926d15b2097c03489f715be45cc43387eb011a09a40998ace811b01240a3408995ae2b8c0248ae1025e26b41738109147501a6266811680930404903804880a7131456d404981a201a40978089135a0234029846315be2b8c56a80d1037a189c47a88f715b204f428e80c5045216f42ae83310e5e1a6c34c85ef0bf20124536408d88c62b7c04489ad15c63bcc434878f10ce1e743ab812f018a2b5406881bd045223d447b80e9011a024404d813d15ca47cc0c3815702aa2a3c19893af0d1e10f46e340d188c62b7c4fb8089025e2b5428f80550c3629fc90f813f0a86052c49194ee8113133456f80d115ca1d4c04440d1899a2b7c044875702250226904812f045a155c08b89f715aa147c8da886521b6218c427845d15ae011c5729041255a2b4c30d91d306b20a7c06a80d1218e0d8c0448c0a82a74954569414995aa04bc5708add15ae1e7c41788510292054c5728055119229fc56981cb0599054e0978add15c22b5456b879f105a218c33b8adf105e214420281ef13ee144c7e681532a4905260978add15c22b5456b879f105a218c33b8adf105e214441484050116052457281ef13ee04542898fcd02a703740a341498be61444222414380fe52ba079c0c501e504fe0de8137027201dc01c869482674adc098c4c715b5047e12290550171045e56f81a1099e131c5718adb15b21d5c34e856110ce22c408b836b105601a208bc141010608bc0cd816502c644d4023411381ce2b8a084cac7072e4934567410188ba2b5a073c09b007a1d6c265910c807b1a1401e40df8d9e0d3a015c047005502fe3a28132803b0074190401f803e02fa066c08302c1032e00a81668193498c8d240c786ea0a02020c041018d02be02380ae818716747cd406f865201ba04bc015023d024e0a48100810b1d3c0d840818106454a023c055008a07ec023838b07220214231921f0126025c0f581af010208d204bc1fb243e0f3402a89f5092a015c08a8b99178d024e0238197012e0114023808503f6487c1c583cd0722118c02a8092812f08bc2808047008a02140fd921f0722118c1c3838b06d6015406991a3077e2a9c53f8a8b277e2a92042c047008a03bc1c583871a5d011e022809703f6011c904846308ba243406982db0c06032c0f04047808a025c0fd8047121a0b6a023c4cd012e0114486829304d60214124824b098e133c0fd8055008e026c1179153027e15a40908a6f0d963834a744047808a457c04b8249052609ac136824b00aa0ba44fa80c308da017c09f851b008e44dc1628ff8818701544fa84cf008a025c17480552a5a0c1c02f94f710ce211c9a58a9c816f25c43434097899e025c061809700aa118c90480b6812f133404b805f0286549402a809b039a01141498269027e315c33584c706a5025ea9284cd04fe050c332804500aa017c0648083045e1a3c04b80aa819309fc02a89f5074e073406689ce8187020c8a480d3042902de1e68093a3062ab417f8910810b00ec0418093010a041c0db8c27037502761c48020812f2f04a948c5680b7016c9894043891a4514052401383ba0dbc07f4009899e332426580d90c4a117413d926d24aa2b1c0b98247260e461c12194db04d6)))) (q (q (ReplayFast.packedGroup 6 0x9e31280d9004d022e02e80af00ae02c45af8b5703a249bc5a180b9166e2194414851d011e022c930844481730174057805701f202c45af8b5703a249bc431882d0a3a023c48c8917018a183c1af845308fe101c2d582e7053a2b4458a86df0a66197c336930e816302bc5ab80f900ba015c058809b141a02e40dc913b05ca2a9205cc05d0eb203e458a83091d8502c614e824300f502be0578b1500ba03e459680b1141a06747f28b5e816301740f7808f16be14d45968b430a460a7405880b5835e14d411981f329fe524c05a93a1047a48a2058c68f275e412a057c1b90dea446c14e40ad80aa2f04174940e8157026c5a2809b099a27440758229009a022413f84cb097e2d7c5a5875509c202a61218008814f4e5408e40018002081a051c00103b5028600080aa813b00045a040978002298204ac0011545024e000823081230004111408d8002025a044c0010389021e000816c810b000494c40818002539203fc001215d01ee00080ca80f300040a8407580022f0a038c00117bd01be000876480d7000408540698002282a031c00115fd01760008b5a80b700045aa405180022732027c001168d01360008b5c80730004077402da30e007a013c0010385007e00080ec80370b2c01c80610036168c00f809b015a043402b8027002a173c966918704324d5434590d90c8a083c8cc85b5009a02044568c6e804f000404d824303e21a3a00fc01b0b460b2c01c8061017201fc09b807b003e009c073802d04861a443248647009e200ca7e8269099a0142027d06d0e3900b600d8039259a483c5374027821a0a94000817504f6024a00fc03900fe015c00d85a3059622ac2b180010a8614f402e871501da04dc09c933900c64cdc324862110a9006e165803900c2006c013802d0486016c027892300d6007c07b8c2719920eea027c05b00c20b2c00d8027005a090c01c801f009e248c3a0806b184e446a027c24305b2248c148826904c2040a016c01b00c201bc000802700360b2c01c806104a2000c0528049160e05440658069024601c436840278002006c1658061004e01d41288003005a1c4c896821302ea013a03ac02700360184037c0010196089c0a3866b09aa04ac034c9e7005f000450582e701f9009e00d8039004e0a4405080b8804f0184605801b05960b6c39d883f005d006e0008027002a006c165918703c5009e0008061004e524c2668057013601a40ae8227012e050ca7880a923de02942c74069804e158c017402780020b2c013405b859600e404d8713026e4772028c923058501260008226805f00bc00d871f04860b2c0308a8900b650cc328807d00d20022017c01b0e3e00bc010831d0dca2d12017c0010596461c5a082470486018414880f71ff60b64897823f042e24543a0803526da13f431785151fdd006e38f8243059600e403084cf003601e418b8ffb188d006e8b18086800b120c45c400180ae00bc00d80011aa2304400a828d2412006c01780490002000c51e80048093015c01780490036417a024c02f00360004024846300a20a3c46092c3002a011430d91a514c61af446e80a701be505c09e4051805e006c608404980363544017c45d005d0106266858e805f010430182cd00370004017920702ba006a020c001008900be00d8003003606640c8802f00720622017d207003606440cb802f24120004266845d037e01040248747198a438c0d789b1151208fc104404988ba012400090d90b02509a024c01b099a48240cb89150a76064422e8001037e0104903802f02ee2a4c9c4800f00a208fc03e804900d319ac03a83ee80a30004695805701b628ec51e825306ad0106266874b1fa22454a44853a805f48248c1401ba40e006a016c23705b5006e016801b234a00bc904935508ba0174020402f8002011400d84630c3629bc05a808100ae00bc141920926aa014422e90d880a348243478d17000231bc02680cf09a100be05c8081027900b6000861b14de011401c802c8037186c537802f00350106a028056805f000430d8a6f008a02d40408001008a02d430d82cb00c2431c16d91dd062e01a410d802f04a2029405f8b0708c65052017d209000201045498463039e1342000d2c300024824903802f00a20a4c06982cb007201840bd846309a23bdc30d8317009a14ec241913480a30004903920908c604542a182cb00720184121807f0d1e458c104402f8002034c1658a6a805b06ac05c4001a58600049038463015e48240018291048a428410b8211005a150c0008291218e49b40f4402d819a07b4a4083968003481c904861b08c60324000802d02e6090c130824515d2239404080570a3a00c457491830a860cac18e4001805209ec313805720be1174301835b00023e8c15b8e188003015c82f93b508ba4604273860306b600a4000827b0c4e0f7c9cd802f00a2386c7128e1f0b564cec43e88850ed2250440792db08e20fca028c02f2736000413d86270ca603949708faa805b0154023940e800b4d7446e4001a40e015c000802d000a02ec13d829100a100b6016805708ba0492002c45d0c0600b4904800121ca4364002803504864eb4346823f0bc2139c368402d8002481c23180ae8003015c000808b0122429a000c45d00ae02240008603010a090c1228247011a06f40b480911b56388c791920700c2) (ReplayFast.packedGroup 6 0x163a028c31519b5013e3438008809b0ba4004404b862a2492024c3150101011618a945280630c54018404386720022020c24b001100ee33f800880730924004403780120dc457b8cda801f02940078a3e806b4acca4b402f8006040a013c2c128ad00667fc8a9a8023005c01c4003800600440138046800700440018019004e0a4c022401980220064013c2430001006612f801700220cdc00180190076015408c8095008a017c0d9802b0eb20ba413584a92a5a05644a2829d1992039c26287a7055209fc9a0851910ce218c3ce87eb0306048454e8a8d01c21a840c086df03160d541d0912a804753e403e4011802e0042003c0070526005405140118022007e936801e802300440cb8291002a0e6a008c011000100767d68fc703b2389a008c01d002201840d4803b029606542aa814f020e007c22b8ca8803b00ec008814b032a15540238247029e041c0c7817702be420405e801900c2007429e801f19521bc4a00401d84f600240f0845704da32e49818a1f260e112c00e80231baa1dfc72a40238c5e09346df809c803b412c18d8f7e802302f4004801900c200ec04d808325aa0534082801d28ca008c0138193006a1c6c00881a7049a02ea013c6e503f22d12011cfb503264ed200ec01d2a06007a00ec457003d00661a185a303ee098c030803b05ea008c083801904ba078415c84290d9e491a00cc03b05f60d0c2d181f705ea041408390ff05264f4c06f80190d26460c13281e70295006613382d100f9005e22d85630ad6005c02a801903d201f200cc45b004e015c4608fb50c06049c211905d084a161c2c081f30369005e26584bf004e015400e856b0ac6116c00c80ab005e1a3c9aa94ff266e0d0c14b80570a46027c00b801b012900be2b1856b097e018448a94930e7a53c200ec01b0f4d006600d8114800b000c0044001802a0004002808700310016002801900aa1d6400e822b262a219c43188b10fe201ec2e1837f05ce3ba429c8b730d8a048408780ff0cc619ac07d872901d6002404d807d09ca03f414a811b21820bbc00190b0803b01ec03c80050eb2006402a85c3003a048408780410ab2015c433886310d2211c458884f113a023c07f804901d6010c071802f011e03fc2e187590e5e1b141bd84c7001203ec18f80368093198c2f983050d7d010e00e8019000a043c03c80410ab2219c458808f01fe219486d80550242026c05c80fd023623f40048383236201f41518285239e094492540418a32146c075809b01f900be01784c701f500be16993d70cc2046c1b5837b01d608e4004401d800a0b9c00c400580ba01ac00c8005098e01fc0178050800b0074034809b00ba013c34e801d00d20274000805b00d608b402680050aba020c117836b289601c200ec0190002016c02a809500ba01d404e8049098e012c0388053008200248d8836b009e1a7428d806b045a0a2c03e801d22ee0a8432c813b0086359a029c2890097013c04e804900820024035822d16e60a3403592f110ce1fac11680290706031c031404980d601fc92f8050808301ac97888670f3a08b41bd866b12ee21ec02884c7009d00de467811a8003015c22d8000800b01ac026805d012602743318004800313342658019000201ac0288085005f01640ae802880030004013801900f6022417385c30222080c0714005803201ac0428051009a013c02c8b52800300dc01380190996133425f8005009601043aa82e7005e02340008079009205bca04404180960274042805100d2013459e804e806f132c00280450a6a1ad401b804100364ed2020c4cd008202cc45640378a6a06bc1199493006e07ca00cc07b229e006452f802714ca077c036805314ba02d4053405394b2006452f84cd132e009c532807b012e198c02987b8814f133435a80090736163c332823b11d901b600c8a5f004e29948a78097025a279c52a819d14962b4452e86dd01e6116c52b401983be00644f3809b00ae02c403680a6816302c452e8097025a46cc431882d018902c602b806d94ca025c096822d229e01ec2f98ad114961b7c6fc85328033015c2ab801f0162292c0cf8097025a46cc43290db03aa04640de81710192297403683c1039251044148867108e01eca818403083a111422185f10196290c00c8997283a131ca5f40cb819603648a782510b2609cc4ee40cb8d020baa064c0b11496025c09691b310c6213c416928f0806031652a879f2a06295a058d14f018a01f2036d14f012e04b4116807d018a292c058914f00fa01b4062c29f229d02c604d80b114c901b65258097025a1d6403689e68187500c4d140c1853a00ac02f931f2a5902fe797833e8177384c18d8e5e814b07940528008817306e489d40b18dbe061402b40af853e01f2047c69f06ea0812045c1031f4612947e440278ac6009c00d871f0ebe1c7437380af038e023c04580e7067206a410684cd115902be3af80e70439023e073875f00060872045c0270ebe039c121821c80fb006c16640278ebe1c747f281ef08b60454a2181e0800b02c45af80f900ba00145068055154a015c0ce8ad11629001602e80af00ae03e40588b5f16ae07449378865112e20a428e808f035e01bc3ac8b4301722cdc06c86250116009c201841f20ea11045528ad1162a1b7c1b3853300fa129424c80cd09a2001481f950b1da1)) (q (ReplayFast.packedGroup 4 0x9ac090800715424c544338847000a0154001952d153a1c3c9a58a9f08da4ce40b594e8800f2a6c002c003004e0014003803d001a011401f84cb00ee002a003c005001a03d40028015001a001c01388d70036132c02b800f003a0b5400980330091007651f93b525fe417a007c057000a005400688d70036009c003809d00ce00a408190a7003a18bc1948f94801b001400a82910996007a003c4cf000b00141b5800d000e003c029826920d5003e002836b001a001c0118260801b00141b5802700020a4c122802104d6006c018805f001a02bc0198051006e42d2002c0030009001e1498000800b003c00280270206017401280af013201f40528059002e001c268806f05a24a8c025402781520002011c05b00f90016007800505c20914123806300ca01f415182a1004e005c02c9428801f000c000806b0526091412380a922be003c030864b0c920cec011400f80d600b404d80010526097c054802101ba01f40078295006900b60018001015202640358293048e1334037802d03fe0b442a880a480d713340008291003d00d6a5d8a0715f62d0c58782f1006a4b1a01bc315006d002605f8008800f0c540034069816e0022033c31500cd018e18a814480c30c54039405f862a024202ec3151245016e138800880b30c54a0f4053862a) (q (ReplayFast.packedGroup 2 0xc01c8041052613140068043007609b4004806900160b6ca8f91f9042e086c660400d800a040c02a80950f4e028404584a50c5e3e82003c005015a0014020829300aa131426580e7001a010c026826d0012001c5538aa1009e002c28c8ba723f20062006c005099606cc26280390526015404a8cc9009a) (ReplayFast.packedGroup 1 0x1000a011c0028011000a00ac02a8003052609a4003802f02521e9a003c0050185000e0028011002e001400380030526097c02680c08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34239 : (runProg 6 (evenMask 217) (s34239,get4 s34239 0) p34239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s34239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R (R Z7740 u98 98) u99 99),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z5137,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),Z6051,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2776,(R Z6930 u118 118),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z977 24),(R Z5333 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2121,(R Z6344 u118 118),Z2121,Z2121⟩,⟨Z2998,Z7099,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1271,(R (R Z5606 u32 32) u96 96),Z1271,Z1271⟩,⟨Z2348,(R (R Z6592 u99 99) u116 116),Z2348,Z2348⟩,⟨Z3189,(R (R Z7359 u98 98) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z586,Z4895,Z586,Z586⟩,⟨Z1422,(R Z5812 u102 102),Z1422,Z1422⟩,⟨(R u113 Z2526 113),(R (R Z6777 u68 68) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7629,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z7774 u99 99) u118 118),(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z5174 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1917,(R Z6091 u116 116),Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6978,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨(R u87 Z1052 87),(R (R Z5369 u32 32) u96 96),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2154,(R Z6456 u98 98),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R (R Z7119 u94 94) u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R (R Z4552 u32 32) u96 96),Z471,Z471⟩,⟨Z1298,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1298,Z1298⟩,⟨Z2364,(R Z6663 u116 116),Z2364,Z2364⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7424 u98 98),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4936,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1453,(R Z5845 u106 106),Z1453,Z1453⟩,⟨(R u49 Z2549 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3445,(R (R Z7649 u98 98) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7839,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5235,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1945 u40 40),(R Z6135 u99 99),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z6998 u98 98) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3875,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1090 24),Z5407,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2274 108),(R (R Z6500 u94 94) u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),(R Z7144 u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z497,(R Z4777 u106 106),Z497,Z497⟩,⟨Z1330,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨(R Z2398 u102 102),(R Z6711 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),Z7467,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z678,(R (R (R Z5003 u32 32) u96 96) u102 102),Z678,Z678⟩,⟨Z1506,Z5938,Z1506,Z1506⟩,⟨Z2658,(R (R Z6844 u68 68) u98 98),Z2658,Z2658⟩,⟨Z3517,(R Z7683 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3756,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z938 u23 23),(R (R Z5265 u32 32) u96 96),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 Z2065 104),(R Z6252 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2976,(R Z7057 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u24 Z359 24),Z4121,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1194 24),(R (R Z5539 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2315,(R Z6555 u98 98),Z2315,Z2315⟩,⟨(R u63 Z3138 63),(R Z7296 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4854 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1388 u95 95),(R (R Z5789 u102 102) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6737 u68 68) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3295 127),(R (R Z7588 u98 98) u99 99),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,Z5049,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5999 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z6886,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3564,(R (R Z7710 u94 94) u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7747 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R Z5144 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1875,(R Z6059 u94 94),Z1875,Z1875⟩,⟨Z2806,(R Z6944 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z987 24),Z5346,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2130 u106 106),(R Z6411 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,(R Z7105 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4525 u32 32) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5643,Z1280,Z1280⟩,⟨Z2352,(R Z6600 u99 99),Z2352,Z2352⟩,⟨Z3196,(R Z7375 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z590 u44 44),Z4909,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1429,(R Z5817 u106 106),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R (R Z6783 u68 68) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R (R Z7633 u94 94) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3672,(R Z7793 u99 99),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),Z5183,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z6099,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R (R Z6982 u94 94) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z275,Z3848,Z275,Z275⟩,⟨(R u87 Z1063 87),(R (R Z5383 u102 102) u106 106),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2159 u44 44),Z6464,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,(R Z4653 u106 106),Z475,Z475⟩,⟨Z1307,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1307,Z1307⟩,⟨Z2368,Z6671,Z2368,Z2368⟩,⟨(R u63 Z3237 63),(R Z7436 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4949,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1468,Z5853,Z1468,Z1468⟩,⟨(R u49 Z2596 49),(R Z6825 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R Z7657 u99 99) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R Z7850 u116 116),(R u1 Z103 1)⟩,⟨(R u82 Z904 82),Z5246,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1977,Z6147,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z7008 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1101 u18 18),Z5414,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u108 Z2278 108),(R Z6520 u94 94),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3100 108),(R Z7150 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4781,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1344,(R (R Z5741 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6718 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7488 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z686,(R (R Z5007 u32 32) u96 96),Z686,Z686⟩,⟨Z1510,(R Z5959 u68 68),Z1510,Z1510⟩,⟨(R Z2670 u36 36),(R (R Z6860 u68 68) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3524,(R Z7687 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z948 87),(R Z5282 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 Z2076 104),Z6264,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2980,(R Z7071 u94 94),Z2980,Z2980⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4212 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R Z5554 u102 102),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2327,(R (R Z6560 u98 98) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z7330 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4858 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1393 u95 95),(R (R Z5796 u102 102) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6744 u68 68),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3318,(R (R Z7594 u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z712,(R Z5064 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6015 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6891 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R (R Z7721 u94 94) u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7758 u98 98),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R (R Z5158 u102 102) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1891,(R Z6064 u98 98),Z1891,Z1891⟩,⟨(R u63 Z2820 63),(R Z6968 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z260,Z3816,Z260,Z260⟩,⟨(R u82 Z998 82),Z5359,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2135,Z6435,Z2135,Z2135⟩,⟨(R Z3015 u106 106),(R Z7109 u99 99),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4536 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1286 u81 81),(R (R Z5659 u32 32) u96 96),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2356,(R Z6619 u116 116),Z2356,Z2356⟩,⟨Z3201,(R (R Z7395 u116 116) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z601 108),Z4921,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1440,Z5824,Z1440,Z1440⟩,⟨(R u113 Z2537 113),(R (R Z6807 u68 68) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7639 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7805 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z5199 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R u24 Z2877 24),(R Z6988 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨(R Z1074 u81 81),(R Z5388 u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2210 u44 44),(R Z6483 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7129 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z482,Z4756,Z482,Z482⟩,⟨(R u82 Z1316 82),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2373,(R Z6695 u118 118),Z2373,Z2373⟩,⟨(R u63 Z3242 63),(R (R Z7444 u98 98) u99 99),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4972 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1473,Z5867,Z1473,Z1473⟩,⟨(R u49 Z2609 49),(R (R Z6831 u68 68) u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,Z7663,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3735,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u82 Z908 82),Z5256,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z2001 u40 40),(R Z6159 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z7015,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3884,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1168 87),(R Z5514 u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z6528 u94 94) u118 118),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3110,(R Z7161 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4815 u32 32) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1364,(R (R Z5745 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6723 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7577,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R (R Z5011 u32 32) u96 96),Z691,Z691⟩,⟨Z1520,(R Z5980 u68 68),Z1520,Z1520⟩,⟨Z2700,(R (R Z6871 u68 68) u116 116),Z2700,Z2700⟩,⟨Z3546,(R (R Z7693 u94 94) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z960 87),(R Z5294 u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2086,(R Z6283 u116 116),Z2086,Z2086⟩,⟨Z2986,Z7076,Z2986,Z2986⟩⟩,⟨⟨Z406,(R (R Z4272 u32 32) u96 96),Z406,Z406⟩,⟨Z1236,(R Z5568 u106 106),Z1236,Z1236⟩,⟨Z2338,(R Z6568 u98 98),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z7341 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4874 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,(R (R Z5801 u102 102) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2511 49),(R Z6764 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R Z7609 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u94 94),Z5070,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u36 36),(R (R Z6023 u68 68) u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2765,(R Z6898 u116 116),Z2765,Z2765⟩,⟨Z3589,(R Z7729 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R (R Z7766 u98 98) u116 116) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z5164 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z6079,Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R Z6972 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z265,Z3827,Z265,Z265⟩,⟨(R Z1045 u23 23),(R (R Z5365 u32 32) u96 96),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2144,(R Z6444 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3019 63),(R Z7115 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R (R Z4547 u32 32) u96 96),Z459,Z459⟩,⟨Z1291,(R Z5679 u102 102),Z1291,Z1291⟩,⟨Z2360,Z6627,Z2360,Z2360⟩,⟨(R Z3224 u118 118),(R Z7420 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4928 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1445 u96 96),(R Z5839 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2543 49),(R Z6814 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R (R Z7643 u98 98) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3699,(R Z7816 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z793 79),Z5222,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1941,(R Z6127 u94 94),Z1941,Z1941⟩,⟨(R u49 Z2917 49),(R (R Z6992 u98 98) u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1080 24),(R Z5399 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 Z2219 108),Z6492,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3075,(R (R Z7135 u98 98) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z486,Z4767,Z486,Z486⟩,⟨(R u82 Z1323 82),(R (R Z5731 u32 32) u96 96),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2390,(R (R Z6701 u116 116) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4980 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5882,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z6837 u68 68) u94 94) u118 118),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3741,Z158,Z158⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2029 u99 99),Z6168,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2965,Z7033,Z2965,Z2965⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4005 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z5535 u32 32) u96 96) u106 106),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2303,(R Z6539 u98 98),Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z7169,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,(R (R Z5749 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6730 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),(R Z7584 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R Z5037 u106 106),Z695,Z695⟩,⟨Z1525,(R (R Z5991 u68 68) u98 98),Z1525,Z1525⟩,⟨(R u49 Z2712 49),(R Z6880 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R (R (R Z7702 u94 94) u99 99) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z967 u81 81),Z5309,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2105,(R Z6308 u94 94),Z2105,Z2105⟩,⟨Z2990,Z7081,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4380 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1264,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1264,Z1264⟩,⟨Z2343,(R Z6580 u99 99),Z2343,Z2343⟩,⟨Z3177,(R (R Z7350 u94 94) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z567,(R Z4888 u106 106),Z567,Z567⟩,⟨Z1408,(R Z5807 u102 102),Z1408,Z1408⟩,⟨(R u49 Z2517 49),(R Z6771 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,(R Z7621 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R Z5108 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R Z6028 u68 68),Z1783,Z1783⟩,⟨Z2770,(R Z6921 u94 94),Z2770,Z2770⟩,⟨Z3596,(R (R Z7733 u98 98) u99 99),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7744 u98 98),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨Z2777,Z6934,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z978,Z5339,Z978,Z978⟩,⟨Z2122,Z6348,Z2122,Z2122⟩,⟨Z3002,Z7101,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,(R (R Z5607 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2349,(R (R Z6595 u99 99) u118 118),Z2349,Z2349⟩,⟨Z3190,(R (R Z7360 u98 98) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R Z587 u44 44),Z4900,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1423,(R Z5813 u102 102),Z1423,Z1423⟩,⟨(R u113 Z2527 113),(R Z6778 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R Z7630 u116 116) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7775 u99 99),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z5175 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R Z6092 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6979 u116 116),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z271,Z3842,Z271,Z271⟩,⟨(R u87 Z1053 87),(R (R Z5370 u32 32) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2155,(R Z6459 u99 99),Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R Z7120 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R Z4593 u102 102) u106 106),Z472,Z472⟩,⟨Z1300,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1300,Z1300⟩,⟨Z2365,(R Z6664 u116 116),Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R Z7431 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4941 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1454,(R Z5847 u106 106),Z1454,Z1454⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6819 u68 68) u98 98),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3451,(R (R Z7650 u98 98) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7841 u116 116),(R u1 Z91 1)⟩,⟨(R u82 Z901 82),(R (R Z5236 u32 32) u96 96),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1946 u40 40),(R Z6136 u99 99),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6999 u98 98) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u24 Z1091 24),Z5408,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2275 108),(R Z6504 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3095 u44 44),Z7146,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z499,Z4778,Z499,Z499⟩,⟨(R u82 Z1334 82),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6712 u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z7485,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z679,(R (R Z5004 u32 32) u96 96),Z679,Z679⟩,⟨Z1507,(R Z5942 u116 116),Z1507,Z1507⟩,⟨Z2665,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2665,Z2665⟩,⟨Z3519,Z7684,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3758,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z940 u23 23),(R (R Z5266 u32 32) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6256 u98 98),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2977,(R Z7065 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z364,(R (R Z4145 u32 32) u96 96),Z364,Z364⟩,⟨(R u24 Z1195 24),(R (R Z5540 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2318,(R Z6556 u98 98),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7304 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4855 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1389 u95 95),(R Z5790 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z6738 u68 68) u98 98),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3296 127),(R Z7589 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,Z5059,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6888,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,(R Z7711 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7755 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z5145 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,(R Z6060 u94 94),Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6945,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨(R u24 Z988 24),Z5348,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2131 u106 106),(R Z6412 u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),Z7106,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4527 u32 32) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u81 81),(R (R (R Z5654 u32 32) u96 96) u102 102),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2353,Z6608,Z2353,Z2353⟩,⟨Z3197,(R Z7385 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4910 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1434,(R Z5818 u106 106),Z1434,Z1434⟩,⟨(R u113 Z2532 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R (R Z7634 u94 94) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R (R (R Z7794 u99 99) u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z5186,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨(R u24 Z2863 24),(R (R Z6983 u94 94) u99 99),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z276,Z3849,Z276,Z276⟩,⟨(R u87 Z1064 87),(R Z5385 u102 102),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R Z4657 u106 106),Z478,Z478⟩,⟨(R Z1309 u18 18),(R (R (R Z5722 u32 32) u96 96) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2369,Z6672,Z2369,Z2369⟩,⟨(R u63 Z3238 63),(R (R Z7441 u94 94) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4967,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,Z5859,Z1469,Z1469⟩,⟨(R u49 Z2597 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7658 u99 99) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7851 u118 118),(R u1 Z104 1)⟩,⟨(R u82 Z905 82),(R (R Z5247 u32 32) u96 96),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z7012,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1108 82),Z5416,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6524 u94 94) u116 116),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3101,Z7151,Z3101,Z3101⟩⟩,⟨⟨(R Z508 u106 106),Z4787,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1345,(R (R Z5742 u32 32) u96 96),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6719 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7567 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z688,(R (R Z5008 u32 32) u96 96),Z688,Z688⟩,⟨Z1517,(R Z5967 u68 68),Z1517,Z1517⟩,⟨(R Z2671 u36 36),(R (R Z6861 u68 68) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3525,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z949 87),(R Z5284 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6271,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2981,(R Z7072 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u104 Z383 104),(R Z4225 u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R u24 (R Z1204 u23 23) 24) u32 32),(R Z5555 u102 102),(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R u24 (R Z1204 u23 23) 24) u32 32)⟩,⟨Z2328,(R (R Z6563 u98 98) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z7331,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4869 u102 102) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,(R (R Z5797 u102 102) u106 106),Z1394,Z1394⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6745 u68 68) u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3319,(R (R Z7595 u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z5066 u106 106),Z715,Z715⟩,⟨Z1729,(R Z6016 u68 68),Z1729,Z1729⟩,⟨(R Z2750 u118 118),Z6893,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,(R Z7722 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7763 u98 98) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),(R Z5160 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z6067 u99 99),Z1892,Z1892⟩,⟨(R u63 Z2823 63),(R Z6969 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5360,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2141,Z6436,Z2141,Z2141⟩,⟨(R Z3016 u106 106),Z7110,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4540 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1287 u81 81),(R (R Z5660 u32 32) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2357,(R Z6620 u116 116),Z2357,Z2357⟩,⟨Z3203,(R Z7396 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z603,Z4923,Z603,Z603⟩,⟨(R Z1441 u96 96),Z5828,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6808 u68 68) u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,(R (R Z7640 u94 94) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7812 u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z5205,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,Z6123,Z1932,Z1932⟩,⟨(R Z2880 u40 40),(R (R Z6989 u94 94) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z1076,(R Z5389 u102 102),Z1076,Z1076⟩,⟨(R Z2212 u44 44),(R Z6484 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7131 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,(R (R Z4757 u32 32) u96 96),Z483,Z483⟩,⟨Z1317,(R (R Z5728 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2377,(R Z6696 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z7445 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4975,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,Z5870,Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R (R Z6833 u68 68) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7664 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3737,Z146,Z146⟩,⟨(R u82 Z910 82),Z5257,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z2002 u40 40),(R Z6160 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z7026,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u87 Z1171 87),(R (R Z5521 u32 32) u96 96),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2295,(R Z6532 u94 94),Z2295,Z2295⟩,⟨(R u108 Z3113 108),Z7162,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z512,(R (R Z4827 u32 32) u96 96),Z512,Z512⟩,⟨Z1366,(R (R Z5746 u32 32) u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6727 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7578 u94 94) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R (R Z5022 u102 102) u106 106),Z692,Z692⟩,⟨(R Z1521 u32 32),(R Z5984 u68 68),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2701 49),(R Z6873 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3547,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z961 87),(R Z5295 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2095,(R Z6284 u116 116),Z2095,Z2095⟩,⟨Z2987,Z7078,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),Z4311,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1259,(R Z5569 u106 106),Z1259,Z1259⟩,⟨Z2339,(R Z6571 u99 99),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4875 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,(R Z5802 u102 102),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6767 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7610 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z721 u94 94),Z5072,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1736 u36 36),(R (R Z6024 u68 68) u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2767,(R Z6899 u118 118),Z2767,Z2767⟩,⟨Z3591,(R (R (R Z7730 u94 94) u116 116) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z7767 u98 98) u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z5166,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6973 u99 99),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R Z1046 u23 23),(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R Z7116 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z460,(R (R Z4548 u32 32) u96 96),Z460,Z460⟩,⟨Z1292,Z5698,Z1292,Z1292⟩,⟨Z2361,Z6628,Z2361,Z2361⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7421 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4930 u106 106),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1446 u96 96),(R Z5841 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u49 Z2544 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7644 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3703,(R Z7817 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z810 u96 96),(R (R Z5224 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1942,(R Z6128 u94 94),Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R Z6993 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1084,(R Z5401 u106 106),Z1084,Z1084⟩,⟨(R u108 Z2225 108),(R (R Z6495 u94 94) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3082,(R Z7136 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z488,Z4772,Z488,Z488⟩,⟨Z1324,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1324,Z1324⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6703 u116 116) u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4984 u106 106),Z669,Z669⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5918 u99 99),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2652,(R (R Z6838 u68 68) u94 94),Z2652,Z2652⟩,⟨Z3501,(R Z7675 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3742,Z162,Z162⟩,⟨(R u82 (R Z914 u81 81) 82),(R (R Z5262 u32 32) u96 96),(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6236,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2966,(R (R Z7034 u116 116) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z353,(R (R Z4007 u32 32) u96 96),Z353,Z353⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5536 u32 32) u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2312,(R Z6540 u98 98),Z2312,Z2312⟩,⟨(R u63 Z3126 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4851 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,(R (R Z5750 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6732 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,(R Z5038 u106 106),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5992 u68 68) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2713 49),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3559,(R (R (R Z7703 u94 94) u99 99) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z970,Z5311,Z970,Z970⟩,⟨Z2107,Z6336,Z2107,Z2107⟩,⟨Z2991,Z7095,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),(R Z4393 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1265,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1265,Z1265⟩,⟨Z2344,(R Z6587 u99 99),Z2344,Z2344⟩,⟨Z3182,(R (R Z7351 u94 94) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z573,Z4890,Z573,Z573⟩,⟨Z1409,(R Z5808 u102 102),Z1409,Z1409⟩,⟨(R u49 Z2518 49),(R Z6773 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7622,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),Z5112,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z6031,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2773,(R Z6922 u98 98),Z2773,Z2773⟩,⟨Z3598,(R (R Z7737 u98 98) u99 99),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7745 u98 98) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z733 15),(R (R Z5140 u32 32) u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1873,Z6055,Z1873,Z1873⟩,⟨Z2778,(R Z6935 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z979,(R (R Z5341 u32 32) u96 96),Z979,Z979⟩,⟨Z2125,Z6404,Z2125,Z2125⟩,⟨Z3004,Z7103,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,(R Z5621 u102 102),Z1274,Z1274⟩,⟨Z2350,(R (R Z6596 u99 99) u118 118),Z2350,Z2350⟩,⟨Z3194,(R Z7369 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R Z588 u44 44),Z4904,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1424,(R Z5815 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R Z6780 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7631 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7786 u99 99),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z5177 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R Z6095 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6980 u118 118),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z272,Z3845,Z272,Z272⟩,⟨Z1057,(R (R Z5371 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2156,(R Z6460 u99 99),Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z7122 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z473,(R Z4617 u102 102),Z473,Z473⟩,⟨Z1301,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1301,Z1301⟩,⟨Z2366,(R Z6667 u118 118),Z2366,Z2366⟩,⟨(R u63 Z3234 63),(R Z7432 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4943 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R Z5849 u106 106),Z1464,Z1464⟩,⟨Z2594,(R Z6821 u68 68),Z2594,Z2594⟩,⟨Z3452,(R Z7651 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7842 u118 118),(R u1 Z92 1)⟩,⟨(R u82 Z902 82),Z5241,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1948 u40 40),Z6139,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7000 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1092 24),Z5412,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6512 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3096 u44 44),Z7148,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z502,Z4779,Z502,Z502⟩,⟨(R Z1337 u94 94),(R (R (R Z5737 u32 32) u96 96) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R Z6713 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R (R (R Z5005 u32 32) u96 96) u106 106),Z682,Z682⟩,⟨Z1508,(R Z5955 u68 68),Z1508,Z1508⟩,⟨(R Z2668 u36 36),(R (R (R Z6846 u68 68) u98 98) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R (R Z7685 u116 116) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3759,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z941,(R (R Z5267 u32 32) u96 96),Z941,Z941⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6259 u99 99),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2978,(R Z7066 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4147 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1198 24),(R (R Z5541 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2319,(R (R Z6557 u98 98) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z7305 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4856 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1390 u95 95),(R Z5791 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2493 108),(R Z6740 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R Z3316 u96 96),(R Z7591 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z708,Z5061,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6007 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3569,(R Z7719 u94 94),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7756 u98 98) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z5146 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z6061 u98 98),Z1886,Z1886⟩,⟨(R u63 Z2811 63),(R Z6960 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z251,Z3813,Z251,Z251⟩,⟨(R u24 Z989 24),(R (R Z5352 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2133 u106 106),(R Z6416 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3013,(R Z7107 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1283 u81 81),(R (R Z5655 u32 32) u96 96),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2354,Z6616,Z2354,Z2354⟩,⟨Z3198,(R Z7392 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z594,(R Z4912 u102 102),Z594,Z594⟩,⟨Z1435,(R Z5819 u106 106),Z1435,Z1435⟩,⟨(R u113 Z2534 113),(R (R Z6791 u68 68) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7635 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7796 u99 99) u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z5189,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z6111,Z1929,Z1929⟩,⟨Z2870,(R Z6984 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z281,Z3854,Z281,Z281⟩,⟨(R u87 Z1065 87),(R Z5386 u102 102),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2203,Z6479,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z7127 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,Z4733,Z480,Z480⟩,⟨(R Z1312 u18 18),(R (R (R Z5723 u32 32) u96 96) u102 102),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2371,(R Z6691 u116 116),Z2371,Z2371⟩,⟨(R u63 Z3239 63),(R (R Z7442 u94 94) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4968 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z5864,Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7659 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R (R Z7852 u116 116) u118 118),(R u65 Z126 65)⟩,⟨(R u82 Z906 82),(R Z5251 u106 106),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1990,Z6155,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z7013 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5417,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6525 u94 94) u118 118),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3107 108),Z7159,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4788 u32 32) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1362,(R (R Z5743 u32 32) u96 96),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6720 u68 68) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7568 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z5009 u32 32) u96 96),Z689,Z689⟩,⟨Z1518,(R Z5971 u68 68),Z1518,Z1518⟩,⟨(R Z2672 u36 36),(R Z6862 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3528,(R (R Z7689 u94 94) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z950 87),(R Z5285 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨Z2982,(R Z7073 u99 99),Z2982,Z2982⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4269 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5558 u102 102),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2329,(R (R Z6564 u98 98) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R Z7332 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4872 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1396,(R (R Z5798 u102 102) u106 106),Z1396,Z1396⟩,⟨(R u49 Z2509 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7596 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u94 94),Z5068,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1733 u36 36),(R (R Z6019 u68 68) u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2756,Z6895,Z2756,Z2756⟩,⟨Z3578,(R (R Z7727 u94 94) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7764 u98 98) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z5161 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z6068 u99 99),Z1893,Z1893⟩,⟨(R Z2829 u23 23),Z6970,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨Z262,Z3820,Z262,Z262⟩,⟨Z1023,Z5362,Z1023,Z1023⟩,⟨Z2142,(R Z6440 u116 116),Z2142,Z2142⟩,⟨(R Z3017 u106 106),Z7112,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4544 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,(R (R Z5661 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2358,(R Z6623 u118 118),Z2358,Z2358⟩,⟨Z3209,(R Z7397 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z604 108),Z4925,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1442 u96 96),Z5834,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2541,(R Z6810 u68 68),Z2541,Z2541⟩,⟨Z3418,(R (R Z7641 u94 94) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7813 u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z5206,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,Z6124,Z1933,Z1933⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6990 u94 94) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R u24 Z1078 24),(R Z5397 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2214 u44 44),(R Z6487 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z7133 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4759 u102 102),Z484,Z484⟩,⟨Z1318,(R (R Z5729 u32 32) u96 96),Z1318,Z1318⟩,⟨Z2378,Z6699,Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z7447 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4976,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5872,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z6835 u68 68) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7665 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z149,Z3738,Z149,Z149⟩,⟨(R u82 (R Z911 u81 81) 82),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨(R u104 Z2006 104),(R Z6163 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z7031 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3886,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1174 87),(R (R (R Z5533 u32 32) u96 96) u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2300,(R (R Z6535 u98 98) u99 99),Z2300,Z2300⟩,⟨(R u108 Z3116 108),(R Z7167 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4838 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1367,(R (R Z5747 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6728 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7579 u94 94) u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R Z5025 u102 102),Z693,Z693⟩,⟨(R Z1522 u32 32),(R (R Z5987 u68 68) u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2706 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3769,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u87 Z962 87),(R Z5296 u106 106),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2096,(R Z6288 u118 118),Z2096,Z2096⟩,⟨Z2988,(R Z7079 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4377 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1260,Z5573,Z1260,Z1260⟩,⟨Z2341,(R Z6572 u99 99),Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z7345 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4877,Z562,Z562⟩,⟨Z1403,(R Z5803 u102 102),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R (R Z6768 u68 68) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5077 u32 32) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1737,(R Z6025 u68 68),Z1737,Z1737⟩,⟨Z2768,Z6900,Z2768,Z2768⟩,⟨Z3593,(R (R Z7731 u94 94) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7768 u98 98) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R Z5172 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z6087,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6974,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1048,(R (R Z5367 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2146,(R Z6452 u94 94),Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z7117,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z462,(R (R Z4549 u32 32) u96 96),Z462,Z462⟩,⟨Z1294,Z5701,Z1294,Z1294⟩,⟨Z2362,Z6659,Z2362,Z2362⟩,⟨(R (R Z3227 u94 94) u118 118),Z7422,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z618,Z4933,Z618,Z618⟩,⟨Z1447,(R Z5842 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R Z6816 u68 68) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7646 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z7837 u116 116),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5228 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,(R Z6131 u98 98),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z6995 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3873,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1085,(R Z5402 u106 106),Z1085,Z1085⟩,⟨(R Z2241 u99 99),(R (R Z6496 u94 94) u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3086,(R Z7139 u99 99),Z3086,Z3086⟩⟩,⟨⟨Z491,(R (R Z4773 u32 32) u96 96),Z491,Z491⟩,⟨(R u82 Z1328 82),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6704 u116 116) u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z7452 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R (R Z4991 u32 32) u96 96),Z671,Z671⟩,⟨(R Z1499 u95 95),Z5922,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2654,(R (R Z6840 u68 68) u98 98),Z2654,Z2654⟩,⟨Z3503,Z7677,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3745,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 (R Z915 u81 81) 82),(R (R Z5263 u32 32) u96 96),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6244,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2968,(R Z7035 u116 116),Z2968,Z2968⟩⟩,⟨⟨Z354,(R (R Z4008 u32 32) u96 96),Z354,Z354⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5537 u32 32) u96 96),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2313,(R Z6547 u98 98),Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R Z7171 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1376,(R (R Z5751 u32 32) u96 96),Z1376,Z1376⟩,⟨(R Z2477 u44 44),(R Z6733 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,(R Z5039 u106 106),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5995 u68 68) u99 99),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3560,(R Z7708 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z975 24),Z5312,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2108,(R Z6340 u116 116),Z2108,Z2108⟩,⟨Z2992,(R Z7096 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4428 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1267,(R (R Z5604 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2345,(R Z6588 u99 99),Z2345,Z2345⟩,⟨Z3184,(R Z7354 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z576,Z4891,Z576,Z576⟩,⟨Z1410,(R Z5810 u102 102),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6775 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7627 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5116 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),Z6032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2774,Z6928,Z2774,Z2774⟩,⟨Z3602,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R Z7746 u98 98) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1874,Z6056,Z1874,Z1874⟩,⟨Z2779,(R Z6936 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z238 65),Z3800,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z980,(R Z5343 u102 102),Z980,Z980⟩,⟨Z2128,(R Z6408 u94 94),Z2128,Z2128⟩,⟨Z3006,(R Z7104 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4524 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,(R Z5623 u102 102),Z1277,Z1277⟩,⟨Z2351,(R Z6599 u99 99),Z2351,Z2351⟩,⟨Z3195,(R Z7374 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z589 u44 44),Z4907,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1428,(R Z5816 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2530 113),(R (R Z6782 u68 68) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z7632 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R Z7792 u99 99) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z5179,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z6096 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6981,Z2859,Z2859⟩⟩,⟨⟨Z273,Z3847,Z273,Z273⟩,⟨Z1058,(R (R Z5372 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z2157 u44 44),Z6463,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7124 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z474,Z4633,Z474,Z474⟩,⟨Z1304,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1304,Z1304⟩,⟨Z2367,(R Z6668 u118 118),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R Z7434 u94 94) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z643,(R Z4945 u106 106),Z643,Z643⟩,⟨Z1466,(R Z5851 u106 106),Z1466,Z1466⟩,⟨(R u49 Z2595 49),(R Z6823 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z7656 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R Z7849 u116 116) u118 118),(R u1 Z100 1)⟩,⟨(R u82 Z903 82),Z5243,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1950 u40 40),Z6140,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7007 u99 99) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3879,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1096,Z5413,Z1096,Z1096⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6519 u94 94),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3097 u44 44),(R Z7149 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z506,Z4780,Z506,Z506⟩,⟨Z1341,(R (R Z5740 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6715 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7487 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R (R Z5006 u32 32) u96 96),Z683,Z683⟩,⟨Z1509,(R Z5956 u68 68),Z1509,Z1509⟩,⟨Z2669,(R (R Z6847 u68 68) u98 98),Z2669,Z2669⟩,⟨Z3522,(R Z7686 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z194,Z194⟩,⟨(R Z943 u23 23),(R (R Z5278 u102 102) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6260 u99 99),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2979,Z7069,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4148 u32 32) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1201 24),(R (R Z5552 u102 102) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2326,(R (R Z6559 u98 98) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7329 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4857 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1392 u95 95),(R Z5792 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u104 Z2494 104),(R Z6742 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3317,(R Z7593 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z710,(R (R Z5062 u32 32) u96 96),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6890 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R (R Z7720 u94 94) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R (R Z7757 u98 98) u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z743 79),(R (R Z5147 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,(R Z6063 u98 98),Z1887,Z1887⟩,⟨(R u63 Z2814 63),(R Z6961 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z256,Z3814,Z256,Z256⟩,⟨Z990,(R Z5354 u102 102),Z990,Z990⟩,⟨(R Z2134 u106 106),Z6428,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3014 u106 106),(R Z7108 u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4532 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1285 u81 81),(R (R (R Z5656 u32 32) u96 96) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2355,(R Z6617 u116 116),Z2355,Z2355⟩,⟨Z3200,(R Z7393 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z595 108),Z4918,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1436,Z5823,Z1436,Z1436⟩,⟨(R u113 Z2535 113),(R Z6792 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z7637 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7804,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R (R Z5197 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1930,Z6119,Z1930,Z1930⟩,⟨(R u24 Z2872 24),(R Z6986 u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z284,Z3858,Z284,Z284⟩,⟨Z1069,(R Z5387 u102 102),Z1069,Z1069⟩,⟨Z2204,Z6480,Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,(R (R Z4740 u32 32) u96 96),Z481,Z481⟩,⟨(R Z1314 u18 18),(R (R (R Z5724 u32 32) u96 96) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2372,(R Z6692 u116 116),Z2372,Z2372⟩,⟨(R u63 Z3241 63),(R Z7443 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4970 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,Z5865,Z1471,Z1471⟩,⟨(R u49 Z2606 49),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z907 82),Z5254,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1998 u40 40),Z6156,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R Z7014 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3883,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1167 87),(R (R Z5510 u32 32) u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6527 u94 94) u118 118),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7160 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4790 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1363,(R (R Z5744 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6721 u68 68) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7575 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R Z5010 u32 32) u96 96),Z690,Z690⟩,⟨Z1519,(R Z5972 u68 68),Z1519,Z1519⟩,⟨(R Z2673 u36 36),(R Z6870 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3545,(R (R Z7691 u94 94) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z951,(R Z5292 u106 106),Z951,Z951⟩,⟨Z2084,Z6280,Z2084,Z2084⟩,⟨Z2984,Z7074,Z2984,Z2984⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4271 u32 32) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1235,(R Z5559 u106 106),Z1235,Z1235⟩,⟨Z2330,(R Z6567 u98 98),Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z7340 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4873 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1397,(R (R Z5800 u102 102) u106 106),Z1397,Z1397⟩,⟨(R u49 Z2510 49),(R Z6747 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z7603 u99 99) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z719,Z5069,Z719,Z719⟩,⟨(R Z1734 u36 36),(R (R Z6020 u68 68) u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2761,Z6897,Z2761,Z2761⟩,⟨Z3579,(R (R Z7728 u94 94) u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7765 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z5162 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z6071,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R Z6971 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,Z3823,Z263,Z263⟩,⟨(R Z1044 u23 23),(R (R (R Z5364 u32 32) u96 96) u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2143,(R Z6443 u118 118),Z2143,Z2143⟩,⟨Z3018,Z7114,Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4545 u32 32) u96 96),Z455,Z455⟩,⟨Z1289,(R (R Z5662 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2359,(R Z6624 u118 118),Z2359,Z2359⟩,⟨Z3215,(R Z7413 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4926 u32 32) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1443 u96 96),(R Z5838 u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2542 49),(R Z6812 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7642 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R Z7815 u116 116) u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z791 79),Z5207,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1934,(R Z6125 u94 94),Z1934,Z1934⟩,⟨Z2912,(R Z6991 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨(R u24 Z1079 24),(R Z5398 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2218 108),(R Z6488 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3073,(R (R Z7134 u98 98) u116 116),Z3073,Z3073⟩⟩,⟨⟨Z485,Z4764,Z485,Z485⟩,⟨(R u82 Z1322 82),(R (R Z5730 u32 32) u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2384,Z6700,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7449 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4978,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5874 u68 68),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7666,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3739,Z152,Z152⟩,⟨(R u82 (R Z912 u81 81) 82),(R (R Z5260 u32 32) u96 96),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨(R u104 Z2007 104),(R Z6164 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,(R Z7032 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z3987,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5534 u32 32) u96 96),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2302,(R (R Z6536 u98 98) u99 99),Z2302,Z2302⟩,⟨(R Z3119 u116 116),(R Z7168 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4840 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1369,(R (R Z5748 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2454,(R (R Z6729 u68 68) u118 118),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z7582 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z5029 u106 106),Z694,Z694⟩,⟨(R Z1523 u32 32),(R (R Z5988 u68 68) u94 94),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2707 49),(R (R Z6879 u68 68) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R (R Z7696 u94 94) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z963,(R Z5297 u106 106),Z963,Z963⟩,⟨Z2104,Z6292,Z2104,Z2104⟩,⟨Z2989,(R Z7080 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4379 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1262,(R (R Z5587 u32 32) u96 96),Z1262,Z1262⟩,⟨Z2342,(R Z6579 u99 99),Z2342,Z2342⟩,⟨Z3175,(R Z7349 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z565,(R Z4886 u106 106),Z565,Z565⟩,⟨Z1404,(R Z5804 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2516 49),(R (R Z6769 u68 68) u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3326,(R Z7620 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5104 u32 32) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1782,(R Z6027 u68 68),Z1782,Z1782⟩,⟨Z2769,Z6920,Z2769,Z2769⟩,⟨Z3595,(R (R Z7732 u94 94) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R (R Z7773 u99 99) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z5173 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z6088,Z1912,Z1912⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6976,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R u87 Z1051 87),(R (R Z5368 u32 32) u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2153,(R Z6455 u98 98),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R Z7118 u94 94) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z463,(R (R Z4551 u32 32) u96 96),Z463,Z463⟩,⟨Z1295,Z5704,Z1295,Z1295⟩,⟨Z2363,Z6660,Z2363,Z2363⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7423 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4934,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R Z5843 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z6817 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7648 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7838 u118 118),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5234,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R Z6132 u98 98),Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R Z6997 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3874,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1086,Z5404,Z1086,Z1086⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6499 u94 94) u99 99),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7143 u99 99) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z496,(R Z4775 u102 102),Z496,Z496⟩,⟨(R u82 Z1329 82),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2397 u106 106),(R Z6708 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7466 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,(R Z4995 u106 106),Z677,Z677⟩,⟨Z1505,Z5930,Z1505,Z1505⟩,⟨Z2656,(R (R Z6842 u68 68) u98 98),Z2656,Z2656⟩,⟨Z3505,(R Z7682 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3746,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z917,(R (R Z5264 u32 32) u96 96),Z917,Z917⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6248,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2971,(R Z7036 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4080 u32 32) u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5538 u32 32) u96 96),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2314,(R Z6548 u98 98),Z2314,Z2314⟩,⟨(R u63 Z3128 63),(R Z7172 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4853 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1382,(R (R Z5752 u32 32) u96 96),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R Z6736 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7587 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,(R Z5041 u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5996 u68 68) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6883 u68 68) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,(R (R Z7709 u94 94) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z976 24),(R (R Z5329 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2109,(R Z6343 u118 118),Z2109,Z2109⟩,⟨Z2995,(R Z7097 u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4472 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1268,(R (R Z5605 u32 32) u96 96),Z1268,Z1268⟩,⟨Z2347,(R (R Z6591 u99 99) u116 116),Z2347,Z2347⟩,⟨Z3188,(R Z7356 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z579,Z4894,Z579,Z579⟩,⟨Z1414,(R Z5811 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R Z7628 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5127 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),Z6043,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2775,(R Z6929 u116 116),Z2775,Z2775⟩,⟨Z3603,(R (R (R Z7739 u98 98) u99 99) u118 118),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34239 ok34239)
