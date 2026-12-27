import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s22658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891933365026870) (lf 57349) (lf 57349)) (node (lf 10847144912192706764834) (lf 981879282807242796) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 64327403610133) (lf 1099000918718709842) (lf 64327403610133) (lf 64327403610133)) (lf 16846315739)) (node (node (lf 756688309946753158) (lf 7084324422609508073488) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15973269646) (lf 15033172052) (lf 15973269646) (lf 15973269646)) (node (lf 12839366271999406669852) (lf 1044916484390027284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3285391)) (node (node (lf 10182981044251920580612) (lf 105563317338136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 1004411578487455764) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911015) (lf 7248314404) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 8855211866882985787432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511682) (lf 14965833784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846332147) (lf 127550597431352) (lf 16846332147) (lf 16846332147)) (lf 3506553))) (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 102266795671606) (lf 7046766631) (lf 7046766631)) (node (lf 9076798002144061571222) (lf 1099005867393450088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067245757)) (node (node (lf 1187973) (lf 119856431841296) (lf 1187973) (lf 1187973)) (node (lf 12550856883) (lf 8043744299713359953998) (lf 12550856883) (lf 12550856883)) (node (lf 17248821465) (lf 7748479269057321205780) (lf 17248821465) (lf 17248821465)) (lf 3375389)) (node (node (lf 12282175639) (lf 9150593950447406153752) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 103360468844580) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621465828) (lf 118754504278052) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195219)) (node (node (lf 86441664369572614215221262) (lf 8043645199630836695080) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 891816086688284732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549875) (lf 118753161986116) (lf 16980549875) (lf 16980549875)) (lf 117658683621443))) (node (node (node (lf 1105927) (lf 119859854393428) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 123157785346106) (lf 127554691580040) (lf 127554691580040)) (node (lf 12691900407449987498008) (lf 1044909887320260616) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2056439)) (node (node (lf 1171595) (lf 9150666003643397701648) (lf 1171595) (lf 1171595)) (node (lf 16376103060) (lf 127558314950719) (lf 16376103060) (lf 16376103060)) (node (lf 1990887) (lf 972868784883023908) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 84122774184073) (lf 9150359765465805717532) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 14966161444) (lf 12953559197) (lf 12953559197)) (node (lf 110016824881924623630630956) (lf 846770195682263082) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277149)) (node (node (lf 6509830173) (lf 9298140890235679752232) (lf 6509830173) (lf 6509830173)) (node (lf 16175079569) (lf 6376095812) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 1098987168514932806) (lf 16577650871) (lf 16577650871)) (lf 1080971123154092056))) (node (node (node (lf 22541666230281) (lf 1117024662070427760) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009387) (lf 138551351017536) (lf 4094009387) (lf 4094009387)) (node (lf 138003407855771) (lf 972852292208853000) (lf 138003407855771) (lf 138003407855771)) (lf 8657969217)) (node (node (lf 5570453523) (lf 6715389545532692463640) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 1004418174752014344) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693605) (lf 127550328602660) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 6107144219) (lf 8265069172313467502620) (lf 6107144219) (lf 6107144219)) (node (lf 17181450428) (lf 1098969576328912934) (lf 17181450428) (lf 17181450428)) (node (lf 1974385) (lf 108856349327416) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 15101075617) (lf 7600923344060025405484) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 108858899685446) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905641238745) (lf 1116999921246863400)))) (node (node (node (node (lf 155655) (lf 927848738104918074) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 1135001672419541036) (lf 11342766215) (lf 11342766215)) (node (lf 64327135043605) (lf 1044957723592818776) (lf 64327135043605) (lf 64327135043605)) (lf 16846119099)) (node (node (lf 1171595) (lf 8855211853688846254096) (lf 1171595) (lf 1171595)) (node (lf 7583670313) (lf 119861129461846) (lf 7583670313) (lf 7583670313)) (node (lf 778327) (lf 7969741118750436147220) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 10268876947) (lf 117657945423896) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 1004421474092253204) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 108858899480612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 14965882936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 103361341325372) (lf 16577880243) (lf 16577880243)) (lf 3375485))) (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 12214501430) (lf 7046766629) (lf 7046766629)) (node (lf 53332287348821) (lf 666607516205088776) (lf 53332287348821) (lf 53332287348821)) (lf 1153060609606975676)) (node (node (lf 11611119749) (lf 138548129792016) (lf 11611119749) (lf 11611119749)) (node (lf 16308986035) (lf 1117012562409111636) (lf 16308986035) (lf 16308986035)) (node (lf 876645) (lf 81370035027988) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 12282159239) (lf 7084306414808068325404) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 122608834625572) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465768) (lf 134148203970596) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359063)) (node (node (lf 1826977) (lf 11274977320) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 1004421476776607804) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 115454895603780) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 138551552344148) (lf 4765048839) (lf 4765048839)) (node (lf 10994736873683535806474) (lf 8265069188806141919290) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 136904298930329) (lf 8560036922513145774088) (lf 136904298930329) (lf 136904298930329)) (lf 2023647)) (node (node (lf 1695887) (lf 702645110390882328) (lf 1695887) (lf 1695887)) (node (lf 93696104730989123407855638) (lf 747672311309844488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 846770192460890148) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 119307817394325) (lf 9297978754052024352796) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472861) (lf 122606687027238) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314358828) (lf 972870984175124522) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440993)) (node (node (lf 4362346513) (lf 9298275998224501112872) (lf 4362346513) (lf 4362346513)) (node (lf 63227757764691) (lf 7248535620) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306077785) (lf 1098993765584699474) (lf 66528306077785) (lf 66528306077785)) (lf 10940022812))) (node (node (node (lf 9740061028098951421956) (lf 7084234350616960499728) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4094009381) (lf 1116998268757901376) (lf 4094009381) (lf 4094009381)) (node (lf 137453853434010) (lf 9002956938666584981512) (lf 137453853434010) (lf 137453853434010)) (lf 17249050849)) (node (node (lf 14161191059) (lf 7600833261072361553944) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 1044909887320743944) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 891816085010481188) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 12550643867) (lf 1134992876326518812) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 1098971775352168490) (lf 565315) (lf 565315)) (node (lf 7584194665) (lf 134148203774008) (lf 7584194665) (lf 7584194665)) (lf 3285391)) (node (node (lf 352291) (lf 9150449846254446313516) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 118753631862858) (lf 48933972369429) (lf 48933972369429)) (lf 1153058410315284696) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 1008913531397734458) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 9150566939844758159404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103367511432038939215052822) (lf 127550328922204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329366109)) (node (node (lf 10537279627) (lf 102264245534736) (lf 10537279627) (lf 10537279627)) (node (lf 4362412049) (lf 123159932829786) (lf 4362412049) (lf 4362412049)) (node (lf 1827031) (lf 81368826970132) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 10268876933) (lf 136349643374616) (lf 10268876933) (lf 10268876933)) (node (lf 1126003273486450842) (lf 81371108990996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13282196222757368004648) (lf 7248363556) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195211)) (node (node (lf 12684861589) (lf 7084387486198430908456) (lf 12684861589) (lf 12684861589)) (node (lf 963883583311200390) (lf 122610042732600) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 945859283089244220) (lf 2007157) (lf 2007157)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 963883580894396494) (lf 2483101701) (lf 2483101701)) (node (lf 3825541129) (lf 138550679928886) (lf 3825541129) (lf 3825541129)) (node (lf 53332287348761) (lf 747672307484622856) (lf 53332287348761) (lf 53332287348761)) (lf 1056863)) (node (node (lf 774704907479498884) (lf 1080943082922999824) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 12685041813) (lf 1117024657037197396) (lf 12685041813) (lf 12685041813)) (node (lf 942187) (lf 945837291782946836) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 31337759285257) (lf 8264898035527627112476) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 122609640030244) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 1044926379994841126) (lf 7315742763) (lf 7315742763)) (lf 3211609)) (node (node (lf 1237135) (lf 131952670539816) (lf 1237135) (lf 1237135)) (node (lf 1974479) (lf 1099000917242314812) (lf 1974479) (lf 1974479)) (node (lf 7986667575) (lf 1044953867785797700) (lf 7986667575) (lf 7986667575)) (lf 878304192119652376))) (node (node (node (lf 13355786375) (lf 1080981571400237142) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 9150666026733141884986) (lf 15772000427) (lf 15772000427)) (node (lf 136354006220952) (lf 74771354550280) (lf 136354006220952) (lf 136354006220952)) (lf 8658067577)) (node (node (lf 9731956873) (lf 6862945483724127797272) (lf 9731956873) (lf 9731956873)) (node (lf 100617260679318) (lf 74773166489608) (lf 100617260679318) (lf 100617260679318)) (node (lf 8929278100447367282850) (lf 93465736462372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 7969714099905612644488) (lf 864776895999770652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9298023808194401632412) (lf 91265841053734) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449927759) (lf 972875381952938034) (lf 7449927759) (lf 7449927759)) (lf 3539297)) (node (node (lf 10805813393) (lf 7600878308063751618604) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 108858027098182) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 113643749955258445950943320) (lf 981891931620196380))) (node (node (node (lf 84122371432581) (lf 85771570872336) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992683) (lf 9150593972437638709312) (lf 12684992683) (lf 12684992683)) (node (lf 68725718605909) (lf 1044909887589253128) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 14161240211) (lf 8855211858086892765208) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242289688) (lf 81370236092436) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7047274535) (lf 103361341259812) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 12550627467) (lf 9298167905236374257692) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1004411580500721714) (lf 1630403) (lf 1630403)) (node (lf 17248952553) (lf 972892974139195448) (lf 17248952553) (lf 17248952553)) (lf 3178869)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 7248535626) (lf 64327135158341) (lf 64327135158341)) (lf 2056315) (lf 1080971124496269356)))) (node (node (node (node (lf 1138823) (lf 963875884313002048) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9298167914032467279916) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211661586583) (lf 134148203970623) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419804)) (node (node (lf 1286283) (lf 9150449830861283524624) (lf 1286283) (lf 1286283)) (node (lf 1369129474045837328) (lf 136355548954736) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 12986944728738600517664) (lf 1044916484390191124) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293461)) (node (node (lf 5838675991) (lf 1116976278525345816) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 122606686879780) (lf 35738222026797) (lf 35738222026797)) (node (lf 136905372803301) (lf 115455969345572) (lf 136905372803301) (lf 136905372803301)) (lf 3342667)) (node (node (lf 778273) (lf 9297996775047603634216) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 127558314950712) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 112434676557187077582389332) (lf 1044938474891575356) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1080977173353726030) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 1135007169977679926) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526426865689) (lf 74771354386440) (lf 66526426865689) (lf 66526426865689)) (lf 2105595)) (node (node (lf 5301723143) (lf 9150548910053085855760) (lf 5301723143) (lf 5301723143)) (node (lf 12617924756) (lf 8855446081551400173658) (lf 12617924756) (lf 12617924756)) (node (lf 1990885) (lf 9002983966861419020308) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 48932092846089) (lf 6715389547731715719196) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399599773) (lf 14966030372) (lf 103916399599773) (lf 103916399599773)) (node (lf 137454927306922) (lf 972868784883269670) (lf 137454927306922) (lf 137454927306922)) (lf 3440987)) (node (node (lf 1318945) (lf 1080956277062533160) (lf 1318945) (lf 1318945)) (node (lf 16174932113) (lf 115455096930372) (lf 16174932113) (lf 16174932113)) (node (lf 16712130743) (lf 134148203970628) (lf 16712130743) (lf 16712130743)) (lf 107212584943640))) (node (node (node (lf 13355901063) (lf 1135026965952036954) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 119859653066816) (lf 15771984011) (lf 15771984011)) (node (lf 67626072694859) (lf 74774038904840) (lf 67626072694859) (lf 67626072694859)) (lf 8658034801)) (node (node (lf 1319057) (lf 8264898033328603856920) (lf 1319057) (lf 1319057)) (node (lf 35737953558569) (lf 1004411577682149384) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258181) (lf 4563861540) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 972865490711117960) (lf 123155772080156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 122606687322150) (lf 1581121) (lf 1581121)) (node (lf 1974511) (lf 103358656905272) (lf 1974511) (lf 1974511)) (lf 3178857)) (node (node (lf 12953329817) (lf 9150404810258172526636) (lf 12953329817) (lf 12953329817)) (node (lf 1089990970954113218) (lf 1004421477447696454) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905775554777) (lf 11275624488))) (node (node (node (lf 6198790635083801870468) (lf 8855193839290336739344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419471) (lf 117661569302606) (lf 16040419471) (lf 16040419471)) (node (lf 53332555767837) (lf 81368424153108) (lf 53332555767837) (lf 53332555767837)) (lf 3162371)) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 81370236256276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577798375) (lf 115454224400420) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 1286173) (lf 7084324435803647606824) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1044957721042681906) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 1044953867785797688) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 10773348921001831055364) (lf 136350985551916) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672078421) (lf 115455097012306) (lf 64327672078421) (lf 64327672078421)) (lf 16980599027) (lf 13087719478))))) (node (node (node (node (node (lf 90117) (lf 1008913531129298998) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1008900880974118956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 64327672045637) (lf 118753631895640) (lf 64327672045637) (lf 64327672045637)) (lf 16846315707)) (node (node (lf 756688309946753156) (lf 94567664025616) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130853293572238) (lf 16107044948) (lf 130853293572238) (lf 130853293572238)) (node (lf 1826911) (lf 81371108507668) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 8265006119719660945432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 81370236403732) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781959) (lf 134148203773988) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 10478164998020239958042) (lf 9150359772062875484200) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027664488512300269574) (lf 108858027065400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443662547) (lf 945859281344299068) (lf 16443662547) (lf 16443662547)) (lf 3539321))) (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061472918) (lf 134148204101727) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224719037)) (node (node (lf 11611119761) (lf 123154966773776) (lf 11611119761) (lf 11611119761)) (node (lf 12282388627) (lf 8265123242996786741326) (lf 12282388627) (lf 12282388627)) (node (lf 15101272225) (lf 846758101054357524) (lf 15101272225) (lf 15101272225)) (lf 3391773)) (node (node (lf 14429659287) (lf 9298239960631389061144) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 6375899172) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 1098997064119549988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227987)) (node (node (lf 1319067) (lf 8855301938875533361192) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 103360468959292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582645) (lf 6174621764) (lf 16980582645) (lf 16980582645)) (lf 878285499884830736))) (node (node (node (lf 2617319431) (lf 123158389325908) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 131953878499386) (lf 127554691580040) (lf 127554691580040)) (node (lf 136904298930391) (lf 74774038741000) (lf 136904298930391) (lf 136904298930391)) (lf 2056431)) (node (node (lf 13892706443) (lf 9298239956233342550032) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 666607518017028104) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 1044926379994693668) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 119307280507029) (lf 9297933718055750565916) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980123837) (lf 134148203995172) (lf 16980123837) (lf 16980123837)) (node (lf 13429734148749317144620) (lf 972870983906525226) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163)) (node (node (lf 2214797329) (lf 8855446054063609479208) (lf 2214797329) (lf 2214797329)) (node (lf 131956429406352) (lf 14966030404) (lf 131956429406352) (lf 131956429406352)) (node (lf 9150697582724241866934) (lf 134148203970634) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116999920173121560))) (node (node (node (lf 79790579942186610048679940) (lf 1135039060579942512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 981890277923520576) (lf 7315234859) (lf 7315234859)) (node (lf 137453853434066) (lf 74772965261320) (lf 137453853434066) (lf 137453853434066)) (lf 8657838145)) (node (node (lf 10134659219) (lf 6862963498122637312024) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 972852292678778888) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 7248216100) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 6107389979) (lf 981870486714220572) (lf 6107389979) (lf 6107389979)) (node (lf 140750441906336) (lf 1099000915765919782) (lf 140750441906336) (lf 140750441906336)) (node (lf 62129856946281) (lf 115454224400440) (lf 62129856946281) (lf 62129856946281)) (lf 3244397)) (node (node (lf 8265006124671490523280) (lf 864785692092792876) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 51133264076883) (lf 122608834936902) (lf 51133264076883) (lf 51133264076883)) (lf 141303956185305) (lf 1135014319756378152)))) (node (node (node (node (lf 155659) (lf 963872585778118714) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 8265105209906579554348) (lf 15503532199) (lf 15503532199)) (node (lf 1761367) (lf 118754504335448) (lf 1761367) (lf 1761367)) (lf 9298289549712696230074)) (node (node (lf 1269899) (lf 9150359758868735950864) (lf 1269899) (lf 1269899)) (node (lf 4362444817) (lf 123159664394326) (lf 4362444817) (lf 4362444817)) (node (lf 778319) (lf 765693307761541140) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 10537312403) (lf 119856968712216) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 81370236551188) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 1098987168514752548) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 12684861595) (lf 7896026211044618059816) (lf 12684861595) (lf 12684861595)) (node (lf 118211393151111) (lf 115455096930360) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 891816087560699964) (lf 16846315731) (lf 16846315731)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 16644595832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 123157516910646) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526426882133) (lf 7748299118475156291592) (lf 66526426882133) (lf 66526426882133)) (lf 140754468946108)) (node (node (lf 1286277) (lf 963849490866536464) (lf 1286277) (lf 1286277)) (node (lf 16308920467) (lf 1135026961187029076) (lf 16308920467) (lf 16308920467)) (node (lf 942181) (lf 81371108769812) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 14429642887) (lf 92369446043676) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 6375948324) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621449384) (lf 127550597431332) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408215)) (node (node (lf 1269911) (lf 117659019165736) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 103361341546556) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 115455969345604) (lf 2023543) (lf 2023543)) (lf 107212048072720))) (node (node (node (lf 9597689991) (lf 981902379597906006) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1008908577555513402) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136354476007638) (lf 747672312182259720) (lf 136354476007638) (lf 136354476007638)) (lf 1958111)) (node (node (lf 1187857) (lf 8855139800492854706200) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1004393985495842824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 93463052107812) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 119307280490633) (lf 102265050841116) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 91265841004582) (lf 12684992669) (lf 12684992669)) (node (lf 1957999) (lf 8560262121186212380714) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 6509830161) (lf 6863008545114027376684) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222141603906) (lf 14966161476) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 118754504310872) (lf 66528306077753) (lf 66528306077753)) (lf 13087506460))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315234853) (lf 1135012667535818816) (lf 7315234853) (lf 7315234853)) (node (lf 53332555817045) (lf 8560262102494514708488) (lf 53332555817045) (lf 53332555817045)) (lf 17249050817)) (node (node (lf 12013723795) (lf 7895981166252251250712) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 74774039224328) (lf 66524279021593) (lf 66524279021593)) (node (lf 16376463589) (lf 972880879511109668) (lf 16376463589) (lf 16376463589)) (lf 3350935)) (node (node (lf 14698127515) (lf 8265123215508996046876) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1004406082942500914) (lf 581699) (lf 581699)) (node (lf 8657969261) (lf 972886377069330488) (lf 8657969261) (lf 8657969261)) (lf 3408241)) (node (node (lf 417827) (lf 9298023798844391161900) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 6376095818) (lf 51132995625029) (lf 51132995625029)) (lf 1121531563521933528) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 1080971125435793466) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9298140892434703007788) (lf 1384489) (lf 1384489)) (node (lf 119311441748167) (lf 127558314950748) (lf 119311441748167) (lf 119311441748167)) (lf 68727329366077)) (node (node (lf 11611021451) (lf 8855274904083629555728) (lf 11611021451) (lf 11611021451)) (node (lf 7583834153) (lf 131956428636256) (lf 7583834153) (lf 7583834153)) (node (lf 1827023) (lf 945837291111645204) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 10537312389) (lf 138548666662936) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486385306) (lf 122605479493652) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136905372803303) (lf 134148203823140) (lf 136905372803303) (lf 136905372803303)) (lf 3244363)) (node (node (lf 846764701413228692) (lf 102265856147496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035941177349128326) (lf 6376095800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867123) (lf 972880880853516348) (lf 68727597867123) (lf 68727597867123)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 963883583041880142) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 981884780365381686) (lf 7046897705) (lf 7046897705)) (node (lf 66526426882073) (lf 765686706262540296) (lf 66526426882073) (lf 66526426882073)) (lf 1007735)) (node (node (lf 1171471) (lf 1116971880478834704) (lf 1171471) (lf 1171471)) (node (lf 16443220147) (lf 8265123247394833252438) (lf 16443220147) (lf 16443220147)) (node (lf 106994141370981130044981282) (lf 9002956945263654748180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 48929945329673) (lf 8855193845887406506012) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 118753631862820) (lf 12685107373) (lf 12685107373)) (node (lf 7181262891) (lf 91266713321510) (lf 7181262891) (lf 7181262891)) (lf 3277145)) (node (node (lf 1826967) (lf 136350717116456) (lf 1826967) (lf 1826967)) (node (lf 1695889) (lf 108858027065412) (lf 1695889) (lf 1695889)) (node (lf 16712130803) (lf 118754504278084) (lf 16712130803) (lf 16712130803)) (lf 878307490654584856))) (node (node (node (lf 11208351879) (lf 1117010368419266646) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 113262583201856) (lf 129205167038635) (lf 129205167038635)) (node (lf 1117015867454570648) (lf 972852292208754696) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8658067569)) (node (node (lf 1187983) (lf 7084306412609045069848) (lf 1187983) (lf 1187983)) (node (lf 135252212596902) (lf 74773166587912) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876069) (lf 97861098684452) (lf 1876069) (lf 1876069)) (lf 3195187)) (node (node (lf 972865490711134356) (lf 8043645193033766928412) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 532543) (lf 1004418176765280294) (lf 532543) (lf 532543)) (node (lf 16175194347) (lf 972875381953036338) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 12953329821) (lf 819749695819005996) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222074355730) (lf 945864779774967878) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 113643749955258445950812216) (lf 1008913529384468508))) (node (node (node (lf 92918464454789) (lf 6346436645261274316816) (lf 92918464454789) (lf 92918464454789)) (node (lf 12617883818) (lf 9298167925027583557696) (lf 12617883818) (lf 12617883818)) (node (lf 51133398294557) (lf 765693303332306964) (lf 51133398294557) (lf 51133398294557)) (lf 17248952545)) (node (node (lf 14161436819) (lf 9150359763266782461976) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 122605478903828) (lf 1531963) (lf 1531963)) (node (lf 7986798663) (lf 1098981670956531748) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 14698111115) (lf 9150666010240467468316) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1004418177570586674) (lf 1728707) (lf 1728707)) (node (lf 140753663541480) (lf 115454895603768) (lf 140753663541480) (lf 140753663541480)) (lf 3277173)) (node (node (lf 10773096719422698307588) (lf 119858310889516) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734814781461) (lf 14966161482) (lf 46734814781461) (lf 46734814781461)) (lf 8389615707) (lf 878304194132918326)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 9150666019036560490540) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804116164759) (lf 134148203995228) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 1417355) (lf 9298023783451228373008) (lf 1417355) (lf 1417355)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 106390194929471084095537184) (lf 81371108671508) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326229)) (node (node (lf 5838921751) (lf 8265105198911463276568) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 122607492284452) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789388457) (lf 1098993765584617508) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 221207) (lf 105564391079976) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 7248535608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724918087124272316500) (lf 1098981670956924988) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506559))) (node (node (node (lf 1122437) (lf 1135020368882270286) (lf 1122437) (lf 1122437)) (node (lf 11342758024) (lf 8855446061760190873654) (lf 11342758024) (lf 11342758024)) (node (lf 66526963769369) (lf 945830694041714696) (lf 66526963769369) (lf 66526963769369)) (lf 2105591)) (node (node (lf 9731956875) (lf 9298140877041540218896) (lf 9731956875) (lf 9731956875)) (node (lf 16376103090) (lf 9298167939321234718810) (lf 16376103090) (lf 16376103090)) (node (lf 1876163) (lf 1098959680724238356) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 84628054252200188107210772) (lf 7084324429206577840156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021037) (lf 127550328922148) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930667) (lf 7969939287029645459494) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)) (node (node (lf 2214830105) (lf 1116985074618368040) (lf 2214830105) (lf 2214830105)) (node (lf 1974497) (lf 122609640030276) (lf 1974497) (lf 1974497)) (node (lf 16577880279) (lf 127550597431364) (lf 16577880279) (lf 16577880279)) (lf 963859940656201752))) (node (node (node (lf 13356032135) (lf 1080987068958376032) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 123158187999296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033349713947) (lf 7969840191345168711688) (lf 50033349713947) (lf 50033349713947)) (lf 8658034785)) (node (node (lf 1204243) (lf 8855193843688383250456) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 74773166637064) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 108856349229092) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 4362575929) (lf 1044926379995160614) (lf 4362575929) (lf 4362575929)) (node (lf 1958123) (lf 891816085010481208) (lf 1958123) (lf 1958123)) (lf 3211625)) (node (node (lf 15100813465) (lf 9297978762848117375020) (lf 15100813465) (lf 15100813465)) (node (lf 981902380672499858) (lf 108858027245638) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905775456473) (lf 13087604776))) (node (node (node (lf 684626317392527492) (lf 9150341744470226436112) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11409866894) (lf 131955220676686) (lf 11409866894) (lf 11409866894)) (node (lf 68725987057693) (lf 945837291111481364) (lf 68725987057693) (lf 68725987057693)) (lf 3187075)) (node (node (lf 10182728842672787832836) (lf 9150404799263056248856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 81370236354580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 118753161936932) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 51129237069845) (lf 94569274638376) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 122607492759602) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 118754504278072) (lf 8255332403) (lf 8255332403)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 138550008840236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076821) (lf 1044950569250971730) (lf 51133264076821) (lf 51133264076821)) (lf 16980599019) (lf 927848737836482614))))) (node (node (node (node (node (lf 155653) (lf 12483584058) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1080958476085788716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995510293) (lf 122610042765400) (lf 51132995510293) (lf 51132995510293)) (lf 16846250203)) (node (node (lf 2885804043) (lf 774698306382430224) (lf 2885804043) (lf 2885804043)) (node (lf 4362444841) (lf 16643981396) (lf 4362444841) (lf 4362444841)) (node (lf 794719) (lf 1098959680723779604) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 10182981046451145187332) (lf 9150449835259330035736) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399583387) (lf 945837291984273428) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 972886377069330468) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 10478164998020038606868) (lf 9297933724652820332584) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736546106338197510) (lf 122608834625592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 972880879511175228) (lf 16443662515) (lf 16443662515)) (lf 3187075))) (node (node (node (lf 1597579) (lf 14631329882) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 8855301946572114755638) (lf 3825541157) (lf 3825541157)) (node (lf 9076798001593970114710) (lf 666607514057605128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754468946164)) (node (node (lf 1286289) (lf 131951059927056) (lf 1286289) (lf 1286289)) (node (lf 16308953267) (lf 8855446074954330406990) (lf 16308953267) (lf 16308953267)) (node (lf 1153045214564909216) (lf 945837291111743508) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3490077)) (node (node (lf 12282159251) (lf 6346436651858344083484) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 14965833764) (lf 35738221912093) (lf 35738221912093)) (node (lf 1080992019110461608) (lf 127550328897572) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277139)) (node (node (lf 1319063) (lf 9150449844055423057960) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 122608163569724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114405) (lf 134148203823172) (lf 16712114405) (lf 16712114405)) (lf 878294295977984016))) (node (node (node (lf 4764803079) (lf 131954482479188) (lf 4764803079) (lf 4764803079)) (node (lf 15570641032) (lf 136351925076026) (lf 15570641032) (lf 15570641032)) (node (lf 123709622509721) (lf 1098953083654012936) (lf 123709622509721) (lf 123709622509721)) (lf 2056415)) (node (node (lf 1171591) (lf 6346382606463792283672) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 74773166325768) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 91266713174052) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 119307280507017) (lf 100066027552796) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115557073053) (lf 134155384815652) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788193594314407980) (lf 7969885246033140170794) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457)) (node (node (lf 4362346521) (lf 9298167911833444024360) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 127550328922180) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8560262143176444936274) (lf 2039929) (lf 2039929)) (lf 1135014318682636312))) (node (node (node (lf 9740061023700435124228) (lf 6198790635077291409424) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 1008911876090396736) (lf 33538124898341) (lf 33538124898341)) (node (lf 122060489244826) (lf 1098953083654275080) (lf 122060489244826) (lf 122060489244826)) (lf 17249050873)) (node (node (lf 10403094675) (lf 7084324427007554584600) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1004421473286946824) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 134148203675684) (lf 7852564517) (lf 7852564517)) (lf 3440955)) (node (node (lf 10537361555) (lf 1008892084881096732) (lf 10537361555) (lf 10537361555)) (node (lf 17181450400) (lf 93464864260138) (lf 17181450400) (lf 17181450400)) (node (lf 7584211053) (lf 118753161936952) (lf 7584211053) (lf 7584211053)) (lf 3309933)) (node (node (lf 303139) (lf 8265006130714777223212) (lf 303139) (lf 303139)) (node (lf 48933972369477) (lf 1098987168514957382) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302812360920) (lf 878301994438541356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877535123947578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 9150548925446248644652) (lf 100616656707719) (lf 100616656707719)) (node (lf 48934106587207) (lf 122610042896472) (lf 48934106587207) (lf 48934106587207)) (lf 2072701)) (node (node (lf 1400971) (lf 9297933711458680799248) (lf 1400971) (lf 1400971)) (node (lf 7583834157) (lf 131955757547606) (lf 7583834157) (lf 7583834157)) (node (lf 1843423) (lf 846758097833099284) (lf 1843423) (lf 1843423)) (lf 3260681)) (node (node (lf 86321931657349) (lf 123155503644696) (lf 86321931657349) (lf 86321931657349)) (node (lf 846779546229620890) (lf 1044916484390510612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 108807751488355205487820840) (lf 118753161986084) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511)) (node (node (lf 10805813397) (lf 8264961092519480180776) (lf 10805813397) (lf 10805813397)) (node (lf 127008023044231) (lf 122609640030264) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846315699) (lf 7969939299124273365052) (lf 16846315699) (lf 16846315699)) (lf 3416479))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 131953610063926) (lf 57728185999397) (lf 57728185999397)) (node (lf 48934106603545) (lf 666607518889443336) (lf 48934106603545) (lf 48934106603545)) (lf 139105000128700)) (node (node (lf 1417349) (lf 981863889644453904) (lf 1417349) (lf 1417349)) (node (lf 133603213598867) (lf 1117015860944044116) (lf 133603213598867) (lf 133603213598867)) (node (lf 876647) (lf 1098959680724041748) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 14429905047) (lf 7600815248872875294748) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 14965882916) (lf 12953559227) (lf 12953559227)) (node (lf 1925227) (lf 134148204101668) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 1269903) (lf 119858042454056) (lf 1269903) (lf 1269903)) (node (lf 1071978770998018190) (lf 122608163848252) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 1098993765584617540) (lf 8121147479) (lf 8121147479)) (lf 981891930814890000))) (node (node (node (lf 10134560903) (lf 1008923977362178134) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 8855446063959214129210) (lf 12550774955) (lf 12550774955)) (node (lf 123159866687640) (lf 765686708007419912) (lf 123159866687640) (lf 123159866687640)) (lf 1153058960071049438)) (node (node (lf 2214731785) (lf 6346436649659320827928) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 801715506838388744) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 891806189405683748) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 119307817394313) (lf 8264979100320919928860) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980091053) (lf 122606687125542) (lf 16980091053) (lf 16980091053)) (node (lf 7584211023) (lf 972870985248866346) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 6510092321) (lf 7084369473998944649260) (lf 6510092321) (lf 6510092321)) (node (lf 102157552558725185994768402) (lf 134148203995204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305946681) (lf 1098997064119582808) (lf 66528305946681) (lf 66528305946681)) (lf 963859940924637212))) (node (node (node (lf 92918464454791) (lf 8855121781696298680336) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365933) (lf 8265123235300205346880) (lf 7315365933) (lf 7315365933)) (node (lf 68725987057755) (lf 972852293551194120) (lf 68725987057755) (lf 68725987057755)) (lf 17249018097)) (node (node (lf 14161207443) (lf 8043555118842196099096) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242404392) (lf 122604674187272) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892455) (lf 103360267517988) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 12550627475) (lf 9298140883638609985564) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 97862910771250) (lf 614467) (lf 614467)) (node (lf 13577380161132323242088) (lf 108858899480632) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457393)) (node (node (lf 1368227) (lf 113261241024556) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 127550328922186) (lf 64327672045651) (lf 64327672045651)) (lf 1153058410315186392) (lf 107213927120940)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 8855446056262632734764) (lf 2751782949) (lf 2751782949)) (node (lf 135804250415315) (lf 7248535644) (lf 135804250415315) (lf 135804250415315)) (lf 68727329235005)) (node (node (lf 1187979) (lf 105562780467216) (lf 1187979) (lf 1187979)) (node (lf 7583637521) (lf 136354475212896) (lf 7583637521) (lf 7583637521)) (node (lf 1843297) (lf 972858889278521364) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 702645114753925252) (lf 981868287690965016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126002723126591642) (lf 1099000914557960212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 132506789404841) (lf 972892974139195428) (lf 132506789404841) (lf 132506789404841)) (lf 3260747)) (node (node (lf 270363) (lf 8264979106917989695528) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 14966030392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727329415253) (lf 1044938474623041596) (lf 68727329415253) (lf 68727329415253)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 981897981551394894) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 1008906378532257846) (lf 7046766601) (lf 7046766601)) (node (lf 66526963769429) (lf 74770549080072) (lf 66526963769429) (lf 66526963769429)) (lf 1007711)) (node (node (lf 5301739535) (lf 1134986279256752144) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 9150593984532266614870) (lf 16443138197) (lf 16443138197)) (node (lf 1892581) (lf 972858889547218964) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 48932092846101) (lf 9150341751067296202780) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 122610042732580) (lf 12685107357) (lf 12685107357)) (node (lf 16040943787) (lf 7969840207837843128358) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 1826959) (lf 138549740404776) (lf 1826959) (lf 1826959)) (node (lf 16175079631) (lf 122608834625604) (lf 16175079631) (lf 16175079631)) (node (lf 16712130791) (lf 1098997064119550020) (lf 16712130791) (lf 16712130791)) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 1135024764781297750) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 12885590080) (lf 12550758539) (lf 12550758539)) (node (lf 136354476007576) (lf 74772965163016) (lf 136354476007576) (lf 136354476007576)) (lf 8658067553)) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (node (lf 135252212596886) (lf 122604673859592) (lf 135252212596886) (lf 135252212596886)) (node (lf 7315726437) (lf 972875381952888868) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 972861642219094152) (lf 8265006121918684200988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516155) (lf 972868785353195558) (lf 516155) (lf 516155)) (node (lf 16175194343) (lf 97863783186482) (lf 16175194343) (lf 16175194343)) (lf 3228003)) (node (node (lf 15100813469) (lf 7896026213243641315372) (lf 15100813469) (lf 15100813469)) (node (lf 133605361377491) (lf 1004418178912763974) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445145505848) (lf 878301994170105896))) (node (node (node (lf 92919001325701) (lf 7084306408210998558736) (lf 92919001325701) (lf 92919001325701)) (node (lf 11476983951) (lf 9150666030031676768320) (lf 11476983951) (lf 11476983951)) (node (lf 68725718605853) (lf 81367618846740) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 7748434236364146507923) (lf 9297933715856727310360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 747678908379611156) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 108856349327396) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 14698373275) (lf 9298275991627431346204) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139394) (lf 97862910967858) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990771) (lf 1098993765584617528) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 10773348923201055662114) (lf 123156845821996) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327135158293) (lf 134148203995210) (lf 64327135158293) (lf 64327135158293)) (lf 8389615675) (lf 878307492667850806)))) (node (node (node (node (lf 1335431) (lf 1335380) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 9298239971626505338924) (lf 3825541159) (lf 3825541159)) (node (lf 9076798002144061571270) (lf 127550597431391) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672121417788)) (node (node (lf 10537279621) (lf 9664364560) (lf 10537279621) (lf 10537279621)) (node (lf 11289920813158002606098) (lf 138555109113976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695200) (lf 1098959680723943444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424537)) (node (node (lf 10268893331) (lf 9150548914451132366872) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 6375800868) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 118753430536228) (lf 136904835899561) (lf 136904835899561)) (lf 3457359)) (node (node (lf 221199) (lf 864783493069537320) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 14966161464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936101522781798484) (lf 108856617779268) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 117658683621460) (lf 10000343173) (lf 10000343173)) (node (lf 15570641062) (lf 105565599039546) (lf 15570641062) (lf 15570641062)) (node (lf 12691900407449987498068) (lf 972852292208590856) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2105583)) (node (node (lf 9731956871) (lf 8855446040869469945872) (lf 9731956871) (lf 9731956871)) (node (lf 134153036513428) (lf 9150666047623862812768) (lf 134153036513428) (lf 134153036513428)) (node (lf 1876131) (lf 91263223513124) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 84628054252200188107210760) (lf 94568469331996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021021) (lf 127558314950692) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930661) (lf 9002983976757023670310) (lf 68727060930661) (lf 68727060930661)) (lf 3178845)) (node (node (lf 2214830097) (lf 1134999473396285480) (lf 2214830097) (lf 2214830097)) (node (lf 1843345) (lf 118753631862852) (lf 1843345) (lf 1843345)) (node (lf 16577880247) (lf 134148204101700) (lf 16577880247) (lf 16577880247)) (lf 963877532842246168))) (node (node (node (lf 7305658333200028598407) (lf 1117015865977405536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 67626072629275) (lf 846751503984590856) (lf 67626072629275) (lf 67626072629275)) (lf 8658034753)) (node (node (lf 3422724115) (lf 9150341748868272947224) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 122604673908744) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 118753161838628) (lf 7852630117) (lf 7852630117)) (lf 3211577)) (node (node (lf 1946378251) (lf 136349911810076) (lf 1946378251) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 91266713640998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958119) (lf 972880879511109688) (lf 1958119) (lf 1958119)) (lf 3309929)) (node (node (lf 12953329809) (lf 102266124582956) (lf 12953329809) (lf 12953329809)) (node (lf 1089988771729391762) (lf 122608834805830) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956283625) (lf 1008913530189774888))) (node (node (node (lf 756683911430455428) (lf 9297915697060171284496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15973302438) (lf 14362001492) (lf 15973302438) (lf 15973302438)) (node (lf 68725718556701) (lf 972858889278357524) (lf 68725718556701) (lf 68725718556701)) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 102264782405656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 122605479165972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 6174572580) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 10478020867438799962132) (lf 774711500521963560) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 1099000916571226162) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 1098997064119550008) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 1368103) (lf 8265069181109560524844) (lf 1368103) (lf 1368103)) (node (lf 64327403610181) (lf 1044957723190165586) (lf 64327403610181) (lf 64327403610181)) (lf 16980599003) (lf 107214598209590))))) (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (node (lf 12282306727) (lf 1116987273641623596) (lf 12282306727) (lf 12282306727)) (node (lf 64327672045589) (lf 1044953867785855064) (lf 64327672045589) (lf 64327672045589)) (lf 16846250171)) (node (node (lf 5033517067) (lf 8264916043329066860560) (lf 5033517067) (lf 5033517067)) (node (lf 3020234769) (lf 16912449620) (lf 3020234769) (lf 3020234769)) (node (lf 778331) (lf 747678905762365460) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 86321931657363) (lf 10201235480) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393259) (lf 1004418175557320724) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 108857825738788) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 10478164998020239958036) (lf 7084369471799921393704) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12027736550504384708614) (lf 6375948344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 103360267583548) (lf 16577880275) (lf 16577880275)) (lf 3219847))) (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 9150449851752004452406) (lf 2751766537) (lf 2751766537)) (node (lf 1777753) (lf 666607515399782408) (lf 1777753) (lf 1777753)) (lf 1153060609606975676)) (node (node (lf 1417361) (lf 136349106503696) (lf 1417361) (lf 1417361)) (node (lf 12550824083) (lf 1008926169741606996) (lf 12550824083) (lf 12550824083)) (node (lf 843877) (lf 972858889278619668) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 14429642899) (lf 6862945485923151052828) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 108858027065380) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117020816129425576) (lf 7248511012) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342675)) (node (node (lf 1319055) (lf 9298023796645367906344) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 1004418178241675324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549861) (lf 972892974139195460) (lf 16980549861) (lf 16980549861)) (lf 10939924496))) (node (node (node (lf 2617368583) (lf 136352529055828) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 136903762043033) (lf 747672308692598792) (lf 136903762043033) (lf 136903762043033)) (lf 2023663)) (node (node (lf 13892706439) (lf 85772107743256) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 122604673597448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990891) (lf 93462246801444) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 88520954912905) (lf 8855256896282189807644) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472877) (lf 1004400584578973734) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788191944845590572) (lf 891806191956049962) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408225)) (node (node (lf 6509830169) (lf 9150666016837537234984) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 127558314950724) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440295481) (lf 9002984000946279481426) (lf 66528440295481) (lf 66528440295481)) (lf 878301993364799516))) (node (node (node (lf 9740061028098481635332) (lf 6346364587667236257808) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 1080969471202066496) (lf 59926403964965) (lf 59926403964965)) (node (lf 1126021967331868826) (lf 945830694713180168) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249050865)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 74773166784520) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 103358656905252) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 10537361547) (lf 1116978477548601372) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 891806191083634730) (lf 1597507) (lf 1597507)) (node (lf 7584211049) (lf 6174572600) (lf 7584211049) (lf 7584211049)) (lf 3342701)) (node (node (lf 319523) (lf 8855301941074556616748) (lf 319523) (lf 319523)) (node (lf 64327403610195) (lf 1099000917913403462) (lf 64327403610195) (lf 64327403610195)) (lf 1153058410315284712) (lf 878304193461829676)))) (node (node (node (node (lf 1106053) (lf 981891933633462330) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 8265123224305089069100) (lf 12282290311) (lf 12282290311)) (node (lf 103367511432038939215151126) (lf 1099000919121363032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084797)) (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (node (lf 7583670289) (lf 136353804124246) (lf 7583670289) (lf 7583670289)) (node (lf 1827035) (lf 81368424316948) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 10537345173) (lf 131951596797976) (lf 10537345173) (lf 10537345173)) (node (lf 1126003273486450858) (lf 1044957719029415956) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13282160193960349040680) (lf 6174621732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162443)) (node (node (lf 12684894365) (lf 9150404808059149271080) (lf 12684894365) (lf 12684894365)) (node (lf 1035945575865442498) (lf 118753631862840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16309182643) (lf 945859282015502396) (lf 16309182643) (lf 16309182643)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 113262784577614) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 136351656640566) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526963769431) (lf 9002677715489687502856) (lf 66526963769431) (lf 66526963769431)) (lf 140754468896956)) (node (node (lf 1417373) (lf 1008885487811330064) (lf 1417373) (lf 1417373)) (node (lf 8929061901273685835922) (lf 1135030259721961556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942183) (lf 7969939277134040809492) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 1253401) (lf 8043537106642709839900) (lf 1253401) (lf 1253401)) (node (lf 106115557187757) (lf 115455096930340) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742795) (lf 972868784883171366) (lf 7315742795) (lf 7315742795)) (lf 3178841)) (node (node (lf 1826971) (lf 123156577386536) (lf 1826971) (lf 1826971)) (node (lf 1843407) (lf 1098981670956818492) (lf 1843407) (lf 1843407)) (node (lf 8121147447) (lf 118753430536260) (lf 8121147447) (lf 8121147447)) (lf 878301993096364056))) (node (node (node (lf 11208302727) (lf 1080981569252753494) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 9298167921729048674362) (lf 11611234443) (lf 11611234443)) (node (lf 1117015867454570648) (lf 765686710691774472) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2105473)) (node (node (lf 1224996691971784712) (lf 6715371531134182948888) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 1004400582565707784) (lf 135801968418983) (lf 135801968418983)) (node (lf 1597603) (lf 972870983906312228) (lf 1597603) (lf 1597603)) (lf 3244337)) (node (node (lf 720660063086346376) (lf 105563585773596) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091037) (lf 1004411579695415334) (lf 16980091037) (lf 16980091037)) (node (lf 7449960527) (lf 1098971775352274986) (lf 7449960527) (lf 7449960527)) (lf 3514795)) (node (node (lf 10805813401) (lf 100067101294636) (lf 10805813401) (lf 10805813401)) (node (lf 102158438002440724053245970) (lf 134155384815684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66527500640313) (lf 1098997064119713880) (lf 66527500640313) (lf 66527500640313)) (lf 963877533110681628))) (node (node (node (lf 92919001325703) (lf 6198808649475800924176) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723173) (lf 9298140903429819285568) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332555816989) (lf 1098953083654471688) (lf 53332555816989) (lf 53332555816989)) (lf 17249018081)) (node (node (lf 12013756563) (lf 8264916047727113371672) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 1098953083654496264) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7047274567) (lf 1044938474622779428) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 14698111123) (lf 8855446047466539712540) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 891810589130145842) (lf 680003) (lf 680003)) (node (lf 16175194345) (lf 1098987168514752568) (lf 16175194345) (lf 16175194345)) (lf 3482023)) (node (node (lf 1400995) (lf 11543412780) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 127558314950730) (lf 51132995624981) (lf 51132995624981)) (lf 1153058410180968664) (lf 981891932693938220)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 9150593961442522431532) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311441748119) (lf 14966161500) (lf 119311441748119) (lf 119311441748119)) (lf 68726792364093)) (node (node (lf 11611119755) (lf 8855301925681393827856) (lf 11611119755) (lf 11611119755)) (node (lf 7583834129) (lf 138553498501216) (lf 7583834129) (lf 7583834129)) (node (lf 12987084341976450695256) (lf 81370034929684) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3277077)) (node (node (lf 3691192343) (lf 1008889885857841176) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 91265840758820) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 115454895603748) (lf 136904835915945) (lf 136904835915945)) (lf 3293515)) (node (node (lf 270359) (lf 9150422822457658785832) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 127550328922168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867093) (lf 103361341521980) (lf 68727597867093) (lf 68727597867093)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1008919579315667022) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 1080963973643927606) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332287332377) (lf 846751500763168776) (lf 53332287332377) (lf 53332287332377)) (lf 115457138689183988937637950)) (node (node (lf 5301723147) (lf 8265105194513416765456) (lf 5301723147) (lf 5301723147)) (node (lf 16443220117) (lf 9298167937122211463254) (lf 16443220117) (lf 16443220117)) (node (lf 1925349) (lf 972858890620960788) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 48930482233353) (lf 9297915703657241051164) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980091067) (lf 6376095780) (lf 16980091067) (lf 16980091067)) (node (lf 16846250155) (lf 846767996659007526) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 999887088542466190) (lf 8265069178910537269288) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15101190289) (lf 6375948356) (lf 15101190289) (lf 15101190289)) (node (lf 16712130775) (lf 7248511044) (lf 16712130775) (lf 16712130775)) (lf 927848735823216664))) (node (node (node (lf 11208417415) (lf 1008926176385433690) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 117660629778496) (lf 15772115115) (lf 15772115115)) (node (lf 51133398278219) (lf 1044909887320424456) (lf 51133398278219) (lf 51133398278219)) (lf 8658067521)) (node (node (lf 1187977) (lf 756688305919426584) (lf 1187977) (lf 1187977)) (node (lf 135252212498582) (lf 891787499385962504) (lf 135252212498582) (lf 135252212498582)) (node (lf 7852597349) (lf 103358120001572) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 972865490711134344) (lf 10469670940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516151) (lf 1004421475300212774) (lf 516151) (lf 516151)) (node (lf 16175194319) (lf 972875383295377458) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 10805780625) (lf 8043600165833586163756) (lf 10805780625) (lf 10805780625)) (node (lf 120410953375891) (lf 972886377539240006) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554793) (lf 878304193193394216))) (node (node (node (lf 92919001391241) (lf 92368640737296) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040419495) (lf 13825114190) (lf 16040419495) (lf 16040419495)) (node (lf 68725987057749) (lf 846758097832935444) (lf 68725987057749) (lf 68725987057749)) (lf 17248821441)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 1004393986301149204) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040927463) (lf 4966613028) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 6862963506918730334248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 1044932977064927282) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852679251) (lf 118753430536248) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51133264076869) (lf 1004421478253002834) (lf 51133264076869) (lf 51133264076869)) (lf 8255135803) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 1597524) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 9298276000423524368428) (lf 2751782921) (lf 2751782921)) (node (lf 8191327264458147414166) (lf 127558314983528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792886373586534460)) (node (node (lf 11611021445) (lf 117657408552976) (lf 11611021445) (lf 11611021445)) (node (lf 11289920815357025861650) (lf 1008919572671791182) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450662432) (lf 846758098370002964) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3490073)) (node (node (lf 10268893319) (lf 8855446045267516456984) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 14965735460) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803241) (lf 1044953867785797668) (lf 136905372803241) (lf 136905372803241)) (lf 3162451)) (node (node (lf 778267) (lf 7896071247040891846696) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 122608163520572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712114419) (lf 972886377069330500) (lf 16712114419) (lf 16712114419)) (lf 13086916643))) (node (node (node (lf 1220741) (lf 117660831105108) (lf 1220741) (lf 1220741)) (node (lf 127554691580040) (lf 8265006138411358617658) (lf 127554691580040) (lf 127554691580040)) (node (lf 12691792317210438565912) (lf 74772964999176) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2105567)) (node (node (lf 1187983) (lf 9150593946049359642640) (lf 1187983) (lf 1187983)) (node (lf 16376021140) (lf 9298240000213807661152) (lf 16376021140) (lf 16376021140)) (node (lf 1925351) (lf 846767993437601828) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 84628054252200188107194376) (lf 8264916049926136627228) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559213) (lf 7248535588) (lf 12953559213) (lf 12953559213)) (node (lf 68727060930605) (lf 93465736577066) (lf 68727060930605) (lf 68727060930605)) (lf 3244381)) (node (node (lf 4362346525) (lf 8265123222106065813544) (lf 4362346525) (lf 4362346525)) (node (lf 1974417) (lf 122610042732612) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 7969939304621831503942) (lf 16577781975) (lf 16577781975)) (lf 1008913529116033048))) (node (node (node (lf 1122313) (lf 1135030264486920288) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 136352327729216) (lf 3020251173) (lf 3020251173)) (node (lf 104576584825608357357961242) (lf 945830694041976840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969249)) (node (node (lf 5570207763) (lf 9297915701458217795608) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 945830694914506760) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 6174474276) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 3959660571) (lf 138548935098396) (lf 3959660571) (lf 3959660571)) (node (lf 12953551008) (lf 122606687453222) (lf 12953551008) (lf 12953551008)) (node (lf 1958095) (lf 103361341259832) (lf 1958095) (lf 1958095)) (lf 3342697)) (node (node (lf 15100813457) (lf 105564659515436) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970752647314) (lf 1044943972181205062) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956283609) (lf 1080971124227833896))) (node (node (node (lf 756688309476966532) (lf 6715389541134645952528) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15973302414) (lf 14630469716) (lf 15973302414) (lf 15973302414)) (node (lf 12839492374438441861204) (lf 81370034765844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227907)) (node (node (lf 10182981046451145187346) (lf 8855274908481676066840) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124557991190806554) (lf 891794096455729172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911047) (lf 127550328700964) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 8264916056523206393896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834057990151) (lf 6375899192) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 134148203970616) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 10846928731713944436742) (lf 9150512896649229615148) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 48933972254741) (lf 122609640243282) (lf 48933972254741) (lf 48933972254741)) (lf 16980598971) (lf 963877534855512118))))))
set_option maxRecDepth 524288 in
private def p22658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbf61aa82fc88bf121c22f440f8912103a208c48908210e9e24583a687370db41cd439f86da0e7a1ccc36d07310f461b783d08937121424d4497890a125a24cc4850931374e1ff8dd2995f073465741e183c2393a737c1ed1cdd392e2488e4a9cdb0dcc73b4e3d839638f271bc58f1c6d37c61b48df09c1701447054e2586aa389270dc36b1c350eb624983ac88c7123c23143d986e60f62108c1ed0421096e0f7825a87c30dcc1f043db86e60f6a1cac37107291096248842488471244211442189221082157c1f1055d0e4e1b88392871f0dc41c7439186e20e421efc37307bd1076248841c883f124420f44a5891a1292233c48f08cd1196247846488d3123c234439786e20e5a513c3731cd9133e2678a268693074c1a44ea982763a9e3a4869d8efe1a72280c2110a0209fa355c6ab03413a9601b837a8db31dfc36c4ea38ab215ca750c59b06f61c043ba4e9f83a60d8a74ec6990ee93a6e28284fd0bcd0e5e02d8507072d3a6606280c1005505fe027805708f207043278dd502ae056c213817f1c5e23da1bdc36906f53a5e2dc8e9382420b52657c4850cc6126a44bc2870512225a3aec663086e11e407c88f71c5e3a4a1f3c75d07ce10041fe8ca48ebb1d741fa83f1194d1d7665784091b4d0b7e16f875d11aa0b6c4c4475d85ca1d7216fc90114460b7c4cd43dd86e60f7274ac0bf1bd13a4e0df831b02be06026d4c3f51b513a4632d84891d1a0f1c39a87370f2e1e343a2872b1c8e065c20746a78dee1a9a747ce8f10e60a3443c4e8f85160a5c4c04e8d82c617dc1e3845e9d17075c0a74e898bfe0c3a63dcc7b19f231e41f78cfc893f121424f4e87892212342254e8589fa149a48dc439086a10ac48d4e838aaa154c2684e8182420b424d0c1c108f2121432d8e470ba2261e3a4877d8efe1df247bc485038211e424d48cf91ee261c46982dd119d261e17482e3130d23de17582e105ce23da4cfc99d133e0f1c4d0452389fa148a73fccad1b6a0fa46d64e7d997636e41f98dc8920b0da401b810118ce0dea1eec58f07b9237648288dc9cf7199c3134c01962a30041f98bce87bb03cc1ee4a278986007c108498f834606ac0a746cd8dd61b32482c90505ca0b6c4c74905934a0b7c51348fb835206cc0a748dd91f6237416c89049cf339a40e781ab032539de07483de9ceb005c00f80789cd739ac7374e739ce60fac1f18cfa9ce734541fb8cf89ce31244246844e9cdf013c1084e6d891e12441ec4e6b8a0a1404326429d83d60a72734c1cf029d399e1b980e907b9363e1f98d8e98ff17fc1884c7b9cca31ec1f58c7e9ccb10141f98d169c43199c7104e6386e60f723aec8f905b224023a1c75d0d1f1d0c3474e6183ae055a72fc2d7024204a403f4e5d86e213ec1c94e5b8bfe0c4a72cc1d306bd395e26c85109cab09f4729c55d0ab613421bbc36906ed394621984311529393e33b83649c9b13641bd4e4b824610821cec5810b0a0c52125c36d0a660e740f4808704950df626f837c8e031d0c3804e49834606ac0ab4c6f9bda040234cc7430d31319e381869b8dd61a6a631cc6718de0fc46314ddb8a0e376a723c43509353916335862a9c8719dc0f0836286930d24720c66b06c538fe32b835c9c7b121432f849c9c7707741b14e398bf219943264249810e0922368c7850da105660ac84e509c236f20accd0109ba340a0aac155034a056271bc0f307c10b261ab82c88d171a2c37d4e3580660de2719c02b02ca06da718c485093a05fc717c7470d471e343514e2d8246055a2fcc5fb0bf213426edc1ed1bb538ae33883649c531bcc3a6c74f0e99389e01f80e3005538962fb816305f5388e3038e218aa6193270fc40901ba040a70ec4db03f1386e27a8049070d38660328e118d6a1a2e3c3868a9bef035c03e468389a633746b281e500721a0c6fb81fa8d071aec34187011aca0da466e80391c2117be2ff864c8bd717bc31d85ea9c2f199c3124e158ec61ada709c23518a5384626983789c1f08bc0fb4e0d8cf61be2705c4bb096a0e4a704c611080e1672703c22919b9381629785429c0707640a94e01816206240c681b69bff0de42a38dfd8dfa1d8e3bc87629bf7063c06a80b09bf315a42874df799ba09ac6bd46818d021dcc2ce4df58b8204b416a470f8e1e1e1437c4df38032004404480d700f605060a38141036d37c6271803708120df26f7c3f501be040a6f6c6b90d2f1da434b45d78bae177432647818d3e1d3c3c04deb834e0694140864705ad37a62ac82809bcf0d5c08b85af0596175436b87970ef5020e04680b08103020c00780808bc714842a4c5db0bc619322a2c54909521512072c52f0a8d038e07280e3036d1d6e36887850ee11afe3ad86be8c5f124c2af83ac8c5b18b431c862e8d8f04840a746878d0e1b1a386c7430e191c163c2870e8cf719ec382475b8f0a1d62364c7850d911c9609181b68e2f1a04392467d8cfa1d6a383c67d0e0d1b2e38987790e451b0636087870da50e761ce87170d95379638787850ec1378e3c386c08e2f1a0c38b4de18f0a1afa093c127025600aa6efc129024a00aa6eec11f023a00aa6edc05b0421376637087970f1124760368073005522ce21b843508522472455c8b3115e10bc45541f783ca07da6ebc1690621375631f805300ae06da6e9c3e507ee32c26e8c1cd06b9) (q (ReplayFast.packedGroup 6 0x24d41958983051214aa7bdc1dd1eef0cb41af493592e60a2449a4a519eea27e2295c97314a211ec778815f0a55265e11982251a55260e32a8983132e24d44e3847b0a7e3b227bacf6f03ba02fc0468f7104ee091c0f780a506ca0d7c31d832d067e096c2648f771e963dd27bccf79046a089c6704f7998ae08a461a4f7783ba0d7c18b843b0caa071c0fe849f0e921d1436c86e11ed625147788a209edf3dbc0ee864f06c93dbe0ee80bf011a3dc413b81fd03de3dbc7a5836506be18ec196833f04b613247bac0a11ee7377c01582a305a93dc6140863d06c60cb419f8ee29edf39040ee83650ce2071c54e843b093e1d2436c8f6b1461389e04681ef1c4d3d9e12d84c903de00ac0768f669ebf07741b2867106be023433a833f017e18f4140820b065a096c25b80d70a420912795cddd029d3ade0e0816108de3adc24d4dff83823caa471c2e31ebd231647188c511ea057c0e08ef90bea37fa7b6c6e11de13dae17181170b5e0b2a728c90d1ca22a2a7adcf5b12213da6114892a9ecf07bc233808f02de096c264802a9ecb08941198d1e9ec704b42124f618b5a174a7afc1171dcd03c61a08e5881db03c407681b69ebb10dc5424f5b886a241a7acc1dd06c93d5e008801900fd3b9e32d81c708763b9a7aac27f0c7a0d927a9c1dd1ea319d41b24e41868639027a7c169036d3d3632f853f0be611b430e4f3382363cca377c6e30ddd3cae0af85f708de0bf4295cf2b030514a629484b50a553d2e062820f05013d2601d80b09e6f157c79b4f478a6e096a7a2c03d00f53d0e09282d08e3b38c403d43a5874a1c743a54f41825a108a79fc12308453cf624d86cd0c353cee74c82809e730dcc2324f3781920a0279ac16903253cce2d882c89e63046c2d88e1e9e5f0d9431d863d1e453cb676381829e571a943734ec982be17d476481829e5300fc0414f27807e02c2792c24f04fd3c86103827d04f6191c7904f23840e0a04790c1b105ad3c7e1cf83a49deb141c02d8394865f0cbc77a4f1d849a39de0648e769e3719f437d4f1980be07f428582429e2f00f4718802a9e2b38c403c413f838210dc07c813f11ed3c4e09081529e231cdc3a34f0f9db60dea77acef7049a0d8c0d181a71de91ca63948745093d3a9e0af8ea69ddf05940b3802a9d4f0c8c7774e4183ba390209fcea7027d3c3631d86410c553c2e2dd864c8b1316243264f0983a63c1e33a83629e0b1bcc781c74d093d3c06028807a9cb7093476581ad1cb53bfe0af831b03053bf60de8efb9df23b461918ed09df311ec32a849c9def093431c863d062606b47654ef59d963bce32183129de3057c777c5f505f91c9624887249ddb1dcc3774eeb821a041c0154ee9888a38b233bc6771c413b9e24f8ea702793b9602f81fd047d3b8e13d82810ab6096a770c4e71dbf00e41ba8edd83f23b6e35e87029db306c40a74ed783b6129234fc35d0d3e04f276acddf05ad3b4e3048466813f03e409d4093813e024c0154ed182be11ec0e08eb69d9f1a8c0c142ad8c0605b415683149d9b02fc765c24d04fd3b2630e8ec78d4e1e4a762c12105ad3b0e34e813e9d8305ac2344ebf8a9a0e9275ece150a8d3aee07c81809d7302fc13f4eb79c5e060a75ac0bf1cfd3ace714849c9d6313a42934eaf9c5e1272756c5fd08d11a7e34f86f29d5738c403e4e9182c217cc1e3845e9d1b02fc1268e7f8ab209fa73bc55f04fd39ae27e8e6e9c9b1c5c37f4e478be6117a71fc1b102ad1b363b987468d5f1b343574e3583a60d92718c04b009a06da710c1d906c9387e0d087549c3b138c7504e098caa11ec24d4e018ab209f26ffc2fd1bf71ba43a84df38c36137430e4de7807e38026e8c3691bfd14060f68500934316b474848dd83da39aa467c1c11c61225e0458df28f3b10d44d0479b87ce39fa3ccc65b1c8d1e5e1718de68f2b1374704478d850a225a3c5c4871d191e1e0198e4c8bf717ec710424b810e092a3c2c8cf11b91dfe1a98e3e86fb0da41be477986d238d2124c53304911dbe0f28e1c8e9f00ec6fd46f7806e387a37ac03b1bed07ce0f281f287430db41d0449d890a12721c0c36b07010e1e1b5838685970d5c165420583ce0812100c1e70401080e0f3820283ff079c0ff42c786ae0b1a17cc35505f107e60f281f883eb07940fa41fb83ca07ea14fc1eb053d0f3e1a98dd086bb0d4c1ae437986d20de21bac36906e90dbe1b783ce87070dac1c1438586d60e121c4c36b07110f2e1b783ca87a70dbc1e943cd86de0f321d2c48b07491ab637b86ac8dd71bdc37a46e98dee1ba20d0c74f03411a963a786a48d2b1d3c34a469f8e9e1a7a006c6eb00191af637586bc8d231bac348476d8ede1db238ec76f0e391cb63bf872c8ee71e343c547378f1a1cda371c78d0dc51d4e3cb87528d0b1e5c34247358f2e1cd2394c7970e511c6e3cb871a8dc31e5c37046d78f2e1b5a3b4c7690ee51d063b487408e671da439946df8ed21b7a39fc7790e7d1c4e3bc87128d9f1de436747318f0e1cc236ec7870db91ac63c286b08cf31e1433c471f8f0a1c7a31bc79d0c6d1d5e3cc86368eab1e6c31b47538f2a18da259c75509651ac63a984b28d5f1d5c25941a18d5e0682356c6b103411aa635681a08d0b1aa40d0400d8d0a003233fc67f001919e633c800c85ff0d5417f42f786aa0bda17dc35505f5) (ReplayFast.packedGroup 6 0x96a7dac04904053ece360829e870b13bc02283849f6304bc2264faf8d3604027d6c5a70c4d3d8e2e08f629f5739341bd4fa980721b327cfc29d0d831b4435942019f3e1acc0fc84ab094e0a7436082009f3f37843688f9e9d7b3af40fc453189ce00e42984fa581c23e927d3c4e7007207ea787c4e700723c3a7d2c57d07a13e8e09980668a8f139c01c83788a63097478741e78a62151a042c6eb0f05011e255837a801b079c042804700193e8625b84c70b511a1e34387029e9b13ec7a64f9f840212bc14e4f9d86f637f42a14f9b80a23df27ccc1f51f2f38542a14f958cfa37e27c9c22f0edd3e4611381f69f1f13bc2874f8d809e3dea7c5c5831cc53b7676e83789f13288c7c3c2e314bd3e162f085209f0700cc1bd868b00c939b673681f69f031a4403349cd85c60ba44e64f7f81ce0aba7bec0d71ef700f40a5807a8f031e0409d4f7180723dc40fc4f77808a019a7bac5831ccd3dc635a867d13813dbe022813100cd3db635d87010ef13c0e018876e8db73c0c36d436f8aee0dba769c4d71da5360606e8d809da715e47694f69806a04c46c04f6789c207ec70a80e49ebf139c01c8ec89e1f3c3c0fd4f5589de0e027a6c413072b01441ca4f3d810e14cc1cf4f2581ae01ea769c5c90802166a764c1fb1cdb1aec730c70106f1395e2c185a89c2303cc2c782ae8a831d8c2a04dff93d20b6c4ec4dd5829617a26c0c1011bda1dba6b6c56903ea1adc35a87630cfa150c256850c98e313bc55cc045070d272601a89c5820237b40fc49c189de395a4dfc14b047526f62098e66936f104c27d8394932f166c4cac7690d7126362c18e6c8a5710cc295498386aa17d43a949758dae1bb24b9c03906ea3b6c0fb494983de07b413e49478cea38824a0c66d0a3e15ca2c4c58d0b1118762fa861c927300ac74c8f24926b00d40f9493384fe0a04128820b09a124c60ed8123094a18ec211492f8c76191c2b943a5839602d41d2849e925b07641af4923806208ac27280671c2207e247fc1751da523be32a8f3c817b19bc2f440bb817602f401548df8cde1daa46cc07100d600aa468c15f119717d417d48c58cd20cec315476b83aa1292372c1dd1c5505fe0ee80bf02fe3d522e5c47b030514ae08c85ad081d05fe053817e8a470c8c7788f6b0db21b920bfc1dd017e39047af8f5302fe078429580a1014a172c291461f83ba0d7a2e5c76b0a7e27d2291c08d1ee209dc0fe8e2b157a2afc4b78523123e3ddc0dd8a150656091c12d8a4d0a6e3bc40af86e50dce1b643528f6b030628ec23a8f4b1572123c7b3452390b638ac55e89c3011a3dc413b81ef06ca0d7c31d863f065a096c25f84b71e9a148c30f8f791e960b8451d452b82fe07747158f53017e02347b88f5f03de14ac1b281e106be18ec4e1885b065a0cfc12d84bf096e3d3429185ca8a57029c29545c799e2089c62e452b82fe07747158f53017e02347b882771ebe091c0f78e410b8e0d940f0835f0c7618fc18b8341065a2a5412d84bf096e13247a685230766187c7a585cb132a14ac4e245c78b8e231432988ca8a5717d41aa8653126226344db8ef10b5e14aa465c17f03ba38ac7a980bf011a3dc413b81fd1ebe091c0f7836503c20d7c31d86390c7e0c5c1a0832d152a096c25f84b709923d3429188cb126226540dd8ef114a21b9423a86d9137e3dac050898d1e963d9a465c2eb1ef123160bf8f5f1c8207844e2828914311dae1de8a968b8f05fc2e381e1051223ba2e3c17f1ebe078446c452b8dc6122c7b4417f83ba38ac2958f53017e02347b88f5f048e07bc720836506be18ec31f831706820cb419f825b097e13247a685c70ed6231430f817f126e249429f8932918b231446f853f11b505fe6ea815b001e193c79580f702fe233c23d89bc8ed7171c0f7808d1ebe077405f8f7106ca18ec1af833f065a096c25f84c91e9a38ac7a984b70a460d0418b863f0c9e14ac13b82471c823de43b5861f001e3d2c02b8dd51e5639840ad80f7084e232c0e0817d1c5e127a465c8cb11a214fc4ba82e1129123464a082e11271232e4b982e1128d1dae46288d10a7e1dac46548d18512248a3b5c1c11df214fc3a28f6d11fd171e0f7808d1ebe077405f8f7106ca18ec1af833f065a096c25f84c91e9a38ac7a984b70a46171c2e5c9971ef1171e2e381c103ba0d7c19683650c9e38ac2958f5f1c82172c46f88d108f629422e5c5c703de02347af81dd017e3dc41b2863b06be0cfc196825b097e13247a68e2b1ea612dc2918341062e18fc31c864f0a56091c72080cb0766172c6388d2b0062187c00780411e56018c07b86911b7605fc38186cd89ce0dea30fce270d8e08422e5c5cb19c63164018876f0d761a3c0318041008a0e4c6b645cb8382172c4e489990b9e057c6ff849f13821d1c351817d01ee263c23445cb8382260c23d8ef90b961b3430f45c7811a3d7c0ee80bf1ee20d941af833f065a096c7158f53096e148c1a083170c72193c24282471c8224d46c08997126e249c492893306aa17d4497876b07663b2449685c71ed315343ab4f4d8076013c7b98e6e9d9307741af83411ebe3d4c49983650c9e0ecc2b6854d125924be2fa86e30ee60bf47a6815b08d224ba6c0cd811ed2338a49ac935128114ae053852a94a30c8c764452b9ea63dd47b781c71ebe091c0528a511ef6))) (q (ReplayFast.packedGroup 6 0x5ec0f28b13006e0dec7ca86fa83cb136476f81e50066120c56341e589b215ec1bd87030df61a4433e85110b8a39c4241812f1eee2b1a0bdc3970a161b541f58b1302f600e459c417b89b20dac2bd876911f619ec1c386b103ca07ac0bd438789b215ec1e4857d070e011415a8acf16362ca42e28f7091f71be41bc476989b214bc5968f7103f217147b68b2915b91d7e000837a8dab1b547e5875f006a136c3b483f3171a08b476e47698daa3f2c3af803509b612342488bbb07d22efc5c0822d03f21da435a867d09b615ec28846d581ee124424786d5179e0fd45dd83731c6e0afa36ac75f006a136c07b8397091a1244247840907fe30045b18c0f06e638dc1ed8a2716fa036c00d84c10aea1b5414e82c30422084c7b887698b8a112a36ace610da91d7e3af8b2508122d123afc75f1f962cc23afc3f316491bde38686ba8d730fec1f78bf68d5300bc7b74397872e124424989668cf300c426d8df904d61d7c35e8af6872f142c325863f0cf22d4c565822f169a15cc24884930d520e5c5f1856915051aa6285864b0c7e15cc11f8b5f0ad226e233cc67915b21aa41f986f68d532d4c565822f15523da45a446798d523f2c33c46a98922123c1b98e3711f62d3c35484090ded1aa65a98acb045e3c0c35c87691da61aa4018857909b61234248859b1b0217140978452969f142c5a746f78922124c37b4b4d8a162c4c24884931f922b645a68397176a0fac5ee4b4d8a162c4c7e48ad9169a0fac5ac4aa981be03745548ad90b1e23ea2f2cded0bc92d4e06b848d09260f0c325863f0a1615ca554c491091e036c06f83e115b126560c88f26922b1b440f586b1053e14b47db48fb8922124c48a4739932a07e22f2c035020115ee27784f10bca1aa447d8ad90e720f8c2bd473989e213bc5a48aa9045a129c76f873891f7142c47d8b4f9f922c4a5a3c0391d4124565b88397168d23ee0d981a90bca03dc0a984ef09e21aa45a481350c92142c31f85ed0b9e24422f2c48d092224542f280f711f6113256cc49109262d4c1cb8bd48bcb179456c850b056a2c4a2f2c50b0bc924565cc8ad9122e13bc7ec8bd5090624545c28bd901be129c09781010d2e1bfc5e34ad995b224545a78bd9806a2aa25a7cad9169e2e625e3c37b0e712d3e48a81b30c920b5427784f109da18fc285812f11f63f645a78b711cde084c5548d811d0e179c7e58bd5170b0fcc39c4ad98366192416a84f109de2d2425384ed0a162aa41168b99025e052c565803103f21aec3478b85169e019c020824504212b2e248849315b20e5c5654b858922124c1c74b498922124c5c2839716912de61178f028d1337843444aa98922124c5544b5787d60f8c5df4b3d80723b72589cb1315e6003457e84db00720de438186bd045209ac0fb4b29829639c258ccbf308ae2ffa587c47508f62a9a2ccc6110b312c0627880430446080a57bc4db1c1d2b0626d81f6955313c4277896796320e5c59449158922124c27884ef15ee0e5c580473b95522ab423789668e73124424984f109de1bde5a6839717691ba602284ef09b212342498fbb01963e0a354c49109262d5c1cb8bd88cf312442498b63072e2f9a2f2c63f0c923f5a2bdc491092613c42778b59072e2f72241c48d0922052c226445f88ae3e920bdc2b5163500365e3800d1f962ff40bd83eb182505ee5f7812f091a12442268a7d150210c460440b98aee24546f7400d978e308433c800d00722cf205bc9870ba900366108bef025e00342e28e7101723022006cc21001a15dc70e400d816e3084271837b0dfe1da437c86d10e062fbc56084910906123c5fe83731c6e2de47ea85790d36138c1b486f701ba16742cd81bb02c215ec14f829d08ea117c19181170e721cec36c86e90d5a3dac0068ef0816f3084271837b0dfe1da4381869b0df21b441b48bef1582124424785e517fa0dcc71b8b7903d615e46098fc9161e1bdc06e859b037605ec14e80b708f6167205bc48d0922120c247849315662a8c08d852b016e1cb435445e59842138c1bd86f90e3e15dc5f783cb025e18fc32485e50bce39c25f7cbef183e14bc5e38c131fb62ff422b83eb0e463ebc610857707a2002c002839f1fbb1c3c1be4faf9fb62ff46098bef08ae2f1c1f58c1f0e463e945bc8faf056a2c3a391c52f0e461c5c38986ff073e000c1be4faf978e304c7ed8bfd07d6307c01b80df1f5d3f6e6098c1f178e124424783731c6e2de47e48b0f006e101406e8faf9f5e0df233cc40907e219e45874fd98922124c7e14fd78bce3a1a2f2c48d091e2a9c31f8649181217942178aa89fab3f245874969891a123c4b48aab08de2aba7e9c6970dfe0dda7e8c0371f5e37c27e7c01901612e662468491089919e67e48bfc817317345cc40b7816e02e433c4e9d8efa1752464c48d091e232248bc491091e3f1a48ace9d0b39232648a891708de23227d7cfaf0e05319e2488a7c81fb319c07e4fcd887e1cc437d4fc98922123c7e44fcb8b06289a7e4c0e907b53f1e1b98e369f8b1bec33e87030d2213bc022850f051e01927e1c05107211dae334876a92c711b44b14fc18c1205d41894fbf8a5e3e7626f8f9c8af715ec2fa829e8f33121423b85970f32261c2e94fbd8cda17b22f7c6670bdd3eee26c83c30ac20dd478dcf1b0a1d3ee60768e629bf308d46fc4fb785e6) (q (ReplayFast.packedGroup 6 0x339466f84990c22184a09bcce30ad6142c11d8c3503fa21f436b8683026e27e44ef89759ed625d41ae46d78ad6109c3cb86d690fb08ec3bdc207139d1b5e21389e9038a21f2275c6d7048a0b2c27582b70ef61e0e37d88e700ee220a3bdc77b0ad2320467f8d25080a281c17489e28ef734046418d27080a27ba375c2dd11c11b5e671856919c10b2e31e86470b4a14742f341978ef61e0c36b86eb0596065c1ae4a1b8d8a1c3470d487d90fa27a444683bd142d23c60e288f0919b233414988e493cf023413d48f59d52127a478c43b1119226e6578e29079d22363318f05079d1d0e3a1806490fb27a414b888a8c2b0084058461393d60a5c44641dd8976190c31e8aed03ba184c136826319de335c66484e9011a189c13b82790c2a2d3c1368263199209dc65f821d136118561b0828d051e14fc43e889b01ae08ea309c63d15da07741b086430c26279c30a835b19c213a43138ae119c9185631e864319de13a43138cf3143a18544c0851d1436165c502461599ae18f41b089e70c8e08c417282e7186e23c450d8dd50581184e31e83610c86185447a84e90c4e184c4fd40b7816e127a4edc12d040e0b5a309c4e90c262d3467248f58c2a18f41b0864319c20d6c47a8fad13d523d630b8d248c2b18f41b086430c8e33bc66b84e90c4e2d8c30a89eb0a3a287c16e82e913b623d45b8c2071d892d8e2748cf30c2233b25afc5af0ba92d662d78e9c96a7189c4fd49a380662d4a4bcc0511cb922061458287134521f6146828f0a7e0a2443e8e3b134d18564c28615052638ec4f5487392f22204149887296af277c149897a92f30a5414b897896a70194596c68b0ef118564c282951119077657684bb0c8618f46788b2d0c4e0d846958ce306b6077428e861504c23344046827904ee2d3e11d803b0c960b0415d80e7123a00ac0268de68c2b34b44f589e90b2e278a0eecaed19e22cb4671835b0c7a0d8432186270c2a09846688277198a08740ee89a28c2b338c696835b0c7a0d84321862713d618546934b2d89d234aa56cc0bf04f5077631e828915b20772576c63d0a160d845a7856915da09b41318ce719ae33241198277197e08f44d18e8f05162cb406b8c36969f18f41b0850b169e34046788ce304c208cc1ad8cd104ee331411e89a3051e2cb443a80d718852d3e31e836119e2338c5a6c35b13bd2d2600c807a965b00cc344c04316021a240324b2980a20e4a592c55f0f752bde78d837895db15a44fb486f8752382a0eec28d051e2bb41b181dd10fa0cac4374aed934e0cac4944ae58522279a570c61314392b76321863d1f592b660528e8f1d3e268c43a828f12f102e61fa80b895ab13847cc4acf9f963ee249cc949127124ce72989328b33137c6e843c988d60f2226ec4dd0b311e66328879892e7139c4b945cb8382172a4d0c42f1341246e1fe89668dd307043744679923619e2227c46f089d079621781e4959700d40fc4ac789b23a9255ac43b1eb9245e2398e908e5308e448b412982521ca2498c4451261234619188d0918b17fc4624aa983823be2544c1db1dd11e1e1b48786849307a412443cf8cc60f3a513c4d90ef127167bc8225046631024cfc3ff06f5259e271837a924317047a0491789d2178474248fb89ee13e43264799886a1e62459c24d1f811ef6046808904fd1eee27f83928edf191c248812b08461da602a81b68e53083416b46fb851e0a5c4ef46e988de126a36ac7bb0f7a1342358c5c51ca119e64598921116610b455a43a7816a15341d3457b8b0a16a2295c08d04b5126631e86430c49124e3388e208907073c03b809d01223caa227c161072d0f26214878b1e2212621cbc1c1030507ae0df8efe83cb196c0e387290a5505ee28581eb16263f240bd81e507920e5a206c191011a09c479343c98c92142c31f85ed07922cd45fb8b91045a15ec2468493180a2d5c3748fbb01ae2b921e4c491091e0f242e78b8d081a2a245c4845717290f262468491151e2a542148a8483d7079426c86d5006e0dec38186bd03d60f2448b844f01be2cc43b7822d1719113e36a84d912090f260f581e50daa136448280db07920f8606f80dd16e50f26248848f0b060f821c3c12f009e01ea0f5c1e50daa05ec26c803706f61c0c35e838703d62cd21c3c6d5091a124453e8431150107960f2817b0922123c1e48bbb0b060f8459280db0daa136c01a8387177e04d45c043c983ca0e5c0bd8bbf081a1b546334387845227120f2c17b177e0e5c2858b131f922eec2068bbf0c7e1244324850b0bda2e042e78a8e82f705ec5e5817b03ca2c9426d83870daa00d47e58bbb01be12342488fb113890e1e2bd850b1626120c33c8ad483cb05ec0f2822d164905ee1cb8fcb02f60e1c36a8037079213641bd86fb0cfa15ec119850f0ad22ffa1e4c17b1f962e321c3c4d9091a12442858b131f922cc45c68039045a07e47b88f6d0b8a2b840a5844e82f705ec1cb84d9070e084c1e486d5006e0dec38186bd03f22d021e4c4d9091a12442858b13168200e40fc8f710d761714347844f025e052c7bb8aec870f05ec1cb84d90c7e12440d4848f0a160e1c58982b7056a2d045ce836316f600e4116899f0afa03840fc8f7105ba3e7a1c3c17b09b21b5401b837b0e061af45a081eb845207e20bdc17b046607961148b1e82f70e5c26c857b0a16) (ReplayFast.packedGroup 6 0x10ec24285ad06fe3d842ea87530d1a135c307868097ff10dc0e380f91d5223da5abc55916ae27da5f7ce071af12d5e5f78b5697fb10dc08c81e51ec20fd447a4bef82fe2fba208c1ef03da2b621bfc1c717b21d24396869d087616b408c84111dce04ec1bf802f00c92fce093842297df15640cb89f6938b27141188f78969b2fbc5a641818c363b1c0c042f98bea0be2478c2e911e12fbe12f826b1a992f9e114821518912f8e11a821f044e330a5eec25f189d01a62ac80688f031e042e94bd988762f5632d849e97970a846fa4a1586823c224e1ca1513852f1e08d840e977f1afc77146898d1223d25c0cee511c5285645e82871429246e717849a90e70abc15f4197832e0a2443948dd851e228a3cbc8a7051e27e236dc65508ee126a331c3251b0915ae23d832911350f3e103823c8597198c75983ce827f196c09bc1c71ed610ec36d40698c7a15ac7ac84bd027e15ac09b8077059601a43a1c90f0a770a344804137859612f409b806904be09ac09f855f048a08ec27481fd041209dc6a7853b0f7634fc49180451a8d1ade3a18f8e859718f425e856b1eb20b2c09b806904be09ac09f86b7047a09dc1038d3f14ba0b6c51646b78c7a3d6435b823915b213a403680bf097a12ec25b864b01aa1afc2958e27123a05b40db80eb057d1ade122823b0a3a09dc1038d3f145a297416e8a9887530c240db42cb897a04fc16583a889a710ec52f43a980d20a3425e813704be09ac134856b027e0ea424cc0d704890ea627483a90472126456c80bf00da18f47ac8a231f0e12ec25b864b1abe035446e449980e612f425d864705ae1afc6ef43a98196084c269823b03fa157c10482770a761eec35b8d47170207e2034c56b01ae27dc25e856b019604fc109813709a612d431e8f59048a08ec28584e90a3a07f41d489df093227e43308207139e01a44448c5080d300c40fb86bb0d1e1c040328069008a1e5c6b0891b1add2ed625e84bb1e552e762058452973313d41c44b9582ea05b41ef4b81808a3862572c12d05ad27ae2978ad493cb0cb477149e1807207e249dc01b00f515ae2b5876c919b09dc11d4889807239b235bc031007231322a0c5410d6d1db643a876c90f313d47da486f89d20b023b6c6cf13ed1d2e0878f268adb21bc3c141fb837e0ca43bf415d96ae27da09fc13f02ba222209fc13f026e097c135888903f6089410a82270a76025401d8d33097621e229dcc4f04ee312a0fdc13f16e626c20cec5791f6504fe31e813f1eb222220cac4930a51061e0e0846f1d5e113a0aec63d1eb104fe44483bd026e065444489f7044e08a4112829313ca233418b815d027e02fc25d84b50c960744048809d03160cf40db8b81030d057618b855f13c2197c269854b13d6029449d81c115522b943a287470e9600d438d86a30eda07ec22785cb0ada1acc0ce815d0a761c1478f48cd8526089c112898113d6029449d847b01ae315209fc93b0382197c05f84bb0c96025405089e308f204fc24e88cd0e8e075c6ee86a3036e056c1cb49818c8618f43154195911218f47ac8980830f2e247714185830a06540c34b8d806a07da4c0cb5713012e063258ddf1e9e06dc7718165041e00aa592c19b03012b9623d8aa91c5e061a4f3c1e1078522262b5871c90e7279c4bd471d8f1a21cc4c08ae511111b0e1c980c504f5077602d8b24826f0774361871d026d2d26196825a8e3b18f47108f590e39286e52f828d1531080e27a80491436080a46ec52b1c4e237209bc6c301ae04da558ca5d145a0b6c487413790ea04da51bcab114ce0b7451b4a1784c6331a46ec301057d21e6321864b0c7a191c46e804f1ee51a7e32e869e8d8721e431e86c28ad707842b54879826e2e04109823b096a0ea426982771692285c43c804510ea032c4d14b8980ae08425c2cb8518ae08846234b85846a087c6984b7d846208746184a1f877a114a34fc1c50d3d285e5be8d0090f333341318d0890eb287c50b470d81161c3238ec61300761c34309864b00761d3c38e478d90f21e34146828f10e92e065a7813696fb098c6654b4f96e62d3a5bdca8d152610c44874b73851a0a244cd4b63986208846204b4f93620a1452e468b8d1601a25a6cd2104c6333a4f3c28f10ed1afe06089e68a1f13c458086bf0a1d2d266218aed84c630ca4bac65d038a25d2570c35d010a1752556c0431345287e147828d11291e662d78798943b26c414388a4942f22941458a5c93d32ad47ad48818cc63ada43cc8810f1a21e2344c02f0d111ac63588aac911b16bc08b8e1e90fb003c7e74137826e27da437c43b0866282a3c1c8f3142e10c4506477b852a2212386c18b01611b5e0e6888c87530ea402d83928d9f1bec44141378c7a04dc361c1e11eb215aa309c011169115ae2af83c2832f25ec14a8882826f07745ab81370f06065a275c4451e7d065e0ee831716ae0b2c2758137032e08ec24cc9f913be0b743bd419799c61e0c2b58cd909d2339410984d3047630d44fc855f0412065c72e83fd19b61bec0228f82832f07f4285877b0b5e17540cb89de826f13ac1658317026e0a664fc82e913bd04de274821319b204dc11c886f197a336c27a80490532080c34186c50e1a27e42198e1a8533109c02f8ce30ad6339410186c50d861c04367849901960a640e2835d0de237c4761449999c6)))) (q (q (ReplayFast.packedGroup 6 0x253219cca4f063625c2189c24d02d20ce41894a73869a09341548e88949b09341998272947f0d34321863d0c4e275c2d08e5294772aa46fd8ea690e721cc1604a2580ea0912102c597086a11dc4774049809208124b7c47d1d751a7e2d782e312de142c08b82e30d3e3b944ba4a1d888a054a508c3471c8928363b98618816f196c2d6842f016d27fe07983de93e70cfc1b049f1821e39a2439c33310e527961a5810f0581276e2d782dd12dd27664e8823a93af0d3456e488989ce22224eac0491731274601d807a8a7710d444e437f825e27a41bf853a8f5f1ecc16e87ae939b19841ae49cb88aa1a0a4e1c1f101de247232ec65d06b925564aa8a3f064629ca4c3c0e902290bd618e894a84970bd4125496f8cba2b82094c1291ee510ce21c843314f9242648389090856244248fc4e90ae913fe27f838e8d630f545f946798cf227a4358491b8cba198454c48ed885e295a3cbc08b011206da0e3c8ed0f2e071c09b863d0ab238843c64197832e287247ac055072523c65ee8c4291db1e5c2ac81370c7a3d645a74797838e156409b863d1c421e5c43a48dd88f2226a43fcddd10fe00aa3cbc0690ab2071c03b8575048905960e7810f1cf2064c03a806f02ca059c01581f1057114ee55a8a9489d7008408a43a5887610e4532413b85d210e409d437f88722a02131cc7304c6320a1a1c47b1236172a0e3c1c7077a0dfa0e3c343038e15645494343826e0a341a181c706fe0ef452d437f826e0d0c2ac8874868705fc1bf81c70ab20d0c0f0891e86ff15640e3837f074a078455e43a582fe04dc147837f038e078445f437f8c7a38d40f0837f038e18f40bf8c010ab2157c31e854b138625bc5528abf117a1a040dd848b0ca202d451d836106ae16bc08b832d074a29321bfc17f0687071c0f088dd026d071e0e38559121e0d0c0e3853b026d0d0e0bf8559038e243c0e38137051e21aa0e3c559038e2a640e38137051a297c0bf8797038f23b4275834300d2156447881c705c60ba41bf8a24838f23c410984eb0686032c2ac88f5038e28b247ac8f100d20dfc1a148f191da1564471cb4f026d13ae0348137068623b45b9828d09d60b8c511837f882202fc323837e89d704dc476828d05120d0c06584eb11c6288a275c069026e0d0c20888ed11e213ac5b948f1851a205c72948ed82fe0d0e2af8559092a0f0a0e3c1c717b21d243be843b0cb60d0a475c263199123a6135825f19151fd619a87f491c7071c5ec87490efa10ec32f83428feb0aa46eb46fb85c61bea3d9c7b305c61fd2470c43711cd222e27b852490ff04240a746cf8d9e0552433c1ed0475183e285860e810b06fc194877f010a15b209dc0f9038a0ca423e877f0de21bcc34e86a502751e0e3dd84248f03045c2d787808df7071c5ec89870876196c604418188fa0602367c12308951a2618e86d68c9707b40f882d282772c9409d45d38e6e1d5a2bac4f70a4115b632885970ba513ae3238298826f04dc2ac89f688bb167c05e437f840e0dfc16942bd9bba38ca09bc137077a0af222cc4eb16522a2215ec13703c21b3a152c20900b90a661038298826f04dc4fa41b9807e045209bc1b916ae192c32f81370d9e02fc20888e703ae01dc3f580a5012a028449e8ddd036e053c0ad80f713de11e44674299854a0b4a09bc137086e27ba09bc1b9026e0a6420e8069057a1b3a20ec9df05b6273a15ec411038e197c2ad855d0c8618f44e7811711ea03dc4ef87eb0dae134418b859f057a0aa44ee831d16a50f561b9837108390a665ab80690c8e081c16982d703e206c41bf41378532197c5ab85590aba01a44e7852113f22e0409b43c5939a37fa1a1c11711c604dc3448b5e8533071c32f81b916ae084c2ad855d0abe01a42a58647040e277c3f587e913da0a6437d89f906a623c42688bd90aea1d243be8ae5068627c21bfc2a50542394c0128ee286872ff41bf41e583e20dcc2c784d083730f540f289f50c7a388432f88e7037210c44f841b996ae1a042428e2b0372127c3a289cf0c7a0d842a58343065a27c44fd89dd0b62260a0f2c1e513e90e962fa815f1c3d07961ea855f16ae1a0431e8e210a96121432f81e5141a23cc4ff878313b204640e383570b62127c3a487450e5a1d4c20783c5074a3d6444543a5890a190c2a580b5074a1a1422e815b08ce28420f2c17f0cbe0f542af8b570d0218f471081e5090a190c2a588e911c2219c4758357023616bc0e580b5085e127c1d287490e8a1cb43a98685081e11740ad83c508ce23b20f2c65f07aa157c5ab86810c7a38842b681c7093e1d243be836106ca068c60981c7093e1d3424286430a9627444ea887f03ca16b41d283c508ce275c22c875506aa0cb44e546819e5e081c6f543d58abe2d5c31e8e210ab61574034864713b61a043728e2b037206940d381d306c227944fa865f07a927961c98019041227921eac485084610942138373093e1fa44f688e7139e220c49e874509a20d5c08b80b507aa1a140b089f28d0327e44fa86810c8e2d5c4ed863d1c42157c4738f59087619640e3849f0e921d143be871b180a304e1718c09826e238c78c8b5e980b21fc1d389d08d031a044fa4c0186860d82340c40b16ae084c10186590c8e276c31e8e2111ce04dc4e7460f85ba2d7a2eac03b00fd135e1528e9286ff2f643a4877d0e8a) (q (ReplayFast.packedGroup 6 0x299a119ccad07f232a2110c1ef00a20dc401d8d80843b08741198220843b08746288cc2843b08741104e8f898e3a3a761c1a705013aee19f892c9d6f15ec15c4ce18af20a7a110cc51197a08846704c5184523142759c09709d53ac604682729d5f348c67582b718f93aa61128b3c9d4b02fc1404bd583962f52750c6671d452e260908b889d3b04dc2b94e9192f6220c03088e69d1f094472a4d698a3231ca385cd690e1539ee26084b90a4139c6108805304fd39b601e804f047239ac03f8e970a4d398610382809ca316e47624e4f82be0c8c0c14e4d89223c2a722c5271d45390626084b90a4d0d1e1a38f0694e7162415749d793ae29ca71dc15f05ed22ce19988b29a6700f469946ad86ae045c35646338c660bea71bc67106c1349633a836096e70d1c6924ae195c22dca719c58f1ec50a76070829c9c5f145c28e84d08dd7131425e8520878b1bac1e24e299aca35c41f98c949c3f12fc25b8520850707bc1414e1d8ce615643264e1b8a3e3ef270cc5b905a90b4615182d084033a0c2b941ff84021acc0048de103fd1bae1ac86ea9bdb17847584c1781ae27425e1c5a31bd92ce659c8bc309ce00e460b8ec88e73178456e459d89ca1ce42ce4c1784d6305a1fac0df07ea0f462bb83d09c2719d42b94e0f8192336239bc4710f151cae39b872a8abb15743264e0b856e054a0b9c2b31be905be0b9816e9c0f073c0a84c6f89d21482304c61b1dda1972188c935006a0374637408585ba02120bac1750c120c426ffcf2d0c3537ee27d83949bf313a42d4416f82de00aa6f6c6650bd102f62db80bc9bd7121454046058c0218142684ddf802a009c08a44eb802213aa2ddc4f90b7613426ecc0db1391000e24584870005375e2018c028e2b00f478044818e2a1d0424045338916121c04385330741351e6ba8d4708fd375600d81149ba31bfc1ba40038e1219ec38986f90736000c1bc447f890e121423f4dbb84262cf26c0c08d005511fe308847e9aeb122c243852f073135be24584891ea935a6399843e9ac308b45654d4f9c9a3536243848901be0f326a3c7050e7934ce074802a9a6301141c1429d8afa0a72692c66b06c10e7e297839e9a2f111c62b46af83d21aba165c1cd059533ce2dc864c87730ee405f8de919b3016c66c4ce5869e18b266dc5190a26134266cc50707250c1e1838f46998f331c13e458b803203041088de88b0f162c2c3864c999f16ec326858b084933361f68cf899930fc468b4cc78182096a47ace5d09f623d402d8de8998b13f41084cbf8ca217d47538cb19bb2186a649c5810afe1932645c5f308e21862640c10b02263a621ecc31101ea182430183d897232e440db4c738b6a16cc2684c698ce238d2633c1df1c9d31962dc8b7098bf197c0e5849e98af16dc2114c5591f614824e3cc4f0a5113fe77a82810abe13fa0b3c66f08921292086c10d020e3a640db81671dd526964a4802b1d32013c140487b934a21ec14b89c698a308541128d30850707b414142a580de0a9207dc03503f237b407d4c4f847613f42904c4d89821482625c4fb0a4131261dd80a5015e19dc3b647e98fd21fac0154c41898223d2619c89d15060a5c52a4c3180a201f2617c6430c7215ca600c5190a2617e25a9c5150a3617e20bdc17b0019041627383f301be272207fc105000a03fa35bc0450ad2135411a86b695cb3d440d38de8934f13dc7c24927863a249a4c8c33f1c85255649489a70646264219cc33912a9267e017899e934311ac4d04a8f89ce2d4a2dec66b18010a662de829889af16f426b47f58c061fd2545c5c115c910be2178a8b152a10a45474c2b806e3efa5f9cbf318560b841738a22985728bc16c8a5e92330b9417389189843004c00d807e951710bc21a8a8a885f2a04542842f14f929ce5398e52983f01443dd4c138f360f9c1ff83e519652546532895108de298a604c37b08fe1cfe39f86fc967b139c59e4c05869a39ea5fece131af11abe29986af04912fce4cd89b305ba262246ac99b13660ba446a4be3808a2a925ccc1cd17312f762d1845497b3100c1bd4b998382253a5c0cddd1d152dce6478c9d07e2324a073c2c101ce0aea5b1c3f11c392d7e5f18be716c52d5e11782191a612d4e26f84d91a552c9626d84e109ce36ea570cae108120fcc6ba4ae19ad20fd46b148e591ca30a461583f1185d2396472840907e631a2472cc6507ea317a2cec5770b39238e2ac8e4111ca029c4714a8b88562a2a56ec4550896048c2124abf936626bc21789aa957b26cc4d7843b11a91d7640387b5104e207c40b875d0f9525364d989a9086a26ba472c0a711ca071c31e864712992ad663e813119b92a960188e1903f127fe6ee81568d171de4019868a91cb0ef4321863d012a239403b80d108aa168c552862704720cdc77148e58c8618f447285a30c4923962ac88e48b1f163c4ff4a2789c207e24f4c4df02b1276e62e8d9919e23624484c033144e3b6c7c948e58c8618f44728624863f24244a789df063e28f2472c91f04890f161e288e492972a6416e8a2c92132424192831b13b9242649e8319129523ce0df89da8d9f1b3c0a746eb878a1bac4794433921210cc542842d151d1ece65883f119510dfe4f4837f12191ebe3d782e90f65039e0738114954b18f43238a4f8b46179a4a6c5a30bd10ce619c831d0652) (ReplayFast.packedGroup 6 0x97467d853f00c1092601884e11f2e07da0f9c0a31ac9018e03182450685018e1a180a30a3e33ec6b286631b0a018c1358db280c701841a182130146318401881f30d761a3c35986d10d920dc46cf804506e6369c6d0859900c60a5c3f8824904e2350a2ccc13105b6329c14e82b11aa50d0e0518c610fb6089c67d40a380c2028c10983430b322224675835b19b91666145828d0f52116e1df88288687166432f83170146084c1b988810fd6222405380af1a1a34543d487cb08b60d0a440c28b051a1ea441480a507821f2c44088268b3300a400f8025002e16643e580af014a1fa414587a890b70dcc68684571a2916660af82f3062e0d0c3d480a70052007c01284c9002e1fa412d8b4c868706fc051821310b60a2c14b88891052343469083bb0a5e166441386550685028e3ed829105260a143d488290fd63ad474680a3100e1f2c18d827119d6089c62d491785160182467c29100c1198e18b835b1c6e205a29fc029003e009400b87e90cc60b6c17487f90a7e20aa331cc6106e2367c02287b5124605546da810f056e198c3e5453f804a00a400f80170fd216e45e18e1b105a20a429f8db290c316e470d485f8cde3b5a42dc033007230f23bcc4df0ef1216627381f6909338341bd4815965a019a407c6410c7217a2024c4f500911a1e43c86870a8d1f8e1b983e71b6a1f5e65c83f31b8d1f1632086268f6f109c609468582461a123d8c47b0382195421489171e22126a38dc8e31d99018603086af82fe205a356c7470d46393a350c37106e61214244848b106e1edc41984450b291a161b88373088a107a32fc373100e23fc412460b865a390a237c5bd102d113e4018f63109901863d4881701e201821cbc39710ba197c43043978cb2196c42d416183862232030c81709960094264801701620cbc3e5816103c211bc5b9860b00c21abc59c83970ab219d42278d2519e609c42678e0080c32dcc35686a110920184249844f0d0901863f183731cea1f140308c628d5b132c25d8ee30b511a86769885e8d0b1f8c14a886288df3b6c1388edc889f12ec26186751c890e5e0de83971c9e1f5c14a8812872f1a8c3a38aa90fba0a5442d416193221a040de832f1cd61a141cb88090fe602d40b085bd102905862428aa90e8e1d44351844f062e24b476d87b1101e0584356444f8b96113c76443978fa60e5c23785bd067e3b6c42c439782be0cbc01484cb0d020abc1cb83170d42233c07b82b8872f057c0de83970d461d1c24e86a18c9e27ca342c681037a0cbc73588371022200c24580b506aa057c2de885f0e36393c3508685022e3aec3df4ee38ce227ca76ec3731e72118c0d6864304fd3b6e1b98f3908c6068c31c83629da711bc42c4ec9901e056c79c4ebf9ea229460d38e7e8fa73b44554471b86e627cc31c84630d5f1abc23a847b10ad1abe3e9846d0fa11656091841e8a7b16dc1ea44f3848e28ea1d3c32302be17d41aa86530a9a02d4245847d1c9e29446ff86a10a7a1b8438d87530b2a3a9c75f83a709e61aba0b3c1db02cd1876191861c9d870dcc2fe84629cd7157c1b880c90759383e0d581a503251ce6333862b0c8618b4786857306e20dcc39c4e0382d63ce2699c3710a9615341d6882e997f10ec2188cbf108e16dc41f4cff86e20dcc08b81190ff932fe213843107aa20fa317c0c90c5d32c60e7810f03251ff63fe8f63107d2d262dc82d5034a38aa541c4b50982144c10047818b2e10e43c048d9867e3492461c8770516266a17cc7450dc20be2458c1cf1e9d134e2698900825b04b42e0812d00a23a5476147bb91060a444ef46ef863a08122e0c3b119b10e561488a5a85ef1bbc0fd412d825a25e473b8f371cd613ec1ca8df505460882096c2f700a20dc40968f37019239dc0f68ef51bb617044588ec2825b04b4028839319b21eec25f889304fa030405f88c11d762d2449648c19362266c14b8876917b048c22381529163075c0388725011e33fc74948939e6e1eec140487b876633621d4c3a91c31141e1508e18825b04b417bc0510ba904b610e8cd91cee091c77a8ddb025a170470781ed1fb20dc4283814d1d2606dc1d4815b01de023c46c82f7068b3b24452829114b90bde14d8445088e109c710892d0b7a193c18b887b068a224c54981cb14860bdc373874d0db62a6a449c8bd1182224c46182f70bea165c23b8cb0868b0a2414a88a3062e220c453889111520d142cb8477197e21c243dca83052a2272283c21d1dea376c09685c119b239dc0ee8e0f1fb201441b8842110f601f4283803d1c0521ee0eb8071036e03b404789a48a0f141c76988b08a0f3b4c10e8ef51bb604b42e0842119b239dc2838e0f03da3f6402883711a66076c0eb871d1d2609440f28edb1dba21ec21a8a929dbb16942f54edb9eca1a0a769c29505263b4c0eb88949da7087477a8ddb025a17042108cd91cee383c0f68fd900a20dc4699c1b7011e34cc0a94ec985260a5444a4ec78b0e0f7a761c03b00f9170628185c10729360628185b70729155e2ab8c1e99ff03bc0154cc39d860d8a1d4c2cd0751096612c855b1d7131460d3863d04fd2c9667d8d1507e631f2547c58307bd29d65928a8f1a02135467f4a67868a396244cc7bd1e9121ee44c887a9373073c0868152913326e414a8293113126e6460829114e922c645889b90522))) (q (ReplayFast.packedGroup 6 0x60e0c28183038206fc0de8843102e319c3d5418383f639ac3508185105e0e5c41583470a9a153c2a88183030a2114030879f064620ac32885f505de0d9c3a887930936186c6f9861d1086164c25983c10ec61eac145854283070c8c0af8182868f0c8c32885f502be0d5431b81838d4e060a0fdc18502be0d541a38cff037620ac7358061105e07ec24586f30342029c2ca4347830a0e5c41586510bea0bcc1aa80250992096c3f68e6b00c220bc0fd828b09161bb43d58753017e34cc75a8844830b132c25d81610b5220ac0c283230b2e19442fa861b0f121b84468829b057d06162fa882b0ca20c8c2cb861b0f221a9407b818482c33b0c40f8347104a127c41583550bee0ef42b383bb02c611cc0b085f7090e0d5441488210cb215342d685d30f15159e1a385670c1e31243e5460f85de007c00b84510d91159e1a38355104a17dc24f83bb02c60586243882b06e20dcc7b186850f6a20a43d487f90cb2153405a81608a7f0ebc40d449f90360ebc1a3439790560dc41b986d4868f20ac17783970cce14fc42b865b0ace028c3f780a70f5a072c24f87490efa183c40b834708a9183e41588570cb60bbc1b8837315ba112c3238f630ae6183c4004567922e0efc3d6453f872e209c40f82f3004a1324235853f015e096c2b3834f0e71159e17780a31a9234741338dca8a7f1f2c235882b05de1b443a386a303d601821cbc829072e159c420885705de14fc3e888f70e8e1a8c030847903d514fe29f8297051a1eb405387ee8acf159c41346d3878e2f1a2b3c39710560bbc28687a907661b4c2a6882f134211ac030853d05ba32bc3a4856716b11b4e369881e8dab16b42d787fc8da70e5c2fb848706aa20ac177837106e6268423584970e8a1d4c2d787f91ec62082267c37106e616b42d784ce868f07641a346d18cb61ba2364c07b00c51b0605f8e608d6b01dc745467d8b5e1ffa2b5c2e70ad5113e1b883730b5a16bc2274663866a3cd20fdc2e903f5166614b87a88a7b0dc41b987fb1ec620ca267c84b1ec6200221bca0d0e8d0f561b1881685df109c26782ef07aa1ad41ea8427099e0bbc29e843687ab109c1b88373099e107c0d283d50c761294177853d0f7e217421c85988a7f0d2440b44cf8cc6109c29f84cf10be209a267c4cf1041198e33e88208a7f109c26584bb0992130c29f86630daa213436088df10a610e441f46c18cc61f3c26484c30976132c36a8029002e0dcc41f811501f2374c65483e3194914fe29f8820899f133c415453f88621ed221bc4370a7d1ad665f87b88cfb10a440f46638f6a10b440f4599997e210a2cac0b50f5514fe21a87c28a1b0a5c03044cf8856207a1e9ce43102d0f4633285a30c4d0e7e3218626842f085c77042ef86e20dcc2ca429d835e19320ffc03909ce0a72024c1ff00920dcc66e8d651ae235f401c857d16c507fe02481ff05de0adc6ae42ef99ba09a405141ff80920dcc66e8d651c5207fc770429f84523b8214ecfab08bd012602481ff87a2028a0f9c4e713c1012603081f300920a6c0518063003e005c14681ff073e0a7414f82390b310a7602481f303fe0e7c031801f002e0dc41b98d151a0a0a74369867d0dba27041778d1f025e08e403f41ff86e20dcc0ff8d150a7e34120ffc4e7007207fc4f0439f86e6330469d84e7053a1b044f041f38146007c26182c300c20a2c14681f30f4a1f7c176c2111d2907ce162804903e6028c031837305b60a341ad82ed047234f46608d3b1a6a041415b8c8885db0dcc14f8d151a3e0e7c07084d9120a3aba14fc0a304ba0094264837309ce097c4f086b30d6a1b4433e82ed1b8a352c070857d053d0bb6051825d004a13241b88373138214346df8d45095e038414fc25b05e60a7a024c0a304ba018c012836706e20dcc6cf8da719f603842be83d300920b0c1628d39099e08e40308db104be0a3427784db1a86143448a875880930f4c67d83731b4e0dc46cf829b0146018c14e86d31bc619f436e804905da34e433182391b6213bc26d828d0a19198e031801f002e16663f087d51d2e01fa1e9c22519f507ce05181f307a30a1403041f387a215e42c8829b06e61f842f582bf07a607cc2718599198234ec4f083f1132d166603184bb098639b20f9c0630976130c0f943d3853607f416287d505a716e416943d187a2018c1b8837304260f4c6cf8da71b6208e469c82c50a7f14fc14e43d384260f442bc806309c60f4c1f8859b0ee21ddc36886bd053a0b144f08cc10472347a1e9c21300c60dc41b98dbf1a2a371401c823903f234ec35982c51bc201221e8c59105360aec2c8850b0bd60f4c051825d00c600941e881911e9114fe3698de300910f4e3f1884687a3035c031439f86e634541f983f11d5d0d0e244848707a507ce7368d38814707cc68680a306e60d0c002803718fa347442d8e7307a21c8c690434383e6028c1b983431a3a39cc42d8d0d06ee1be4382871f07a2002c1cf8d2087a30dcc68a8d0d10b6117c1e88cd5056a348a1a1c06303e6035c1b98d150146007c63e8b2501be0ddc381869b020204bc4e841f39ebe028e67d80a31aca08943ed40a399f636cc1098da106e2367c031852f09c22b540fa85690d6636c46f0823910f234e2031c4bb0986028c6d083430426018c0f98cfb048a14842b089eb1b6507ce0f983430146) (q (ReplayFast.packedGroup 6 0x7b4169401583da07bc56c80148047048c68b4015804600541e181ed03de3802011c0c90abe0a0a00ac1ed03de10447008023003a07b400a8c4900f608fc25e81ed098a08ec292402388221e9c4a4863d03de07b413d81a70c8606b4252842708d2191c32581f1062a008c3e487f70b62208c40e88050da611cc395878a804725240f68f3703de09ec32181ad003a06c4266802708d20f7c176883d0f9a06f40f681ef1c02213c3d081f104f606b44a48643062a202c79b88310822008c00a80b104ba0e9c42a829714222062177c5b1068d0bb63238782847f2d7c11f87d885b323ac67842c98c660b22149c1f103de0cdc744424b802e275a0fdc4fd047239ba0b4c4131de904f62ec85df0c9903f67be80d7112e01340258de6814710141f98d7280c713c426d821b0a21018601b80fd06f501261f3879b0f6e1f5a014c2650495009600b86030c0e336a00fc47308fa11e455d4017803e1fac01480171dc6205a00bc0a70b32005a00fc01700520a3419881fa802f00a400b81851051005e014806305b2005c41487a9003e130c17640179052005c03080250fb60a443d44025809200941b883731ec60f04226407f84e20c1a00bc829004a007c00b807f077e01ea03fc3a30051018e28f882880930184012807f0f820dc41b98f6310a20464177806300be05a401480a30b72071409e869d00921bc4409831917861dfc431404985de05a401485c500920a846a8407f85de018c014801f002e218403f4025805205a4177801f004a132400b8e97024220a414980630146218403e825d03ae3ad405f825b06122e42149c0290892209c40f82f900520484030850713e2201c3e5831b05250be6014881f0892209c1b883731ec6208472883971d2e048403081fd053605a400f8017029a052c03e8ae11d6a02fc2f0817b07520be21cbcc6500510a4e0b482ef11b905a61498029072e1b9440b81690f6a01dc1e487eb051a0e8c41443c9814e0e5a1d1c51f04890e5e14980290f521434414833d8cda147c751429385261ea416cc8cf0fb50a4e14980290fb61fe416c8330852705a401484bb098616e4149866f0f6a0f0422485250bd90a4e357802906e20dcc7b181690f6a20843ed88271d2e0a6c150881f05f20a4c41442f9900e073401482ef004a132475a824704b60be441685a3180a17f41e4882485f3073436d831d05f10cc63728816830b19b47514169805204bc0c2816906621b94052875c86630ef40c2419b8cca293a0c2c18500c20b943ed4185803e005c097807b00c20b6c3fc8207047505a60c2816905b61fe20c2c16905ca00a415082d3040e1f6a0c1c3311d3d05a640b832d1c6e00a20b0c033102900a6014819b08b6060c0b0871b0fd505860c1828d08dd00a60c2802903f6060c0b080af02d21f9a0fdc9170f5100a601482ef004a005c0fd844b0146097405841fb86e20dcc0c28123084a190431d8183004a005c315834d0161066e0b08806830b00a4177801f002e11543644029877a060c0b08029003e009400b87a9100e0eec4628829051e1fa20c1c82d0306207c238833c830707ec1cb83d5099612ec2d4881f1056165c0c18c191b86066c1e983a30ca2122c1b883730c361e243a985af030a3d8c3fc43d5899612ec2d4881f1056165c0c18c191b86066c1e983a30ca2122c342833d0be6186c1ea87890ea616b433e43d58306132c25d85a9103e20ac2cb8c191b86066c1e983a30ca2122c30d87890ea61a140b0882b0b5616b474982a110190f4e1b88dc08307207c41585970ca2060c0b082ef06e6204422788ff10ae17cc30d878f0efa15b403082dd05d20b9c40187bf0fba0a841038e8083f7060c413831707a60f5440f882b0b2e132c25d85a906b207ec34287af1afd07ee40f882b0b2e07ea1eac81f1056165c1b883731ec607ee40f84cb097616a40b0837303f637220c1c82d03060e5e2f9833d82c2197a0c1c82b05de20b440f84770306196c19e837106e60e5c7b187470ee6125426584bb0b52186c30c844b07a90e5e177882b103e20b423b81830e921df40b08397081e1fca1cbc2ef1056207c416847703061d243be8397081f16bc2b682dd00c10e5e1b988ff05de20ac40f882d08ee060c3a38773067a196c40085f30c36018419483270f8e02bc3f2433d90560cf440f419b903e20ac19e853f104e207c0b0882b05de196c41684770336060c3a387731916197a0cdc1610cbe0bbc415881f08ee060c3a387730e921df432d819b0a7e132c25d85a90be6186c18b83d5072e207a1eac2ef014609bc691439790560bbc1b8837315ba112c2d5863b0c8e3d8c2b683ad0ff20b740d383d4833714fc40f816110560bbc1b9883b101220dc32888ff090a11dc0c188350e921d143a3874d0be61cb43be87350ee6322c30d8317072e14f42d683c7081e066c72343978ca20bbc1ab85af0ba21d542b6856305ba20e46928816867b165c41641fb90420f1c32f41838cb6125a0b4c169067a32c20b0c81f072e060c1de837106e607ec7b18c491c0620ac0b0849b03c2205a24dc5f506b20c743d7849b039207143d1449b8b2e1944177835d0c121bc4238877d099e15b20c1c1830f950e5e40f882b02c2209c03083678bea073437743478da61cac39b41fb989206161de860e82c30584416418382c220b40c1847d103d) (ReplayFast.packedGroup 6 0x14c0da4619845e3b8230bcd9b08123b82307c189036917ee2fd860f1966100c652460f87d60fb465645fb8f6632ea04fc439013d17be06c83d28ac72d2421883e10ac516062c085ef027204cc63a45ef986a04d46124581956a30f22bfc5a90ba615fc2c0856f0ae206da2e9cc4d0b5107d627081f4801b00342e945e3801a17ea2b3c00d0acd15b6006856c81fb003407e413d801a04f215ec00d0579175e0068ec68b3700344584017801a005a2a4c00d0a9116260068a728abb00342ae4587801a333a26ec00d18a90436006810c892300343cb448f801a161a246c00d192511c60068eaa886300346794141801a0502208c00d11f50f9e00685ee87c300342c443db801a3d3a1e9c00d082103b600680ec878f00341f34341801a38c2190c00d1bcd0bd600683d2859700342eb4249801a388a10dc00d112d086600685e281c7003407141b7801a19320dac00d036d06ce180827e835f11342f441a986520b2a0c1c227154900360068b3880cf295c2188900808700c4021821900cd05ee010825a82033f4c08040ff84d6089c12440fb89fa149205cc6bd03e5007e17a895e801b02e4006801f091a12442d1844a801b123c24680fb001a18fc0d4836512a206d40d981af02f603fc2cd8b9106b62ea207fc0b9036a06cc2468491035206bc0c18e0b01fe19e41748b90830703ec006848d091e1cea0bdc0b90b46007a07fc0fb001a232207dc0fb07d60fbc322801f0c7e18ac05c82b715f903ee322801f0c7e18ac05c8fcb1776101415b8b06817318fc3228625003f003400f80b912d1007e246848f003e03ec235847112e103ee247848d003e25b423b896a81730034246848f0172258c4b240b9891a123c587400d8c2e02e47e5800d01f61ae458483e3160d03ee0c18341069e0294190848d091e03fc07d8aa714c60a2c30d40ff83060d041a780a50642183c45a40fb83060d040528321091a11b4457828b14c9003630b818301720acc7e5834f02f2123424883c7001a2c4c0bd83db01fe136c10d8fb101f503fe0d9864905aa12342478b1b16622c7c1f782c5147228cc2368a348173185c2468491091e02e430c80ff162a112c2e28af3057e3f1c583857715fa138c5a340ff89ba02e430c861702f21234248848f089a112c09785c501fe1a5c37f82bf07c237c47e385771775137630c861d0d2e1bfc31984dd168918ce01a8b448c3b02e430c8179091a12447d880fe8c33185c30c8407080a2f3a30ccb1508062bf22cdc48d092210ba26ec6cd179d0f8634c87750b3613742728b4087b7124424780db07b60f8205cc1a90c2e05e40d9863f091a124432481530bd219e46078b090922123c15f8b351f8e139401a8bf70172184460646178322060a1e3c5e11d0d0c860c1848d06420f1c30b847106960d3c50c4617878e060c246848f0696283a1e3c3210306123c1a5834f078d0c860c1848f06420d2c500432183060c8430b834b1411185e1a781828643060c246846d0696280a0c1c48f015e18640c18321078e28242368a00878f11dc2358a12864318640c180a50c7e123c190847708d6186c74f828b14dd0c860d781a9032618640c18321014a0f1c23688b50c7e3a7c307c28b14d50f1e31f848f15560c9c71a8a6286433f242478ba7173e2e945d683eb08ae1c8c5558fa50c222dac15a8bb0830702bc246848f0c2e0c840c18b9f0c1e2e92190c48d0922123c5058a0f078e280a0c1c6190c2e1874193832108ae11c40c143218c7e123424783208c2f18640d481af03263f24057848d174e18cc58c8617143209bc59846338c7e12342478a0f15760c9c190ce3514d9060e24680af140618fc5d28321064e292c0c18a648c3b1234248848f156e2aec1e38aae8c3722b423b88ba8c33191431f862a8c1f115c1f58aa68c13071434f46058bf217a217ac2f5129d17ee01d8f148bf316942cf83a68bef09c40c7808286ef00dc1bb41e783ce379479e4151878205422e9c0590ed117462d18450818f031c0154205839608122ddc28b017e21da2d6cb9518fd166600080090201165628c802509a205da2c9c63f0c7a06dc3de83c08adb0e9c2fd85208acf13f40f684e90bba175c64985638a6e0e9a2a8c02f1f45005e00b89b88a9f005c541453f802e3cea29ec017147d144600b8d688a1b005c7474507802e38ba268c0170c09133e00b85ba8403005c100416f802e05ba266c0171349132e00b8eee8993005c5a944c3802e300225ec01718e512ee00b8c80821b005c08644b3802e3b5224fc01719b5126e00b89fe892f005c5c04129802e04a224ac01710fd120e00b89c282cb005c0b24473802e120a237c017127102ee00b80ba88bb005c499445b802e3dca227c0171dd5104600b8e26881f005c72943e7802e3c5a049c01701250f7e00b8e8287ab005c72a43d3802e38e21e4c0170bf10f0600b8ddc824f005c09343a9802e2472015c01700550e9e00b84d085931bc437686d90dc20b2215ec0170f7a0af47a443a38c2215121cbce050a8a36943088da283ff0fac0ff43738676396a152c0c505490dc627489a685a70b4c5f343478072216219bc4db1ac10b462468e1c824b0494168407f811a01fa198c017002a3a6218cc35711190be60dd896e832f09740cb42ed8b062b3a169c22b16ad0a0e2d9845c847f0b6c4ba402783e2))))) (q (q (q (ReplayFast.packedGroup 6 0x266c36b89ae851f219414788da8b77156400a866d097a06da2c9c4e70db9159e0c58196862b043412bc3bf169d062e12b831503163afa2adc55b19fa101c681455b880a1024694431584ae062c70082071cfe014c0d881ad1d6a156400a804304ba0c5475189410c7219cc33383510ab6005c21384690409156e12b818b1c0239fc0298c170489154620285fa89e317ec2048e7c862b095c0c58e011cfe014c0d881a7035a00547518639062a091401d86c888d7180c1d3418b84ae3a8412b85591c26062a1dcc00f07710d8e72685bf074d0af644a86b90dae228a102c043062e1cac15e828b14b6298452f8a590be6081215ec6b908d5062e0218245031601bc03a823d04ea097412b855909e2005444c818f0579062e12b84f1048a010c12e818a836706cc1b1418b8ab2305c44c818b031e0d02278c3bf04ad11b666e8b3d1ac911ae45188951136186c235846d116901860308c2d026a31b2182c0ed1cc5062e182818b06a1126620484071b5d10b61ff840107f636e212bc0150086097424c8257047a09140f08209065600ec4e8870d1c4207642c943d190d60a3c487426391d2098a1b1c25b098e0aba195c0c907850c9e3a7834113a10c7e65b826b18f9095e24c8874811f02fc071808f04ae0afc2d18350811f023c34b411581c6045212bc0150602095c146c5f9057d08fe1468a2d047e2972146c28d027e288a178c409080e36da136ca5b051a2a4a130ccfb18fa101468e406780ce0a345bd406780ce296a11ac4c90c55053e0d381b10c8a053a0cdc01507920f42083c55b081e1fd412d4103828605240da4079993631640998d7a80cb31b40308d7a80c70f44320819a80c304e40988cb68087019412e80431e6e1b546f481a71e0e0434130808d047606b40838f48808708d4692804300c2097400a8261011a09d40328277020601e461b823519e2339c26f805700c61cb466b803707620de466c870319d21a443544103846a0974032826104ea015c031804300c2339c01b82771c2633bc396856107621ba466c84ef19d1018611a8d2504da010c12e801504c2023413a806504ee015c031823500c201e4621857109fa043410382090a36250415c83e1074e14dc12b81b7063e040c2e1410d8e5a230a081cce3021a0d6c098890080c309b412e8ea31c26199c396826900c200ec027873680c305e453a8d2b1a02310c0308103080a349a081c0370f0e1c0c7e2869b1a12040c0b480df1a3108d612e80650eda0cac0cb8209125a27441934065817e019414080d90c7a0d8c74a80d704762d3a032c3bf01b2035c05f80cb04c2010c30f8b4f04120f4c031806519ae30dc6788ce709be1932032c26101b202fc30f8b4f04120f4c03180d7008609b46218065008a338c684835b02623bd44808123029d019606b804304da310c11a8d01006613f406c80bf019609845a78213041201941e98ce30d1a018c1ad81310dbe0bc416085c518dd08d606c80d7017e032c1308043085a30dc6788cef046a15a44d8820907a6018c01786b710f633a2216c0d70196010c1368c431a5608d41d98cd91a12011453a89a31a010ee600d84cc865713f412e826104ea015c3b683610ce221bc2904327848a065a192c1ad034e064a16cc6410c72179a134c2690656253a134c327064a257a130c04304c20b62030ca751a02310c6958d21046a0ffc099899f00c21c0c00486910aa1018e0218c8304da31da02bc08d00ae3c9a021c26904d6018c02183b91a6e08546c48d371e6e032c2738687155a31721dcc04300c609ac134825f1a82362406584e7085a31742e383b917c6362a1dcc4fd04ee02fc1dc805b0bde185c2b38c6e885b09dc05f808d0076013c06a84cd07a603b46518d910e7608946af404380c609ac134825f1a8209742788f371a6e08546c480390d0e317436a85591bd223d42b88d8b198621e410185bb0d8a102c4a0868f0e02010c366812f085a11446c9468792f21a1c6c544f1811a005413a827700f2171c59e8d8880f300ec11c804f1e921cd403c406384d609a412e8d9904521ce479b8d3709e202fc14081c70b8a1d1c6f0875900c51d1e580887918ba307c6c544f184d609a412e87391e6e34dc6c480391b3213c411486e90ac21b5239cc73904d609a406b89da8e770fcc770473984d609a412e825f1a8209dc13a808d002a276c01d804f1e921cde4e88735839e0af230bc6171945015e0468321031a015c1e945bb8e5a16ec4cd472d850a0a1c44a472b94aa0a2c44e41078076069c06283310326041c4e8471b897a0bd236ac6d507851bbe15482ba8dab390c3b6426184c21b52195c32b14c11ba626c8af68dbb101476f46db828a05340da46d584da3342369c4cb03691b4652d8a2b05ba2a52364c2a7092200aa35cc88f114e0b7444a45e58bca24d2357c16f08cd120e3728f530a51118e2688462811f023c24146a789ca2b2a351ce1507451a86093841e8d3f0afc0f8848307521a5e07581b48d170b7448046858e6610f22cac2a908c3238c1a8401d8036007400c85130b290a76230829c8cfb394429384f91d8919be26884688cbf00940db464d826208c43454649834e3b62086c123039e0434392814f00ea132a322c10902220cc2321c1d70c7f02fc0da417184aa05c4779827e8c6f19a4252463383b6048c50e461d80ae) (q (ReplayFast.packedGroup 6 0x10c74e445d896e14321eac01508b90aa600a83d48383180c154417183823822060c0c102e10a9608f82a48967122479842e385c61e021ecc16d07b1088e111850e88b7192c22d4137808604da216c9e312fa0a44442407987ee01e2119c4b3085a08ca080c037020112ce6d78db5080e329a24ece1104a6079212bc01504ad01e61fe8078892f0fbc2a88dac891f26ec4ce82e911ad120e32584b281df03bc0da44738a2619b4288860488d724ac4da83291335118633685e6886f04240a943df87be2554194831b13310f7e49b892712510c3e153830c85530aa418742f7952e256452d82f712b23a9c52043d194be10d452a43a9824e10821d2c31b148d095e1ef8256873b39f42788da90bf503b607685d686c7195421b849c865727e44ef82dd139d0c9e1b181b6863f19b42a743159712190a181c09d186a087c65e409d842a089c1128c468123024404e802a85cf314c1138cdc85cb010c15ec9ef11c227d20ddc9ef13ea10d44fc409f8376027a089c10b022600aa156c9fb065224f2145c641063d0a2608881090055071e0e3890105ce2442143c9b5135e11ec495428582de1192024c3dd009109b615782b884bf11ec4ab423f85423a4a102c48d0b51074e25a84c10b51071e17582e514bd06563238e5e831f0f0401580e302a5061e29b81b6821b19b42a7892f0ae6179c2a985f881bb347c11b8c3c80d301a4488868b11f1023e2c682ba80d33e2416d82e9145d019e48183a514e1019606a823e8087019408680dd0086019c0ca878c80cf010c4a3818e80c306c473f4043830e097408680dd00ca010c047867106ca071c1448205132a074c03080670bb601fc03481b6840b03740328043021a061c047867106ca071c14481a70032023435f825f0a020ac45a4406181ba0194021810d030e023c3388365038e0a2412e899503a601820e3c1a70ce2005428c85130ab239fc6f485630bee003c662408f830e097408680dd00ca010c38e81c70ab202043de899500c2023c0334187830e063c0f0845483a71d3c24741c7838e0a2c14388d2838f0194434828510c9061e12e804300ca071c3de8995021a03742948081031e19d40f083650346069c0e98e7f00fe11a40c3418f862a0376032825d031e09b406e84930ed90376086826d031e0194021820503c20ab406e83c2855b01940c783d104ba010c032832700c226540c884ea84db09b40f0820484db010c102832d04ba071c0c78065021a387c195852b04fd08160c7806510e9063e1dd810d031e08e4572851f040909ae2048fd0840b010c12e8e011bd2030418381b1038e0ee4032801511320c9c01d801706623b04092842700ca010c1a78204831f0eec0c78f51034e39fc0868ae5034628544a3825d0a3e146c28a8065002a015c3378455030f010c18b80611222231c486890b0cb6061a0c7c10d04ba010c032851f038e1ef44ca826b02aa146c28a823b0c92081c73f804304ba01940e387bd132a063c021807f04ba01940e387bd132a263c2138015021a142c18b8571036e19bc2d582050e560af4312828b0b22297c4a7879d14b509ae086851f08aa010c032825d038e1ef44ca806100ca2404145886a84af14e41d3418f831e1b3a032c10d04ae01942414263807e055212bc06504ad01a6034888a84bf1754033406582fe019211fc0d101c60ea20d9c0a1012a125a0cec4e309ce27a4696419789d2188426e4079885a32ea032c01500ca075c03b804304ba01e401f81910476082405f83d301c63ae401586470c7a01a40e3840f08c2022c1ce81030bd101e61df801500ca075c03b810d008609740aa86490d8e11cc35a811d0476082c03c851d0bc211ac15f8595081d01e60e385211d721ef42748078831704c408240dd9cee157c047c07f0a9101e60d982be80c31604135806100f1019600a810d00860974052809500ca08e406a83a9047e145c0478ad880cb025405280a103160054086804304ba019450f851d08d608ec230840f04ee0824156802a80cf065c12f813104c501960c583bf01ba02fc27f80d9077a1d0c0338b4d119a010c5a6807f017e084c065810d1d4a0b2c104819d07a6019206ec25d038e0efc109810d0086387c05f8ea51d720824105852b0a420bcc18084e9077a17bc06e418b814a005408680a1012a049c0c5823900da035406883a9047e16dc0768893084908fe12e81c71d49062e136801501420254093810d0086097411f85e1031611ac230816d060606e415f446b8a3a176c28b82f50a920d4430186070a0d09b600a80a1012a049c11f8c570766336411d423f877a09740e383bf00860c5c50d826d0e863a9410381fd047d0926124846a863f14e426740dd86fe03720cec26b033a30f40228d04833b09ac4f48cfb134630f206ec31f0af2373c6908d570d4e03740ce457984d633546918d1d01ba15e43ca875b19c10c9e01d870d0c260c9a2e3c6db0c25170e333857284bf170c69f825f19c5170e1358a16891f00ec38685e284f3123c73140858b5e02120cbc8f104d62bb20c5c0d90c7d04360cb82791d6a062c75f810c8acf069c32286c6851f014c10841978316065a144c28f050e0a2443643b980320ee213cc5c70b8617cc13c8e130acd17ce2f9825d0086170c1968bbe8be7170c0c582771c26065e0cb85c782fe170e0c583148b7f) (ReplayFast.packedGroup 6 0xa9c1ec44958a0a2b720d9c0a701ae06ca20ece331be906ce20e8493077e057443381d7047606cc01f81430922082424a441d883a0efc29489c509a510760bf823b03ae10740a18491007e034c0718867041200aa20ec245077e08ec27e852109d2142c21381d71d161b1c16082bf02460c5c1ee839d0c250dae20e836a810b010c04244798c0a11e423b89428c272954514895711e62a12303ca5514520b74542419d953a298416e8a30810b27bc4e789df13f224f404289fa82b306740ac4553880a154a0f6c1ed00b600aa302ca1908fa24fa301cd670146325a2fdc5e10a5117de5458e510895154600a83c90aa10c9e193842482bb010c0ae40a1812a02841e045f3840e3cda2adc55b18f103d600a802b01ea02c213ece7f051e09f22f7c77b14090dae4f186d714050da61b4836b1b39179e1f78d628a1318ec28445db82be0bfa2eac1a7036219140a9450d9d6e0b0207ac4cb01e9041e0f7810680f3109c03c44c5802a143218fc4c5063d117600a845c8ac719c42b1428b8c8e0a2a0cbc623032d07c60f886c88aff13a42bf44b386ae12ca1afc36118a20d7a2e0cc3f188a100c61c417b82f606da27fc13704f9120e7a5820f0c8e120a13bc20904ed11be104846e896b03a43504417802624ea076c417082a03b2233c16f08cd0eb6127827a875313ac4c383a8818f39dc063439189fe03140648390818f031c66c84b50d85089e1138888874b06b41d6427b866209ea13bc27708dd092e1258372868b0d144604329806600dc612415183de082c13b871a8153025c05481cf089e0542179cd8f1b0d031e73b8cd90552310413d401f803e0e9419482f30646007a061c0c3018d142631e85088a8717042a18ccd1a050e961d28a608b8334a46648cfc8b7f33b47af8d86864f18ec19341c19f82163c0e04589801e37522a1c40307d6346a193c6410c8e0c9a17bc2f70a8505ee29b830b02f616222dac9af132626d451d892a88cf13442334433928a0b744ae41118246161a077c0ef1bd901860308111086514ee1e4862689ab00dc7ce42238cce088a173c10f05cd123e4cd89b3131226d44958085135110ce03086491bd1044608481110b5510764e98a0705ba278a173c0a9012e0f0473441f58a8a38540fa42df80261852156c0ab01320f02134c14304af1244793423584d20ab2030c3bb00c1088e00a8234813b132470b4061813a061403041af883a239a05bc5b504ad0276030809d151619b405b85b9035d02de28f85e1016d027617380610a3e0b7c03082e70a3e088c2198317013a16fa219c0610a3e02dc2ed80150ade152420085e1011d0b9e0308ee31a4a0cb42de8c6900c2147c111809d00860b9a047c08f0bc5090e021888280c301841218455016d018622a80608857061c29540618476018217bcdfd06f10b466b38b3d19bd088e213823b016f01844978c2f05a20bdc4a38155016e01844978fbd05ca3a8c333822317e604442ea42f780c224bc61782d1016e01844978fbd1d4619d433381c704470b945fe85bf062e3bdc2b940b780c230bc49782d1044601844978fbd016e10bc2e08f3e84470eec030892f1f7a271455e40b7816e0eec030892f1f7a0b9411182f705ae06947a881c6844701844978fbd0ac22e1455e8d7918a635ec69784d504450bde46c878480c30eec03042eb88661a0a10fc48f1232241c1758a68819b12346fc406185ca018418a80cd09fa0bdc2b78e7f0af2087a214c8ab085222dc21588be85ef01840aa81090222033427e8b8902ae073c4a3831505ca179c27482f707a22fca17bc4b905ca1a0c17b83d18ab2140217bc2e5129a0efc73f8a4d048e178c1a682f707a20a4429d88a68bcf3a14066c061016f0c546f44061802a0b9405b831f019a15bc10f85790b6e09cc15980611c31178e15d8f7f0581087e3368015101e17a421885e30a21033605b801505ca117423940b785ca23640e3850b077e0dfc3418c530a4e3a1427d8d2f1ad6087c4d98877135e033405b82028bab15647a585d48bc709442db45d588b6008423745ab8ab213c221ac4e10d4607da214c435085222e22a0c54103ed106e6ac888919ad0b9620d804305ca07840ae441b87760b92182c41b060915e60f785aa85cb0b94269c04312f5095e32085b304ad0c560d38e3e85cb271417284d30086027427e8e49062a124c3dd44d38462010c0dd42e792fe24944c2897702e33b440b842e585ca010c4bd823185ce134c11882e686073d7c6b240ed81da06d204ec303013a2df206ecbfd01ba08b42bc45c9865a34922dbc4fd1ce116ae2fc82cb8a6a14dc165459581d60aba2c6c6ff0b921a122c0c0e303710406080870300123e022bcc22b18d5134e1128c3c80cf134c033407980f208ca2b9c9b513360c744c9455387de360a266c3ff07ca328224bc081014e30847ab803b026e1332077c621082103ae07580ee873b0e742fd8407092d126624c8ad881db0a7407645518cca18a209ec5370279153e1a680628a7f16e422d417784a605da186c47908ee257a0f1c33503c507060e08b9506190ca61948a3c8a7b36147af8cea855b0ab44ef450f9eca2fba286c40f0501071e0e388d48a033d2c2374499809e02fc28044018cda197a171c65105c50dde2008498852710141bb424b8526092a278c9490a7d137600a853c899f))) (q (ReplayFast.packedGroup 6 0x8ea075c0ab01d603ec122806f02a503ee0f782cb0b3e141a075c1ef01d6178416584e908e617e407d84f70c1d054e04681ef051103ae08380ab010a09c412e824d01d608744e28275009e051c1e940eb925a0f7c2e28167050e36546768d9709b635b2055c0eb0156055422480850bc2091408389c504e224b409e40ab810a09c415c81ef011a00ec1e080eb010a01ac0bd81530bc20934055817282f703ac04281a7029a05cc129830b054e00ec04681ef0056088402785a50bf212f42f685dd0a1105ce2c2803b01d602340f7817300560abc0278e5082e703ac042806b002616142d283d481d7041c0428271125a0974097808d03de143415c84e901d6076c0568173029a05ec109806f0056036c15382a301e6061c725892f003e18ac0ca83e90bca335c6788cef0ad228da0cacceb1b0a04146c64187885e007c29e417b81d6021408381d304e2143427481db011a02b40b982b9125a04f410e8e6f009e0b3c22d417384e224b412289c5027b0a1c138825d049a0f7c2df40eb810a09c428684e9015a12e415c806b011a07bc1e08bb503e204f401580ab01d504f600d806f0772013c0ca82ae820f02bc04240ab835a09d411e8470810b01ac046874b011a041c7d0852b00d602ac7a4813d0b52143419684d702aa109c042413d80d602340558f49020e3e8429581d309d2091409e832d060213a4035887d138a055421381d302f608440b98341089505ee740848e827b01ac0468f49048a0554213887d05720a841088b5f091e076430586ce8157041c7d0852b011a02ac1ab8335054e0ae2083c08d03de16940bd81cf055a0cc4087810702a604f412d417b840201ac0468f291e9205542ef85d902f614d40c3417b8b4a167c0f785f9081e15740bd807f05710b5620282d4847f331c262420189260d4417a8e51040205544308540840308fc17a835105821784336801509ae169410043518b720bd43368e97056a043c13485e885eb01ac17a423f80d608fc17acc650e3908fe09b8e97056616e411f8e51002a19b423085191d360bd41a8806b021e073c45e8e9707ba16e45b8839d085909263208248802300440108120875b00441d6447b839e1b4a1d6c021075911be0aa8075031d04961a685a30581048623784f080db2dc4103864704760a04092806c802f048400b41a988f606a21a0c1db0d8d0c262ac8e2b0a062942176c41305d907c6184834103e118f6035814d08e118e62ea8de884d7036c13544cd892e01ac00984cc8c5b0f94770462b8c56327a16ac40305a918ae6468ea918ed09ee104827a8c5301bc03a802a8c4f104c22545ed882217b2312c4131f15096652a825913510dde119837700f210146e6462380861eec4bd460f8baa0a02210c22b139104a620a844a80c7168c0314027804e04a21b6c4df1c090c3e334842082db05b4187408180ca02021b4c36d06d1158e0c6860e8753377c1d440ef8c4603ba281c1ef0ac510862fe862480c70d3403141298b7204a2173c05f05cd107e62782448727108420f850307251886109849688f324f423c8a0908f6280a216c043085900b601680b08c3f0b0430dc2891e89185e2a482e48b570ee46fb44cd8b560d1216accad190a3aa464e41b183620b5414741b780560034093876f036d0f6e33685e887b329844da829111510c164e8804f060906e60a5841713a211540dc804d0096075430740a9802a02a2198c1cf0662043c0a9801505590cc60e7801507b60cd408781b1088e02ac1ec833087b70ab41ed44a38aea3c8a031c4a300c503560d381b101a90fa626683e91b0518560d381b102a5062e115818a8c2713ec302c4e91f0914a62948e8500c113962728031045607e22e9c0651861174601e814b130d164e11c8541809e1bd2134c14900d609a2149c06502960202080c405005e040414942f789be0bda29dc45506fe337464a8d650b2635da265c27504e5128e00a86650a2e147429d44518c761f121e4c3bf1d0a0204030438d86fe272a102c4e10a81064e3b5834f0c5a31242e882050ed6128c1a781931e1a260433480ab002a132c624862b035a18b4707844301da10942d38451071a0f222c0c03b01ae11c225dc73f06f50c1611e8496840b02bc1de8099040a00fc00a812709760c82102c1910ed618b462485d0836f108c20f863b0c8211a42eb40d5807a054a068c3050369025627481b709920812039cf3711e901b603a833080cb01ac24b80d100ca147411c806d0b3e1312036c0a500d6125c039809500d901ce03580d101aa1602036c0d501a21a7a032c095077e1bac035849700e601b4015823901a2035403280eb077e3a9448f82be8b3709c42f1450b89d2174a24cc08105c910de1f58fa8873f147c1dd842e80af09d402b435783de0f0412d83310b3501f62f0857e8027004c00d807c84b30a4444e425586ae0d4c51141e792b621c414b894e83af17d425941b38e3e0f320a0c9f51136277a08ec04302390306060802a823b01ac050c9cf13f227d409f88e68127115c0f340778c7a0e7a035c0a500d501c608e843680d7075c050806b017e01c40d98015031e05040eb80a100d602fc03881b3002a063c010809300ee3c4c24c825904aa14aa049c01501250506045814082af010c4f740a18366029c17281d702ae219c050450593ea277c0dd86d687b3) (q (ReplayFast.packedGroup 6 0x19ec37c8003000e2fa2001c7090e26122c243800309520e62003cbf117d6137c1fb83748003122c243848902f20b2c1c18381000e000425383790df21c141cd8adb0b262d4219ac6b30e0a07c2156cd750e1e151a0fcc1f9055a2b4c0bc83058e121c4c0f8c1f117910ab60fc808317922edc6ba87110e0e0b2c6b78b4b0e522f12153c0890116171a0fcc1f909b20a9c6b741f9855a1c2433d87130df2151c59f8d7503f10ab62458487091205e416583830702001c0008041094e0de437c870507362b6c156808316761ca458b42ad9b761bd2153c67b00061be40fcc547165503f615380fd03f22bea07ec2ad01fa0a9c5de848b01be353439387210d361c1c1658b4b066a0c145e280d7070a2b4a182c2cb1696122c2448335178a0c14277812f0b320e2219ac0830e522b4c5e48b7f02622c8c2708420860b122c5e28385060a2b4a156c2a703f22bec1f78bc083f303f41538bbd055a038439387210d7a1c1c1658b4b03f20d0c19a8ad28687020c2458489008a31c41c48bc509da13a42f0852106830eec22a41f9891612240a58ad316fe2c8c022822b00620e2425381f8855b0ab404140fd854e03f41f18bc081fb0a9c244848506821c84383873105960d0c57d8b4b01fa2b4c21f803b01ae0e1a1a1c7210e0e0a9c11fcd6f047e2f121a0c2a70916121c24483cd0796002c00484b1095e0e24384871307422eda187c08315f60ab615a8b6c854f122c2438489055a0f9418783cd07960014153430f8916122439087170e0e1bfc1c08383094e1d7a156c2ad07d6300c15683eb07e60d0407087270e421af4383830e86832c2c04182b516e90bb615a8b76855b0bb437c87030cf61c7c35e8179059635bc6a682ac85db121c24482ed079a0f2c002804685db1c9c39086bd0e0e05e416582ed1ade0ab6156830f9ade0b2c041830f06821784394806503722bd21a0cb0d16b60cd606b8f8c861f0b2c0bc8ac90442020c27485e11d0a2bac56282130072289a176c7210e0e0b2c0bc87270d7a020c0a282ad05da2ba456484e90bc23a14575821309be2b2c56242ed806e0514390870705961c9c35e82ed16b6013c59d86f509ce084c56542ed8596164c1be8b5c855b2b8c5aa8593180d0a9e00484ab10920e0a0cfc3ff07ee2c2a0ccc4131f860eac176418187e635320b5c48509162a7c04185830b2218d40cf81990c6205ac5ca896103022922143c6cb01c102e605c871883030c8c0c0426b87f603f211fc48b09120b2c0bc838316962b4c0208239007a37da110cd6f02f22ba2070c57d01c20d0a10ec4d906f5085e2438485080a00dc26f8c08828b088456340fd89121214099870b02f1020e04180fd028a2f2459182170d6613945bf42178e0a07c66ba8bb6828b051407e80830806305459b81f10d661c146ba8bea83e313945c9414583e203f401982170106138c1bd87030d7a139410e814518290876041830f1735085e0418b37061e2cfa0f8c0831792085c5e040fd810603f45e48bc103e2085e6a38bb683e303f45698bc10682020c1fc840707da2ef457d8217177103f61a0808301fa100c1f881f1050e2b9c5fc82179ef61744025c04d0096158a07ec0fd182a2cdc01c814586022faa07ec08301fa00dc1878aeb055a020c01b830f0682051460e859316ba00ec10b8be1066a0b2a10bc341002a121c2428f4d00a237ec142807b088a2a9a0a2c03b010600dc1878015054e08fc6058be100a201ec0978145029a1244135802a81fb0d0410b80fd06a20d5c01c821c86af020c187823f16222bac6058f9b17c10d460418c1d167600e418740fd8682085c07e821d81062cfc5998af1158a11fc7bd8f8d0e7a014458b867b05962c9a07ec08300720c3c5888aeb18163df42c980fd00a22d7412e8be11f4e1bdc165421781060d445758b3f0072087460e859316ba085c5cd43518106138c23f87411ba10d06245848500860ef41d980a713f90c3e271830e866b38346f8430f897611fa150c08d05410c2e01980371585099e2458489090a10fc39787330cf61bfc13343019fba35d217dc48b090a2a041d78a7685eb122c2428a9e8597122c24489d4855b302c04183fd091212144b386ff0e6610f42e68b9a854f0ff410e42a196ca14cc5db428787fa375a133c75f070508762448485043908fe4b382219c1a35ba10ec58d12cd086610c8ac5046e2cea10cc22d04562ba205ec443017907c620184091615020e0418c2283df35d46f2836c8107020c5a1417989161224698408381061acc3828d7517e9020e041803109c2010c7c8408395de2f345fa803b01ae020c2458487091214bc1cc87190e221af43838347042630c437a8be50082013c1c484f516c1020e2458487090a0974133826f16d22ebc5fa8083032214bc0bc8bcd18360e6416a848083a71c3c6ba4195883a113208fc01500ea01bc23d40a9821e381c08f80a8830f00ac1eb86ae82af029c0ab417b8b4e16841ea417389c23af209ec20b047d041e0af82fa81f703dc31940eb81d60dc418740eb894217f4187841109d20862055c189022606340064085998a018202ec08504e2041c055803f03de02341e080eb051203ec0b98645125a054c4e2813d1512076c1c8849b00ba109c107848e82e71914496806b009e37a41a241539c8237e207dc0ab03de0234144806f0412) (ReplayFast.packedGroup 6 0x2de4359871f01c20c3a01bc13101be0fbc4e44029891612242098a79075e112a006c00d00060004041848700522e3c5688b8301ae01440048b931efa2e1c0a68af9033210145cd8b8b0e463532014c00d00060004041802915c62b5c562821915ce07cc35d87011f5210dc2028adf1586160c4de4029801a011c0018029166608b405c800317d235d46054029808e00340008029006e2bfc7be814b0096162201bc047000200340148b27066e1aec3808037080a2f6a01bc00d158e011a014c0d7054e005401d808300a230c40048f7d0056084c097814d01b6066402c803700aa39940144059802a00ec5858af1160a0fac11f405589b20cdc35989c90e0a10145f58d751829011e00680030002301c5ef8ae91676014406b803b09ce30c46088f7d00f600541538213161a04bc01584051bb10036000800715a62ecc591805103e23df438c8afb16fe1af419b8bc480170fcc6a78786800f2ef4001c0470006022c02a8ad1026a003402c8ae909f6020c274800707fe122c2438043044a0c4449a81050bca2b343598adf00160794382852d07422b6a045c003000e0ffc099814480b30154001800707fe022c099829f1589015602a800d0006001c1ff803701ae002409780590117000c00383ff006e12242428fcd043901665f683011839015601d800d0006174c109800707fe010c4b980478006001c1ff803700532cfc1808b2a801b0004001800707fe2c9c0a281351705001e0008bb30006001c569803b01ae30c402181f10e321af459182131269001e591800316fe08ac02183351269000e0018afb000600340c6800709d6051c1508b2315a62dfc38c803104561af45138bc8800f063402a803f00d6051c0ed8015000e00ac0748046800f001c02d8083008e01842c18e6707160f0a006c003000e00a400a808b00b20624006844e80b3000c014806b002a00fc213808b0782001c041825704ba2c8c02381f10b06399c4c680e900b22edc3828bc9036e00ac3b084e101ca0e2c0b54047808e020a045c0830112022c3928f750916121c244848508ca2a841d78ab2805300a404c84ea805300a402ac083007e261c023cbb9056a2db414381f08053001c00a80aa800f00045d94003884e000404180030b06001c01f8e67008e015402c84910052048c20c8ba10322261a02cc03f010601542c18e67002a03a401580591c5a01444984059802a00fc02a8987094a02ac31d86b08053020c2c18e670002122c04682b5092210645938b6f16ce00a45e8405583b607544c340478106263401f8055056a011c0d1818d130e076415b8175090a3ab419c8ba317560ab45904055802a03a401f80010112030c01582f500aa0fdc5ed40478106160c7338047002a263401f8427000201640d5808b031205bc190898704ba38b40288b2717b60fdc78740598106160c7338015007e109c0008485036a0344392812b0832049c1d483d3164e2f6c759819116ce0fdc5d082651405011e074803f00d6261c00a8189031a024405d812b0369001e0038047033e37aa023c48b076e0162003c007008e2b0a02cc19f14ed011e5818b110083074c3bc4007833e000457f8009025e051457840038002121c244848500062c1457f83e5000e0104004812f01fa10fc00281b30e5d01060018ac306162c1407e813915f1002602889d0800f000c58283e500022bfc0418489090a0efc06b830b008e10f42e28007161a0a7c578400789d2312a001c00101061224242804109ce034c00384e900063ea437c86ff0e3e1ccc21e80590b8a032c1df800918962f4a004c48709120f34004818280b30164001c00301a604e41f28b8a80b30054041800709d2000c0698139008200fc0008487091212147d486f90dfe1c1438f8733087a171406c8bd309f601642908e5d08ce0ed454840d98916121c24483cd0796002c25883a1170d001e00180d30272001c5cb40d3800e01040698003025e086c1f2822081a7035c1df803f0002020c5748ad709d2036406984fb01c6149411d81dd0f7a07b210dc0390436099a02cc01900b1086e0008f4500a2086c5e9426795b60c04575405980b2015429883208437005401f821b047f0004245848709123ea437c87050e3e0f3400580db073600ac0288bd0844300045e98adf17f6019402881f9843605e600a861a8007010401c80fd0006051624484851f9a3ea207ec489090a0f94023843e8083001c2138489090a2cec59783e500822b140198047087e04e458e4047890e122439787330e3e1bfc02383ca80830004593803f008201444bc821b002a051c1d5818e800f001c59783e505f5010600080d70e2a2c9a003c007007e00e402080fd0c4218b207ec00117a60144792404189b21224242812f06f21bfc399843f08820f942e78b8a800f020c0038adf07ca2b147d486f90e3e038415a8acc800f136424484850066001c1bd86ff0e6610fc09c86191639001e1f2800387ee2fe2000c001000e000c1104007800203f42458489007605140038bfb161a03a400a80030706010410d802a800f35bc001c00703f2000a0a2c007000207e40bc8c07028a10146014179800e00041ff81451676001c1ff81450002139c1338135172d001e0008bc5060a35ba000c1f900022ef45e081f10e221c1c165823f16962bec135859315a500060fc80010007)))) (q (q (ReplayFast.packedGroup 6 0xeec0188c7b025201e2018c02d0086001c015802f065215640028515002a15847ce852d0006199c03e400580860012017cdbb000d0016017802b000e00c403a8159000a34b46218d09080600cc1bd86f90e3e001c201851507620e3c688840b082634642bb8457079500162b08007006201d401783bb0a3e05640028033008a1bf43b1836d0746344a022c37b00f6150c3138d0a800b0eec28f85610056001c01880750ab2056428d8515000900be1dd851f0ac200ac003803100ea15640ac851b0a2a084c0228087000b31142e083a30ec21d9438f870106f637c40028c2500a626fc01784531876102c1b740458056001c01881590426310c0228161025e020a03ac3bb000e00ac0188c3f0a3e349c0ac82130ac201d46838087808a00cc1bc82f702c21be4256812f0cf62e7455c4075800e00ac0188c3f0066349c28a856107620e3c68784130a863efa026c2d512e500c61098889000d00be00a80e901221152003c51b0a2a084c00a80071a0236dc0218559005a32ac041812f005e36f4178804d0bca36ac06d857100e900be041812f000e00b4655851f077615640218db71a02084c0178d550622112c1f78dab082a01e2017c51f0a36145400a8585074e02247d0402d805600b2003c02b000e00b60298060800f00b40ac8015013a147c1dd8559008600ac28d8515042615840178571000e021c1d383970ece1af40188cfd0ab6340c308804304a22822043c4550222112a017c02d02b200542ac80430056146c28a82130ac215c40038369072e1d9c3b186bd006233f461c8c791a06332c67a8cf7005e18440f480450126021c67c867f01b601d2016c08d005a01f42ac8515002a199c264853900050236111807c806307dc5c68031185100b604685590086146c28a8213077e00542b0840d04e201f4306866700820acc2a2800305be00b43b0871f00ea14b41028cf918f633f4669845f19ed0246339807481130acc11140798a36147c00a80950cce395a026c035009901d613c85d70cde105414e404d8d4e1aec34c86b30e3e16741fa84751bdd00ae03982390a3e0efc00a804d010601d4037894702960a9c1dd802b016201e415f8317084e03cc1ce85f700860daa026c3bf0112105c2b7857100e608e428f800913a201340488a8b0b0e06e443940918776114a044c56f0ae201cc11c851b0a2a00540a582bf07c211741d340538112015c0a181490922005404880530511024628f803f077e015c0448091015e05241dd844b0ab2050c248810301c607b407184910a36145400a857101da1094193846302ee0a2a048c1430292124400a82690642014c227408980ae020e28f834080b7277477e89fa80af024404181a5034e015c04c803f002a00ac07483b10725015e04181a300ae00fc28d8515077e005400c820d00b621f435886a10cde0a2c4c68271093a0aea041c057007e08e47168083035a0452041c03f002a020c0448099811a39fa041c61d024e00ac0da80e901920e4a02bc091015e0efc0418057018d020e0c681890c3a00542ac8082812308e41098561073e010c045c08b111231846d980ff0a5e3682045cc3d19f6348401982f70a5e3432041c03f0f7a12d401540738e520efc2f084e900e60a4c6f68e410792004c0a9855509f219f407783e704d901ce1dd80730446022c159808280e71ca42f084e90af6395c041807315b9022e28a80150bc213a4333856d012a160c2ab8adc81071ca42f08455137e01bc03a844b02460efc31d8647082a033415c834d054e03d203dc4e317b1013e00a840e8083010403d8ce50b420d3c08782b9021e073c1a78f0d1c1e0c943318e790922165401d845b009e0b5a03dc49719ca02bc0c98bdd05c901e673c8e0f064a047a000c00106310166000898280ab0004355405180020682025c0010ead011e0008752808301041a78f0d008e3c8a020cce50b46010c1a480af0082064c1e28015009606340c4810b0132044c1e3861d0475012e109853a808f0d3c4c04041869e059201bc14b048900a601f82c0801b01e4119837705aa32d2005c00b152e256423e8a8080170c3412f8a86800f13ec1d88b2919b20182001c4e9091a0e9a000c083001613a400084fb000600340034003800600a46058083001613a400084fb000600a401b85250426010c5f48d750e321af41a38b32806f000c0148561008607bc5f440298016000404184e909f600362f085210052002c00a800109f6020c274848b090e12141dd83b108c62a8a000c001164e00045ed800100162ecc01c800317ae2f8404185e1001a2f4c2c18df917a2183410b8f6715fe09bc15b8ba0801b00045d98083086e1be438f818101c22bfc15a8b6e801700040058bb30002002c5ef800d12122c9a005c047006e002c0208c1117f62fb40068b9703162c3404181ff05d901060058047006e00340258beb00823052025c04b07d61862025cea91715002e0238037001a122c243848916762cbc59b800b07d62bc401f8a77103a29f453f838b0509011e006805f000612240238b3316762c742098169046e012a023c003001a017c02380dd02d20b4a025c2411355011e59e8037801a017c0418489000e2f145918b7f178208bc01b8bb9082618940b483dd04822d2c7a18b6d058a262a01bcbc5001a2c8c11784db16fe00dc5e2800d1646) (q (ReplayFast.packedGroup 6 0x19ac3278677125a124c0218ebb065a06ec4fb89ed13ea220c4fd89f913ba1a042a68c5f06aa17d402289ce80f32404487829710d5019600283c280af019449e404f869a01e2024c1fd0032010c10380a0808f098c0c740458b5e011a01ac433129d00ce0b38090805b07240e68886805700d4002809309d217842508045005617fc285402b805a00ac01a800509d217842ba8e7b009204f2016c4e90bc200d4002803300ae39ec1ea802b09fa0aa41268247018a02cc04b8093094201142f88095015e08ec7bd802d0572065c285402d9ef6017c12e8213002a0a6c15982af0076036c20b812f050a01fc619802d06b6013c349894f0d7206f4067404f8dc228f42ed82ff02c6254a016c04f005901fe315807f0bca181c66b409789d2178401a8005005613e4251409583c2024e2f08035000a184c02b802b09f22b7202bc4e90bc2395c049834d006a001430980330aea015c2c7898d0571024e2c185e109d2395c01a80050c2600cc01580490aea065c27e80570b1e2a3c2d6802104b613fa02bc0eb07860e94756403580ae178401a4033877e17842748032807313f403b80388123029c1e14077869a114403b809309723ac42f18f4b012200fc22d4093867601dc1b94091869a0b02047c449050617541ea402582be0092046c20b1e6d022e00a80a9021e073c0378615012e11ba044c2770475021e19986ee810b12e4260834d0335020e54c82e914b9003e00784828103003c13d407f8aa60bca03ec55904f901ee721833f003101e6160803f01cd01d612385b480e7093400c406b865a078a023c0470e8901964fd89f50352277a004c019026e1b0475281fd00e6006409b86c100ca00241de86e50086010449e806b077e239c0d789f713be27d408b866117fe055a004c009003204dc75281fd0d8201ce1de811c8013010c004806b11cd002600c81371d4a082475c80bf00e600240e883d2801304dc00c86c1017e3ae4752820900e60f4c0ef804308f201ac37282bd046a0022039c157003204dc36080a5008624f407c86e500d6010c0d7802c80cb010c09b80190d82273a02bc0730bf501564538a99052e297a029c05500a6006202ac21308d9014e12e830319b9013e30180a30bcd0136027827e809312fc25b8038808b104401c403d914e22a445188950ad621c201cc527000a1482019c065138d00c601d85aa805315c40028559006200a401e85aa8053001c002803500660c5473f8029000a0b9413882ba806b13a42944033800a0b9412e8029000e15642b080331c0216dc6fa83bb0cf208c40454033806609d40304033800a0b9446c80071bd23a141dd81c7071900c601482bf000a001c2ac84e9006202047428615050100c600384e9000a14a2014c0050ab200a401882e50066006c042403387c229341574031800a02040fd8638805315640028f4b0dea018400282e5000e156474282cd059e13a41518501006209c4014403191b213a400280071cfe031c13985d508460ac4024821f05d500be0af80510dce0bf2003c1850a2600141df80070b720f6c2bc8e7f1c0206c42ea82b304e61262003c1850a32144c0028559077e005413e8579101e16ec1288007093207ec2d580d5050100b60188c97193631d40218c8f007200b464c802f04523854560402d991e00e4648852f008600b46138593190e085402681730c1a01f2018cc8f192e32541fb80311932010c63a802d12e6309c10a8593190d00c664b8c8f192a0fdc64d84df06ea1bf43b1802f808615a41b68c90805b010c1138c8e805718140028dec8033010c4bd8019005a0a54121401989a600c4017802b128e125c00c845505c900c602189f6805f0784015402d82fe00ae31183bf02b9001e33685190a26185c13e82490a6e001a00cc2130926125c4e2802b076200ac79b84fd006239dc2bc867106c238d401782130926125c0218ee31d220b9430b8307003218bc4db84eb11ca00b2018cee3026d00be1d9802a805b010c2f7402b8ce200b40158ee3099d00ae3388365034e0d840168519063e084c24984970612156473f858b1dc600aa016c6711eb2279a015c3070c2d00967678054801b130c2a44009835e0502001c18500060eec00480050ade00346f481ad034e1604030400d802a146428980050a82185c32084d1001a0a3c100819505c9000e3368015015a026c18f8185000a15bc01280030af20c7c22e802b04f900960c2866d004a17a428c80150b6614442dc80b704a6166a012c1850ade026c05680af004a15bc2a4800501021bd400e863c804b00542a48025000a0184015808f00fe16da015c20f0a7d003633680150ab23a8c13f8401085500261d88cd9077e01844bc80091f86111c7de8d8100c1001e2c5825a800b0efc0158559001a00fc0028057000e105c2784007800a001c006c51f077615640158515000a084c016860d0ae20dfc02180150ac20034001852d005e00c40fa8cfb09aa31f2018cd2112e636ca017c02f196e36cc2028dca805f183402181f504c100360218561001900b61bf80430ac215fc006c00d005a36cc6538cfb1b5e36d401a8434805b25cc6868d21185631f2015c005005615640aa82390c1d00ae2ac800500ae183a003c0570475001601680070056084c01780051a4e310c6418ce3026204046214005805e147c0168559000a) (ReplayFast.packedGroup 6 0xce0168c33084e002c00a83450eda000402b8a3d001e288c01180550b5e009c32c889514b600940e58bd50e8a00bc53085f500b2165c23b856506c500be1a6802f007200dc160402f869a132c0bd40259e6e019411e4001801600b40078a23004601541a2807900021bec52d4001805a1db41a280010082013a000c02d00161db45268a3d001e288c03c88950386008c02a8255004e2984012834b03ce000405a83af14a5009601683450eda2934007802300d2084c02180af003e106a000c3230bea057c08b8659005e0004123854d1cee294a011c02d068a00cc105876d0016008c530834d0b4601dc2a84023805a01140f3800b001e288c0118079022e22540e18035147a09540138025005a011403f81e6804b0c8c01286ad016a38f452983af14b5008e0118045805a01ba011c02d001600d451e800f144622543b6802703ce06f40af80450092031c73b802314a6295c05a854d0a9e298432981d6809300b41a2876d008a289401a80330412082c0078251049e09d413b8015048a17e40bc85eb051a05341558594808b002c016889503ce06f401a8a3d00661db41a282390a3a053c04783d514b601942638efb1cee05445304035805a1db41a2801500ad00ce0168345047a009c005802d1e6e294c2a68895016a1db422e800f14460d1400a85170a0e147403285f9011e0a0c04380bd00f202146198427147a295c0e18a6105de194c2fa8a59096618040ad8468801f003c016806d0689003e01683450eda081c1d6800f13b100b60228019005a0cbc03d85bd067e396403a835e805b009c14a804500320cbc44881e116e6299c45188a910e213cc19f835e804f002c02189f714ba0cbc5218b73153607845338a930fa6256a005c01506b20d143b6802703920a5c016800b00ba00d454d86570bea00cc37386e10dc61a54376877f00a2012412382510096018c03c404b94f602d402e81c906a600540368a2d0102256c17380ce809329ec05a81c906a60d64790806b1562012c2a580cf04fe017c0a74033804e0a5c01a8a9b06b200b4005876d068a0054024805100b63c845588033129501ae1ac80c71e4228b4558894b0b6201aa02dc2471d4e020a028c3591e6e157c04685f31cee08240088ab11296094413882890bf20b02024c359004e00b40058297006a2a6c2fa805d01120bf41238e7714f602d41ac8345004e00b4005829700ba00d454d85f501120bf41238f21018e232c14d81c90cae0d74379876d06a60144048804900f22a34011805b057218cc1a58a930352079a048c05105fa045c1238f2114590226013829706b200b4005876d02be020e057895a8103057c2fa8ea7005e1b9c08d86a5151a172c0be80fb1525018e5588083079e0a642834049804e0a5c1ac83450232046c03c806d145900d61ac876d00820d14031804f06b201040f380270eda0d1401a804880bb0c7418d8a9b0082256a013c3590eda009c5268890804f0d6404481e700ba01e404088a50eda0d1418d815f012622a4056809b012a0154013888f05b6273404886f2812b0d6404481e7012622a402e8079027630ca049c359011201743b68345009f013c0bd85a70b4603144e8841e81231a9417c8c3281130d64037c0af0ed901761ac83450eda02b4057809b03ce024c02e801b00de022202ec3590eda024c138834500da0054144809105821ae4092805c81270d641a2876d00da031c73b82a5012200cc35c4091802a0d641a2876d00ae224418d806d111e020445289cd0de21bcc37686d90d4a1b840f5809105363ccc7128107113e22842f8818681230d641a2876d009201fc4544057815a015a040c359039a07140df88a300f23124438406b80462a3202dc35900aa00fc07b876d068a005402b805b0016072414b8a2d129601ac0f3831b02be197437986a502f901fe23e8c3280d703dc020810f153601e41718c3280b700541ac83450eda00fc02b8055111e1ae4448805b10e2010408788a900f230cc18e84390c11016e00a8359068a1db401f8057112201542d7891b037e0c6c32e86f10dda1a7402d8121021201e46198117013d016e2a5805909ba22a202bc24d066605b404080c080930d3415d82b90c8a05ea01ac35900aa0a5c1a2876d00da28b42d7894b03920a4414d824b069a002c0af831b0cba1bc437682c90db21b8408d82c71c76080c12380c71ab500b61ac876d06660d643b6824d04e5002e51e82971485001600285590b860eec02180450ab200141e7802d001629344a08048805b02bc022804313be27d44fd802d0086001402283cf139e15644a0832b13f21e644f7400b800a01141e785590086002c05789df13f6277418e894106561412005c005008a0f3c19e800b0da22e6402b819d1df600d202bca3d148a0b74510400b8426002c16840498656015a022c045142a010c2e4804911b224f2024c04503c2010c46c85bd1106016c4fa404593ce011407885bd03c201247718f370be63c740fe806b12262a7454b813f146101ae73b82471e6e07f42f9806b152a29044ac890d0a4628aa035ce77048e17cc0358a3b12ba251437d88c680d723f452286fb144101260f085bd01e2011402189f513f624f479b8e770092091c71b8e2b147601ac4ee4045808624b471086770cd601140788ebb065a24f44fa89fb13ba13cc73b40459c42))) (q (q (ReplayFast.packedGroup 4 0x11ac19885728027109c2ac88ef0be2004a00bc001000a0f62009c549030900460008005000e004c12c81230032003c2138559002e004401889f0802f0004002801900e60ccc5e580c700fa070424a401180020014008899b136626d44d783671325004e2258006802300f41488a5b129e28f40b88a60801f15642e18e85005601da003c001000a005400580070042006c009828902a9002e1dd8000800f00040038005003200a4007801117e6014c0058abf052210a2005cddb001500460008005003200a42ac85c3000e00541e88f4b007e005c30a81551cfe3b2c0968247124216d414884290a1d003e01485590b86001c00a899b14be298452d800f14460f447a5803f002e18544a78ecb0fa628f2007c02905860b846ed805311da002e4978f3e800300540058027005a0d143b68895001e288c01180550cb2000402b8a3d003e175404581e7037a057c0088a5b004a3bec1048a61069a05ec01c82c103f20912008c5d500ae28f40ed8071005e082c1048033002218a4023403383b6191c2a5855f14a618dc22c80b514c2075c52b402f875a18a411d401f802a00b41a2876d0002015c013802300aa19640058895186600cc624844503ce0e44152801f069a00bc1d6823b047a00ac30f401f947a057c0de8a61003e17d42cb847d1bfd) (ReplayFast.packedGroup 3 0xc0e380190026005444a88a710d606a421d88710626003200ac001000a002c0038003038e11540298abd0522019a009cc2f00010046000800511460e544d7400380060002006c89511461a24448400780020eec00380010ab200540088013001a170a009c0010022001c00a801300560432009c01300020014003801104b219b42ac8019002a008400d843109ae0b6424f85930a3209442b3804c803719b474d84470ab239bc108828f0036271413c8549003a040c1ce4013802e00040028007002209642238427003221dc4cd89af1356072423b801f00261644010892b0f6205c44d688b3132500864f28018803f)) (q (ReplayFast.packedGroup 1 0x23640008003000a018401d84cc800700042ac80050032000c00380170b86003c01440078016001c0008003001a1154014400d801600440038001000a) (ReplayFast.packedGroup 0 0x80a70011000600080050032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22658 : (runProg 6 (evenMask 217) (s22658,get4 s22658 0) p22658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h87 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u110 := (R u104 (R u102 (R u70 Z1965 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s22658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z939 u23 23),(R Z5398 u106 106),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2152,Z6672,Z2152,Z2152⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z192 u100 100),Z4788,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R Z5770 u36 36) u100 100) u106 106),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2370 u38 38),(R Z7050 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3324⟩,⟨⟨(R Z483 u26 26),(R (R Z5002 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1478,Z6136,Z1478,Z1478⟩,⟨(R u113 Z2633 113),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨Z694,Z5205,Z694,Z694⟩,⟨(R Z1786 u36 36),(R (R Z6456 u92 92) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2943 113),(R (R Z7685 u92 92) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4568 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R (R Z5588 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2238,Z6708,Z2238,Z2238⟩,Z3210⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4863 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u90 Z1262 90),Z5823,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u104 Z2497 104),Z7122,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3451⟩,⟨⟨(R u79 Z544 79),Z5052,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1509,(R Z6191 u82 82),Z1509,Z1509⟩,⟨(R Z2694 u100 100),(R (R Z7285 u82 82) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3699⟩,⟨⟨(R u15 Z741 15),Z5263,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z6499,Z1897,Z1897⟩,⟨(R u90 Z2998 90),(R (R Z7743 u98 98) u101 101),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3951⟩⟩,⟨⟨⟨Z88,(R Z4656 u106 106),Z88,Z88⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5668 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z2267 u36 36),(R Z6761 u82 82),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4901,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5942,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2531 113),(R Z7183 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨Z593,Z5086,Z593,Z593⟩,⟨(R u90 Z1538 90),(R (R Z6228 u82 82) u118 118),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2775,(R Z7442 u118 118),Z2775,Z2775⟩,Z3746⟩,⟨⟨(R u15 Z762 15),Z5306,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2076 104),(R (R Z6555 u98 98) u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R Z7793 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4112⟩⟩,⟨⟨⟨Z158,Z4724,Z158,Z158⟩,⟨(R u24 Z1078 24),(R (R Z5716 u36 36) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2340,(R Z6843 u98 98),Z2340,Z2340⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z426 1),Z4939,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,Z6008,Z1403,Z1403⟩,⟨(R u49 Z2548 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨(R u15 Z622 15),Z5168,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z6291,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨Z2859,(R (R Z7643 u92 92) u98 98),Z2859,Z2859⟩,Z3810⟩,⟨⟨(R u79 Z794 79),Z5365,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,(R Z6595 u118 118),Z2135,Z2135⟩,Z3111,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4484,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z949 87),(R Z5402 u106 106),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,(R u127 Z3166 127)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4796,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1195 24),(R (R Z5774 u36 36) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7063,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨(R u90 Z488 90),(R (R Z5015 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1490,Z6152,Z1490,Z1490⟩,⟨Z2645,(R (R Z7263 u82 82) u118 118),Z2645,Z2645⟩,Z3645⟩,⟨⟨(R u70 Z702 70),(R (R Z5237 u36 36) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1791,(R (R Z6464 u92 92) u101 101),Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R (R Z7695 u98 98) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4580 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z983 24),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2243,(R Z6738 u98 98),Z2243,Z2243⟩,(R Z3226 u110 110)⟩,⟨⟨(R u70 Z290 70),(R (R Z4867 u36 36) u100 100),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u90 Z1268 90),(R Z5845 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2510 49),(R (R Z7133 u98 98) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u79 Z555 79),Z5062,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z6200 u82 82),Z1516,Z1516⟩,⟨(R Z2698 u100 100),(R (R Z7289 u82 82) u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3716⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z6516,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3012 u106 106),(R (R Z7755 u98 98) u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4672 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u23 23),Z5683,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2287,Z6776,Z2287,Z2287⟩,(R u127 Z3258 127)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4914 u106 106),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1364,Z5967,Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R Z7191 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨Z604,Z5126,Z604,Z604⟩,⟨Z1542,(R Z6248 u92 92),Z1542,Z1542⟩,⟨(R Z2779 u38 38),(R Z7479 u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z766 15),Z5312,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2086,(R (R Z6563 u98 98) u118 118),Z2086,Z2086⟩,⟨Z3085,(R Z7839 u110 110),Z3085,Z3085⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4740,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1087 24),(R Z5736 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2345 u101 101) u110 110),Z6873,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z441 65),Z4944,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z6019,Z1413,Z1413⟩,⟨(R u113 Z2569 113),(R Z7239 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩,⟨⟨(R u79 Z647 79),(R Z5177 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6347,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u24 Z2872 24),(R (R Z7651 u92 92) u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5371,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2140,(R Z6611 u101 101),Z2140,Z2140⟩,(R Z3120 u92 92),(R (R Z4274 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5410,Z967,Z967⟩,⟨Z2214,(R Z6691 u110 110),Z2214,Z2214⟩,Z3194⟩,⟨⟨(R u70 Z275 70),(R (R Z4839 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u24 Z1199 24),(R (R Z5779 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7110 u92 92) u101 101),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨(R u90 Z499 90),(R (R Z5019 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1496 u95 95),(R Z6163 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2671 u36 36),(R (R (R Z7270 u82 82) u101 101) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3663⟩,⟨⟨(R u70 Z714 70),Z5247,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1813 u100 100),(R Z6476 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,(R Z7721 u118 118),Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4626,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z987 24),(R (R Z5616 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2249,(R Z6748 u82 82),Z2249,Z2249⟩,(R u63 Z3235 63)⟩,⟨⟨(R u70 Z294 70),(R Z4886 u106 106),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u90 Z1320 90),(R Z5850 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2518 49),(R Z7159 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨Z579,Z5069,Z579,Z579⟩,⟨Z1529,(R Z6212 u82 82),Z1529,Z1529⟩,⟨(R u49 Z2707 49),(R Z7340 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3726⟩,⟨⟨(R u79 Z751 79),(R (R Z5274 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6532,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7760 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1053 87),Z5705,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z6819 u92 92) u98 98),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u70 Z380 70),Z4925,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5983 u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨Z613,(R Z5141 u106 106),Z613,Z613⟩,⟨Z1550,(R Z6263 u101 101),Z1550,Z1550⟩,⟨(R u63 Z2823 63),(R Z7573 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3764⟩,⟨⟨(R u79 Z786 79),Z5344,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,(R Z6571 u101 101),Z2108,Z2108⟩,Z3092,Z4172⟩⟩,⟨⟨⟨Z178,(R (R Z4758 u36 36) u100 100),Z178,Z178⟩,⟨(R u70 Z1110 70),Z5748,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2354,(R Z6881 u118 118),Z2354,Z2354⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z450 65),Z4949,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1420 u26 26),(R Z6103 u82 82),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2598 49),(R (R Z7246 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R u79 Z658 79),Z5189,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2902 104),(R Z7673 u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5376 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,(R (R Z6623 u101 101) u118 118),Z2144,Z2144⟩,Z3124,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z5414,Z973,Z973⟩,⟨Z2230,(R Z6697 u110 110),Z2230,Z2230⟩,Z3198⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4857,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R (R Z5786 u36 36) u100 100),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R Z2476 u40 40),(R Z7115 u92 92),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3418⟩,⟨⟨(R u15 Z519 15),(R Z5040 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R Z6172 u82 82),Z1502,Z1502⟩,⟨Z2684,(R (R Z7281 u82 82) u118 118),Z2684,Z2684⟩,Z3670⟩,⟨⟨(R u15 Z730 15),Z5257,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z6484 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2986,(R Z7730 u118 118),Z2986,Z2986⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4640,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R Z5637 u106 106),Z1006,Z1006⟩,⟨Z2258,(R (R Z6754 u82 82) u98 98),Z2258,Z2258⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z318 15),Z4892,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5863,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2527 113),Z7166,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493⟩,⟨⟨Z585,Z5075,Z585,Z585⟩,⟨Z1534,(R (R Z6220 u82 82) u110 110),Z1534,Z1534⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z7357 u98 98),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3737⟩,⟨⟨Z758,(R Z5295 u106 106),Z758,Z758⟩,⟨(R u104 Z2066 104),(R Z6547 u98 98),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3051 127),(R (R Z7765 u98 98) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1065 87),(R (R Z5712 u36 36) u100 100),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2312,(R (R Z6827 u92 92) u118 118),Z2312,Z2312⟩,(R u63 Z3269 63)⟩,⟨⟨(R u104 (R u70 Z394 70) 104),Z4933,(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1399,Z5996,Z1399,Z1399⟩,⟨(R u49 Z2544 49),(R (R (R Z7228 u82 82) u92 92) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R Z617 u92 92),(R (R Z5153 u36 36) u100 100),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1606,(R Z6280 u110 110),Z1606,Z1606⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7633 u92 92) u98 98),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3793⟩,⟨⟨(R u79 Z790 79),Z5350,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2130 u106 106),Z6584,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3100,(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨Z188,Z4781,Z188,Z188⟩,⟨(R u87 Z1171 87),(R (R Z5762 u36 36) u100 100),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2361,(R (R Z7043 u82 82) u98 98),Z2361,Z2361⟩,Z3317⟩,⟨⟨Z472,(R (R Z4981 u36 36) u100 100),Z472,Z472⟩,⟨Z1469,(R Z6123 u92 92),Z1469,Z1469⟩,⟨(R u113 Z2622 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨Z671,Z5197,Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),Z6440,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7679 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R Z888 u26 26),(R (R Z5380 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2148,(R Z6659 u110 110),Z2148,Z2148⟩,(R u127 Z3151 127),(R (R Z4432 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),(R Z5399 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2153,(R Z6675 u110 110),Z2153,Z2153⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z193 u100 100),(R (R Z4789 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R (R Z5771 u36 36) u100 100) u106 106),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2401,(R (R Z7051 u82 82) u118 118),Z2401,Z2401⟩,Z3326⟩,⟨⟨(R Z484 u26 26),Z5008,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R Z6139 u101 101),Z1479,Z1479⟩,⟨(R u113 Z2634 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R Z695 u6 6),Z5206,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1787 u36 36),(R Z6459 u92 92),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2946 113),(R Z7691 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4570 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R (R Z5598 u36 36) u100 100),Z980,Z980⟩,⟨Z2240,(R Z6711 u118 118),Z2240,Z2240⟩,Z3216⟩,⟨⟨(R u70 Z287 70),(R (R Z4864 u36 36) u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u90 Z1264 90),Z5828,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u104 Z2498 104),(R Z7126 u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3452⟩,⟨⟨(R u79 Z545 79),Z5055,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,(R (R Z6195 u82 82) u98 98),Z1510,Z1510⟩,⟨Z2695,(R Z7286 u82 82),Z2695,Z2695⟩,Z3701⟩,⟨⟨(R u79 Z742 79),Z5265,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,(R Z6503 u101 101),Z1989,Z1989⟩,⟨(R u90 Z3004 90),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4660 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5669 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2274,(R (R Z6762 u82 82) u118 118),Z2274,Z2274⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),Z4902,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5959,Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R Z7185 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3501⟩,⟨⟨Z595,Z5087,Z595,Z595⟩,⟨(R u90 Z1539 90),(R Z6231 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2776 u38 38),(R Z7448 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3756⟩,⟨⟨(R u15 Z763 15),Z5307,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6556 u98 98) u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3068,(R (R Z7814 u101 101) u110 110),Z3068,Z3068⟩,Z4116⟩⟩,⟨⟨⟨Z162,Z4728,Z162,Z162⟩,⟨(R u24 Z1080 24),(R Z5733 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z6844 u98 98) u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z434 65),Z4940,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z6011,Z1404,Z1404⟩,⟨(R u49 Z2549 49),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R Z5173 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1656 u88 88) u95 95),Z6292,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨Z2860,(R (R Z7646 u92 92) u98 98),Z2860,Z2860⟩,Z3813⟩,⟨⟨Z810,(R Z5366 u106 106),Z810,Z810⟩,⟨Z2137,(R Z6596 u118 118),Z2137,Z2137⟩,Z3114,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4490,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z950 87),Z5404,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2189,(R Z6683 u118 118),Z2189,Z2189⟩,Z3175⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4797,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1196 24),(R (R Z5775 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7080 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨(R u90 Z491 90),(R (R Z5016 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1491,(R Z6155 u110 110),Z1491,Z1491⟩,⟨Z2647,(R Z7264 u82 82),Z2647,Z2647⟩,Z3647⟩,⟨⟨(R u70 Z705 70),Z5241,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1809,(R Z6471 u92 92),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R Z7703 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4584 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R Z5613 u36 36) u100 100),Z984,Z984⟩,⟨Z2245,Z6742,Z2245,Z2245⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4883 u106 106),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u90 Z1271 90),(R Z5846 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2511 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3462⟩,⟨⟨(R u79 Z556 79),(R (R Z5063 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,(R (R Z6203 u82 82) u101 101),Z1520,Z1520⟩,⟨(R Z2699 u100 100),(R (R Z7290 u82 82) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3718⟩,⟨⟨(R u79 Z747 79),(R (R Z5271 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R Z6527 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R (R Z7757 u98 98) u118 118),Z3018,Z3018⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R Z5689 u106 106),Z1048,Z1048⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6777 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z353,Z4918,Z353,Z353⟩,⟨Z1366,Z5968,Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R (R Z7192 u82 82) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨Z606,(R (R Z5128 u36 36) u100 100),Z606,Z606⟩,⟨(R u90 Z1543 90),(R Z6255 u98 98),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2806,Z7480,Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u15 Z767 15),Z5340,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2104,(R (R Z6564 u98 98) u118 118),Z2104,Z2104⟩,⟨Z3086,(R (R Z7844 u110 110) u118 118),Z3086,Z3086⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨Z172,(R (R Z4741 u36 36) u100 100),Z172,Z172⟩,⟨(R u24 Z1089 24),(R Z5737 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2349,Z6875,Z2349,Z2349⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z446 65),Z4946,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z6023 u118 118),Z1414,Z1414⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7243 u82 82),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3613⟩,⟨⟨(R u79 Z648 79),Z5183,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6408,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u24 Z2874 24),(R Z7655 u92 92),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5372,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,(R (R Z6615 u101 101) u110 110),Z2141,Z2141⟩,(R Z3121 u92 92),(R (R Z4276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5411,Z970,Z970⟩,⟨Z2217,(R Z6692 u110 110),Z2217,Z2217⟩,Z3195⟩,⟨⟨(R u70 Z276 70),Z4846,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u24 Z1200 24),(R (R Z5783 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7112 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨(R u90 Z502 90),(R (R Z5020 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1497 u95 95),(R Z6164 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2678,(R (R Z7271 u82 82) u101 101),Z2678,Z2678⟩,Z3665⟩,⟨⟨(R Z720 u110 110),(R (R Z5248 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1814 u100 100),(R (R Z6479 u92 92) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2966,(R Z7725 u118 118),Z2966,Z2966⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4628,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z988 24),(R Z5633 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2252,(R Z6749 u82 82),Z2252,Z2252⟩,(R u63 Z3237 63)⟩,⟨⟨Z300,(R Z4887 u106 106),Z300,Z300⟩,⟨(R u90 Z1321 90),Z5853,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2524 49),Z7162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z580,Z5070,Z580,Z580⟩,⟨(R u90 Z1531 90),(R Z6215 u82 82),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2719 49),(R (R Z7341 u92 92) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3729⟩,⟨⟨(R u79 Z753 79),(R (R Z5275 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6535 u98 98),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7761 u98 98) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,(R (R Z5709 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2293 u100 100),(R Z6824 u92 92),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z4926,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5991 u98 98),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2541,(R (R Z7217 u82 82) u98 98),Z2541,Z2541⟩,Z3555⟩,⟨⟨(R Z614 u92 92),Z5143,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6272,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7592 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R u79 Z787 79),(R Z5345 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2109,Z6579,Z2109,Z2109⟩,Z3094,Z4176⟩⟩,⟨⟨⟨Z179,Z4768,Z179,Z179⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5749,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2355,(R Z7038 u82 82),Z2355,Z2355⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z452 65),Z4950,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z6104 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2608 49),(R Z7247 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),Z5190,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7674 u92 92) u110 110),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3847⟩,⟨⟨(R Z885 u26 26),(R (R Z5377 u36 36) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2145,(R (R Z6624 u101 101) u118 118),Z2145,Z2145⟩,(R u63 Z3127 63),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4560 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z5415,Z974,Z974⟩,⟨Z2231,(R Z6699 u110 110),Z2231,Z2231⟩,Z3200⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4858,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1235,(R (R Z5787 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2477,(R (R Z7116 u92 92) u118 118),Z2477,Z2477⟩,Z3420⟩,⟨⟨(R u15 Z531 15),Z5043,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z6184 u82 82),Z1503,Z1503⟩,⟨Z2686,(R Z7282 u82 82),Z2686,Z2686⟩,Z3680⟩,⟨⟨(R u15 Z731 15),(R (R Z5258 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R (R Z6487 u92 92) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2989 u26 26),(R Z7732 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4648,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5647,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2261,(R Z6758 u82 82),Z2261,Z2261⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z328 79),Z4897,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5865,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2528 113),(R Z7169 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨Z588,Z5077,Z588,Z588⟩,⟨Z1535,(R Z6223 u82 82),Z1535,Z1535⟩,⟨Z2755,Z7383,Z2755,Z2755⟩,Z3741⟩,⟨⟨(R u15 Z759 15),(R Z5296 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6548 u98 98),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3056 127),(R (R Z7766 u98 98) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1074,(R (R Z5713 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2313,Z6834,Z2313,Z2313⟩,(R u63 Z3270 63)⟩,⟨⟨Z406,Z4934,Z406,Z406⟩,⟨Z1400,(R Z5999 u101 101),Z1400,Z1400⟩,⟨(R u49 Z2545 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z618,(R (R Z5154 u36 36) u100 100),Z618,Z618⟩,⟨(R u24 Z1617 24),Z6283,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7634 u92 92),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3794⟩,⟨⟨(R u79 Z791 79),Z5351,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2131 u106 106),(R Z6587 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3105,(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4782,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5765 u36 36) u100 100),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2364,(R Z7047 u82 82),Z2364,Z2364⟩,Z3318⟩,⟨⟨(R Z480 u26 26),Z4989,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1470,(R Z6131 u98 98),Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R (R Z7252 u82 82) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨Z678,(R (R Z5198 u36 36) u100 100),Z678,Z678⟩,⟨(R Z1736 u36 36),(R Z6444 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2930 49),(R (R Z7680 u92 92) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3858⟩,⟨⟨(R Z889 u26 26),(R (R Z5381 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2149,Z6663,Z2149,Z2149⟩,(R u127 Z3152 127),Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4474 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5400 u106 106),Z941,Z941⟩,⟨Z2154,(R Z6676 u110 110),Z2154,Z2154⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z206 1),(R Z4792 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1193 24),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7052 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3327⟩,⟨⟨(R Z485 u26 26),Z5010,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1481,Z6147,Z1481,Z1481⟩,⟨(R u113 Z2635 113),(R Z7260 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R Z696 u6 6),Z5207,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1788 u36 36),(R Z6460 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7692 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4572 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z981 24),Z5605,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2241,(R Z6731 u82 82),Z2241,Z2241⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R Z4865 u36 36) u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u90 Z1265 90),Z5832,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2503 u110 110),(R Z7131 u98 98),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3456⟩,⟨⟨(R u79 Z550 79),Z5057,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R (R Z6196 u82 82) u98 98),Z1514,Z1514⟩,⟨(R Z2696 u100 100),(R (R Z7287 u82 82) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3703⟩,⟨⟨(R u79 Z743 79),Z5266,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),(R Z6504 u101 101),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3006 90),(R (R Z7747 u98 98) u101 101),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4664 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z5670 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2275,(R Z6763 u82 82),Z2275,Z2275⟩,(R u127 Z3255 127)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4905,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1343,(R Z5963 u82 82),Z1343,Z1343⟩,⟨(R u113 Z2533 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨Z600,(R (R Z5117 u36 36) u100 100),Z600,Z600⟩,⟨Z1540,(R Z6232 u82 82),Z1540,Z1540⟩,⟨(R Z2777 u38 38),Z7456,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3758⟩,⟨⟨(R u15 Z764 15),Z5309,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,(R Z6559 u98 98),Z2083,Z2083⟩,⟨Z3071,Z7834,Z3071,Z3071⟩,Z4120⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4734,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1081,(R Z5734 u106 106),Z1081,Z1081⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6847 u98 98),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z437 65),Z4941,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,Z6012,Z1411,Z1411⟩,⟨(R u49 Z2550 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3593⟩,⟨⟨(R u79 Z645 79),(R Z5174 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R Z6311 u98 98),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u24 Z2863 24),(R (R Z7647 u92 92) u98 98),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5369,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2138,Z6599,Z2138,Z2138⟩,Z3118,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,Z5406,Z951,Z951⟩,⟨Z2191,(R Z6684 u118 118),Z2191,Z2191⟩,Z3177⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4798,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1197 24),(R (R Z5776 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7107 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3355⟩,⟨⟨Z496,(R (R Z5017 u36 36) u100 100),Z496,Z496⟩,⟨(R Z1494 u95 95),Z6159,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2669,(R (R Z7267 u82 82) u101 101),Z2669,Z2669⟩,Z3649⟩,⟨⟨(R u70 Z708 70),Z5243,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1811,(R Z6472 u92 92),Z1811,Z1811⟩,⟨(R u113 Z2956 113),Z7718,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩,⟨⟨⟨Z35,(R (R Z4588 u36 36) u100 100),Z35,Z35⟩,⟨Z985,(R (R Z5614 u36 36) u100 100),Z985,Z985⟩,⟨Z2246,(R Z6746 u118 118),Z2246,Z2246⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z4884 u106 106),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1280,(R Z5848 u106 106),Z1280,Z1280⟩,⟨(R u49 Z2514 49),(R Z7136 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3463⟩,⟨⟨(R u79 Z557 79),Z5065,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1527 90),(R (R Z6204 u82 82) u101 101),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2700,(R (R Z7292 u82 82) u118 118),Z2700,Z2700⟩,Z3719⟩,⟨⟨(R u79 Z748 79),(R (R Z5272 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2029 u101 101),(R Z6528 u118 118),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u63 Z3024 63),(R Z7758 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1051 87),Z5702,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6783 u98 98),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u24 Z370 24),Z4921,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1381,Z5979,Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R Z7193 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3525⟩,⟨⟨Z609,Z5134,Z609,Z609⟩,⟨(R u90 Z1544 90),(R Z6256 u98 98),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u63 Z2814 63),(R Z7481 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u15 Z768 15),Z5341,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2105,(R Z6567 u98 98),Z2105,Z2105⟩,⟨Z3087,(R Z7845 u110 110),Z3087,Z3087⟩,Z4166⟩⟩,⟨⟨⟨Z173,Z4748,Z173,Z173⟩,⟨(R u24 Z1091 24),Z5743,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2351,(R Z6876 u118 118),Z2351,Z2351⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z447 65),Z4947,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1416 u26 26),(R Z6024 u118 118),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2594,(R (R Z7244 u82 82) u110 110),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u79 Z656 79),Z5186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6411 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2880 u40 40),(R (R Z7658 u92 92) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5374 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,(R Z6619 u101 101),Z2142,Z2142⟩,(R Z3122 u92 92),(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z971 24),Z5412,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2218,(R (R Z6695 u110 110) u118 118),Z2218,Z2218⟩,Z3196⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z4849 u36 36) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1201 24),(R (R Z5784 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2454,(R Z7113 u92 92),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R Z507 u106 106),(R Z5037 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1499 u95 95),Z6168,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2680,(R Z7278 u82 82),Z2680,Z2680⟩,Z3666⟩,⟨⟨(R u15 Z726 15),Z5254,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),(R (R Z6480 u92 92) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2971,(R Z7727 u110 110),Z2971,Z2971⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z989 24),(R Z5634 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2254,(R (R Z6752 u82 82) u92 92),Z2254,Z2254⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z309 15),(R Z4888 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),Z5858,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2525 113),(R Z7163 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨Z581,Z5071,Z581,Z581⟩,⟨(R u90 Z1532 90),(R Z6216 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2739 113),Z7348,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u79 Z755 79),(R (R Z5276 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2064 104),(R Z6536 u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3049 127),(R Z7762 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4084 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1063 87),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z6825 u92 92) u110 110),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u70 Z390 70),(R (R Z4927 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5992 u98 98),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2542 49),(R Z7222 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3560⟩,⟨⟨(R Z615 u92 92),Z5144,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6275,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2837 127),(R (R Z7595 u98 98) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3769⟩,⟨⟨(R u79 Z788 79),Z5346,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2121,Z6580,Z2121,Z2121⟩,Z3096,Z4204⟩⟩,⟨⟨⟨Z181,Z4773,Z181,Z181⟩,⟨(R u87 Z1167 87),Z5750,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2358,(R (R Z7041 u82 82) u92 92),Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨Z455,Z4951,Z455,Z455⟩,⟨Z1452,Z6107,Z1452,Z1452⟩,⟨(R u49 Z2610 49),(R (R Z7248 u82 82) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u79 Z660 79),Z5192,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6435 u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2912,(R Z7677 u92 92),Z2912,Z2912⟩,Z3848⟩,⟨⟨(R Z886 u26 26),(R (R Z5378 u36 36) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2146,(R Z6627 u101 101),Z2146,Z2146⟩,(R u63 Z3128 63),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z975 24),Z5416,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2236,(R Z6703 u118 118),Z2236,Z2236⟩,Z3201⟩,⟨⟨(R u70 Z284 70),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1259 u26 26),(R (R Z5788 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2478 u40 40),(R Z7117 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3434⟩,⟨⟨(R u79 Z539 79),Z5045,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R (R Z6187 u82 82) u92 92),Z1504,Z1504⟩,⟨Z2688,(R (R Z7283 u82 82) u110 110),Z2688,Z2688⟩,Z3684⟩,⟨⟨(R u15 Z732 15),(R Z5261 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R (R Z6488 u92 92) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2990 u26 26),(R (R Z7733 u98 98) u101 101),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4650 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z5653 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2263 u36 36),(R Z6759 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z331 79),Z4898,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5869,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2529 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨Z590,(R (R Z5078 u36 36) u100 100),Z590,Z590⟩,⟨Z1536,(R Z6224 u82 82),Z1536,Z1536⟩,⟨Z2764,Z7391,Z2764,Z2764⟩,Z3742⟩,⟨⟨(R u15 Z760 15),(R Z5297 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6551 u98 98),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3057 127),(R (R Z7768 u98 98) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4100⟩⟩,⟨⟨⟨Z139,Z4716,Z139,Z139⟩,⟨Z1076,(R (R Z5714 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2315,(R Z6837 u118 118),Z2315,Z2315⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z414 1),Z4935,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z6000 u101 101),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R (R Z7233 u82 82) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3582⟩,⟨⟨(R u15 Z620 15),(R (R Z5155 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1629,(R Z6287 u118 118),Z1629,Z1629⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7638 u92 92),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3799⟩,⟨⟨(R u79 Z792 79),(R (R Z5353 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2133 u106 106),(R Z6588 u110 110),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3108,Z4240⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4783,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2367,(R Z7048 u82 82),Z2367,Z2367⟩,Z3320⟩,⟨⟨Z481,(R (R Z4992 u36 36) u100 100),Z481,Z481⟩,⟨Z1471,(R Z6132 u98 98),Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨(R Z692 u6 6),(R Z5201 u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1737 u38 38),Z6448,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7681 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩,⟨⟨Z917,Z5393,Z917,Z917⟩,⟨Z2150,Z6664,Z2150,Z2150⟩,(R u127 Z3153 127),(R Z4444 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4476 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z948 87),(R Z5401 u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2155,Z6679,Z2155,Z2155⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z213 1),Z4795,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1194 24),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7056 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3328⟩,⟨⟨Z486,(R (R (R Z5014 u36 36) u100 100) u106 106),Z486,Z486⟩,⟨Z1482,Z6148,Z1482,Z1482⟩,⟨(R u113 Z2636 113),(R (R Z7261 u82 82) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R Z697 u6 6),Z5236,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1789 u36 36),(R (R Z6463 u92 92) u101 101),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),(R (R Z7693 u98 98) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4576 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z982 24),Z5606,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2242,(R Z6736 u92 92),Z2242,Z2242⟩,(R Z3225 u118 118)⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z4866 u36 36) u100 100),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u90 Z1267 90),(R Z5843 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2509 49),(R Z7132 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u79 Z551 79),Z5061,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R Z6199 u82 82),Z1515,Z1515⟩,⟨(R Z2697 u100 100),(R (R (R Z7288 u82 82) u110 110) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3706⟩,⟨⟨(R u79 Z744 79),Z5267,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),Z6512,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3009 90),(R Z7754 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4668 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R (R Z5671 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2278,(R Z6767 u92 92),Z2278,Z2278⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4911 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1363,(R Z5964 u82 82),Z1363,Z1363⟩,⟨(R u113 Z2534 113),(R (R Z7190 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3506⟩,⟨⟨Z602,Z5124,Z602,Z602⟩,⟨Z1541,Z6244,Z1541,Z1541⟩,⟨(R Z2778 u38 38),(R Z7459 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3759⟩,⟨⟨(R u15 Z765 15),Z5310,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,(R Z6560 u98 98),Z2084,Z2084⟩,⟨Z3080,Z7836,Z3080,Z3080⟩,Z4140⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4735,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1083,(R Z5735 u106 106),Z1083,Z1083⟩,⟨(R Z2344 u110 110),(R Z6870 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4942 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z6015 u110 110),Z1412,Z1412⟩,⟨(R u49 Z2551 49),(R (R Z7238 u82 82) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨(R u79 Z646 79),(R Z5176 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z6315,Z1659,Z1659⟩,⟨(R u24 Z2866 24),(R (R (R Z7648 u92 92) u98 98) u110 110),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5370,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2139,Z6600,Z2139,Z2139⟩,(R Z3119 u92 92),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z960 87),Z5408,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2212,Z6688,Z2212,Z2212⟩,Z3184⟩,⟨⟨(R u65 Z237 65),(R (R Z4828 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1198 24),(R (R Z5777 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7108 u92 92) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R u90 Z497 90),(R (R Z5018 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1495 u95 95),Z6160,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2670 u36 36),(R (R (R Z7268 u82 82) u101 101) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3661⟩,⟨⟨(R u70 Z711 70),Z5245,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1812 u100 100),(R Z6475 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2958 113),(R Z7719 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4624 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5615 u36 36) u100 100),Z986,Z986⟩,⟨Z2248,Z6747,Z2248,Z2248⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4885 u106 106),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1287,(R Z5849 u106 106),Z1287,Z1287⟩,⟨(R u49 Z2515 49),Z7158,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨Z1528,(R Z6211 u82 82),Z1528,Z1528⟩,⟨(R u49 Z2706 49),(R Z7338 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3725⟩,⟨⟨(R u79 Z750 79),(R (R Z5273 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6531,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7759 u98 98) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1052 87),Z5704,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R Z2291 u106 106),(R Z6791 u118 118),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3264⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4924,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1382,Z5980,Z1382,Z1382⟩,⟨(R u113 Z2539 113),(R Z7197 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3547⟩,⟨⟨(R Z612 u92 92),(R (R Z5138 u36 36) u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1545 90),Z6260,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 Z2820 63),(R Z7488 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3763⟩,⟨⟨(R u79 Z785 79),(R (R Z5342 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2107,(R Z6568 u98 98),Z2107,Z2107⟩,⟨Z3091,(R Z7848 u118 118),Z3091,Z3091⟩,Z4168⟩⟩,⟨⟨⟨Z175,Z4751,Z175,Z175⟩,⟨Z1094,Z5746,Z1094,Z1094⟩,⟨Z2352,(R Z6880 u110 110),Z2352,Z2352⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z449 65),Z4948,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u26 26),Z6027,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2597 49),(R Z7245 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u79 Z657 79),Z5187,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6415,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2891 104),(R Z7659 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,(R Z6620 u101 101),Z2143,Z2143⟩,(R Z3123 u92 92),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4516 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z5413,Z972,Z972⟩,⟨Z2219,(R (R Z6696 u110 110) u118 118),Z2219,Z2219⟩,Z3197⟩,⟨⟨(R u70 Z281 70),Z4856,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u24 Z1202 24),(R (R Z5785 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2475 u40 40),(R (R Z7114 u92 92) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3417⟩,⟨⟨(R u15 Z518 15),(R Z5038 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z6171 u82 82),Z1500,Z1500⟩,⟨Z2682,(R (R Z7279 u82 82) u110 110),Z2682,Z2682⟩,Z3668⟩,⟨⟨(R u15 Z727 15),Z5256,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z6483 u92 92),Z1817,Z1817⟩,⟨Z2977,(R (R Z7728 u110 110) u118 118),Z2977,Z2977⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4636,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5635 u106 106),Z990,Z990⟩,⟨Z2255,(R Z6753 u82 82),Z2255,Z2255⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z315 15),Z4890,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1333 90),Z5859,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2526 113),(R Z7165 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨Z583,Z5072,Z583,Z583⟩,⟨(R u90 Z1533 90),(R (R Z6219 u82 82) u110 110),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2744 113),(R Z7351 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5288,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2065 104),(R (R Z6539 u98 98) u101 101),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3050 127),(R (R (R Z7764 u98 98) u110 110) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4696,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1064 87),(R (R Z5711 u36 36) u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2300,(R Z6826 u92 92),Z2300,Z2300⟩,(R u63 Z3268 63)⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z4930 u106 106),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5995,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5150 u36 36) u100 100) u106 106),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6276,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7625 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨(R u79 Z789 79),Z5347,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2122,Z6583,Z2122,Z2122⟩,Z3099,Z4208⟩⟩,⟨⟨⟨Z184,(R (R Z4774 u36 36) u100 100),Z184,Z184⟩,⟨(R u87 Z1168 87),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2360,(R Z7042 u82 82),Z2360,Z2360⟩,(R u127 Z3300 127)⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨Z1468,Z6108,Z1468,Z1468⟩,⟨(R u113 Z2621 113),(R (R (R Z7249 u82 82) u98 98) u101 101),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨Z669,Z5196,Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),Z6439,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7678 u92 92) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨Z887,(R (R Z5379 u36 36) u100 100),Z887,Z887⟩,⟨Z2147,Z6656,Z2147,Z2147⟩,(R u63 Z3140 63),(R (R Z4430 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),Z5417,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2237,(R Z6704 u118 118),Z2237,Z2237⟩,Z3203⟩,⟨⟨(R u70 Z285 70),(R (R Z4862 u36 36) u100 100),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1260 u26 26),(R Z5819 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2479 u40 40),(R Z7118 u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3437⟩,⟨⟨(R u79 Z543 79),Z5051,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1508,(R (R Z6188 u82 82) u92 92),Z1508,Z1508⟩,⟨Z2691,(R Z7284 u82 82),Z2691,Z2691⟩,Z3697⟩,⟨⟨(R u15 Z734 15),Z5262,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R Z6496 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u90 Z2995 90),(R Z7736 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4652 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5659,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2264 u36 36),(R (R Z6760 u82 82) u110 110),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4899,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5870,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2530 113),(R Z7177 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨Z591,Z5084,Z591,Z591⟩,⟨(R u90 Z1537 90),(R (R Z6227 u82 82) u118 118),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2768,(R (R Z7432 u92 92) u118 118),Z2768,Z2768⟩,Z3745⟩,⟨⟨(R u15 Z761 15),Z5303,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6552 u98 98),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3061 127),Z7782,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4108⟩⟩,⟨⟨⟨Z141,Z4720,Z141,Z141⟩,⟨(R u24 Z1077 24),(R (R Z5715 u36 36) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2318,(R Z6842 u98 98),Z2318,Z2318⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z415 1),Z4936,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z6007,Z1402,Z1402⟩,⟨(R u49 Z2547 49),(R (R (R Z7234 u82 82) u92 92) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3585⟩,⟨⟨(R u15 Z621 15),(R (R Z5156 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R Z6288 u118 118),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7641 u92 92) u118 118),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3800⟩,⟨⟨(R u79 Z793 79),(R (R Z5363 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2134 u106 106),Z6591,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3109,Z4244⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4786,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R Z5769 u36 36) u100 100) u106 106),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2369 u38 38),(R (R Z7049 u82 82) u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3321⟩,⟨⟨(R Z482 u26 26),Z4999,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1473,Z6135,Z1473,Z1473⟩,⟨(R u113 Z2632 113),(R (R Z7254 u82 82) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R Z693 u6 6),Z5204,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1783,(R (R Z6455 u92 92) u98 98),Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R (R Z7684 u92 92) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩,⟨⟨(R Z938 u23 23),Z5395,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2151,(R Z6668 u118 118),Z2151,Z2151⟩,(R u127 Z3154 127),Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22658 ok22658)
