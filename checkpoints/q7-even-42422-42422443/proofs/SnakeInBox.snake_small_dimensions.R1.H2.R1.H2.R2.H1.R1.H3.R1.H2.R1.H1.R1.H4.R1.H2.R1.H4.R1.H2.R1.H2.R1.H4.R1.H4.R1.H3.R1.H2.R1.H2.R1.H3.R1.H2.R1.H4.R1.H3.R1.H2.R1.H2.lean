import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s33100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008926176385433690) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 1004406080123928584) (lf 12282290311) (lf 12282290311)) (node (lf 8191291231262545068174) (lf 1098987168514957382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 1062940778772693030) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 9150287705672744402968) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089973376620322962) (lf 1062926485121916940) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999917328870719638) (lf 8707529810309797806088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105535) (lf 936849882931986480) (lf 2105535) (lf 2105535))) (node (node (lf 10470228117) (lf 8043744272225569259548) (lf 10470228117) (lf 10470228117)) (node (lf 68723570860061) (lf 860285396771553322) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 9002677717688710758412) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 9003056040948131495986) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 8043708263219759530048) (lf 103914654638229) (lf 103914654638229)) (node (lf 15637995657) (lf 1098976173398679602) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 8707628896098669903892) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 9003002007648207601732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 9297843639466133225488) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 1004423672310235144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079633) (lf 1099000918181838922) (lf 16175079633) (lf 16175079633)) (node (lf 9445854497302812360888) (lf 7674728331454972461094) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 9297996766251510611992) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 846758100181942292) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 945830694041813000) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 945863679390810160) (lf 8658034785) (lf 8658034785))) (node (node (lf 1677893641) (lf 9150404811357684154414) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 1062972119015325738) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 936825693676109836) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 7674737348549831868472) (lf 3408183) (lf 3408183))) (node (node (lf 778263) (lf 8043744299713359953998) (lf 778263) (lf 778263)) (node (lf 14698537163) (lf 882810542942093372) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 7231925398996240449556) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 9003074071839315427408) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 1080963975791165456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 860280996711710732) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 1044957723190165586) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250171) (lf 1062942977795948586) (lf 16846250171) (lf 16846250171))) (node (node (lf 114909770817677) (lf 8265123213309972791320) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136281) (lf 1044916484390510612) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 8117396129536604045320) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 990906273405468720) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1117024660661141550) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 122609103093808) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 8707691942095406694412) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 7748515319844572790844) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627507527822) (lf 1080983771698380886) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611403) (lf 1004411581708681284) (lf 15906611403) (lf 15906611403)) (node (lf 7852679219) (lf 7453331363877431509012) (lf 7852679219) (lf 7852679219)) (lf 3416479))) (node (node (node (lf 1138699) (lf 9150548910053085855760) (lf 1138699) (lf 1138699)) (node (lf 167129056133136) (lf 1004411577950584844) (lf 167129056133136) (lf 167129056133136)) (node (lf 761925) (lf 1099005867393450088) (lf 761925) (lf 761925)) (node (lf 139104664527069) (lf 8707809052178392956970) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013756563) (lf 7084387479601361141788) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 882796792805621798) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 8117504215927661133832) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457297) (lf 8560118010396182773810) (lf 3457297) (lf 3457297))) (node (node (lf 33537051025421) (lf 7896071256936496496698) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 860290894866645042) (lf 1630279) (lf 1630279)) (node (lf 2040041) (lf 8560235083095773691916) (lf 2040041) (lf 2040041)) (node (lf 3342667) (lf 8560235109484052758588) (lf 3342667) (lf 3342667))) (node (node (lf 10805780625) (lf 1135043461646352504) (lf 10805780625) (lf 10805780625)) (node (lf 1062970471896088716) (lf 1062972120760156228) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389599349) (lf 9002956945263654748180) (lf 8389599349) (lf 8389599349)) (lf 1116999920173121560)))) (node (node (node (node (lf 90119) (lf 1135030264486920288) (lf 90119) (lf 90119)) (node (lf 1368201) (lf 891817738707189768) (lf 1368201) (lf 1368201)) (node (lf 1712209) (lf 1004417079669555274) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 6936804525309719674918) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 1080959578281459736) (lf 10537246859) (lf 10537246859)) (node (lf 4094058517) (lf 1099000914021089292) (lf 4094058517) (lf 4094058517)) (node (lf 794711) (lf 7674593206973476683784) (lf 794711) (lf 794711)) (node (lf 2056383) (lf 1062950674377408560) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 8265123215508996046876) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 860290894329774122) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 8560036924712169029644) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 8117414170323392626744) (lf 3359023) (lf 3359023))) (node (node (lf 121508719730837) (lf 8043744292016778559552) (lf 121508719730837) (lf 121508719730837)) (node (lf 15638077577) (lf 882810542673657912) (lf 15638077577) (lf 15638077577)) (node (lf 200119438647402) (lf 846758097833033748) (lf 200119438647402) (lf 200119438647402)) (node (lf 3408225) (lf 8707800062571324244042) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 8264843985735028801552) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 1062924286098399240) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1004423677142073424) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410180968632) (lf 8707800042780114944038) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 9150449835259330035736) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1004410478975811604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1098953083654111240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050865) (lf 936857579513495600) (lf 17249050865) (lf 17249050865))) (node (node (lf 84122774184073) (lf 1080966176827719726) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 105015306240048) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1062926485121531916) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 8117504242315940200504) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 9298122896727891165262) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 936852082962071612) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055)) (node (lf 3178861) (lf 9003074078436385194076) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9739988966106397196292) (lf 9150422809263519252496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122169870) (lf 860285394758287372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089990970752647314) (lf 1099000918718709842) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329366077) (lf 7231952432688632627242) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936836693155233932) (lf 9150593950447406153752) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526455) (lf 1098983322371915796) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 7231970428395444469768) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 990907372917112880) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 1080969475899523126) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 122609640030256) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361843598311524) (lf 8560136003903971360780) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342661) (lf 7674737350748855124028) (lf 3342661) (lf 3342661))) (node (node (lf 4362346525) (lf 9150593984532266614870) (lf 4362346525) (lf 4362346525)) (node (lf 14027366541) (lf 936856481008582724) (lf 14027366541) (lf 14027366541)) (node (lf 16443662547) (lf 8707709960891962720276) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 1080987065535692816) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 936853735249412108) (lf 3959873587) (lf 3959873587)) (node (lf 565269) (lf 5460866824533992112136) (lf 565269) (lf 565269)) (node (lf 9445872513900345131196) (lf 828760191729549360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 936853736994242598) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 8707809033486695284744) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 8117414167024857743410) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 9298023806540972556346) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 882803389875388466) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763)) (node (lf 3211601) (lf 8707854098070271393852) (lf 3211601) (lf 3211601))) (node (node (lf 8265006124671490523280) (lf 1004379691844468744) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 61028197556295) (lf 909835989198389318) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 9003056024455457079316) (lf 139104933028083) (lf 139104933028083)) (lf 1116999921649516590)))) (node (node (node (node (lf 1204363) (lf 6715299469142098378768) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 909801897895477256) (lf 15637733513) (lf 15637733513)) (node (lf 184723389923344) (lf 1044946177043005514) (lf 184723389923344) (lf 184723389923344)) (node (lf 70926621024313) (lf 9002839861568947552294) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1187981) (lf 8264961083723387158552) (lf 1187981) (lf 1187981)) (node (lf 7852236857) (lf 105013292957716) (lf 7852236857) (lf 7852236857)) (node (lf 6510272537) (lf 6936741458422261956616) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 909830483788398640) (lf 1958111) (lf 1958111))) (node (node (lf 14429659287) (lf 9150593952646429409308) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 891817740988891178) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 8560054939110678544396) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 7305793459875714990136) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939724) (lf 8265123235300205346880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127556637982856) (lf 1004413779926663224) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941739) (lf 936830091722620948) (lf 1941739) (lf 1941739)) (node (lf 3514795) (lf 8117513262709334491216) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 7084333429808762830864) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422538) (lf 1098983321566609416) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6107586579) (lf 1062963874087403600) (lf 6107586579) (lf 6107586579)) (node (lf 8255135803) (lf 9003074048749571244070) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 8265069170114444247064) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 1004413777510744084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 8707664918298619166728) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 1062958370958917680) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 9298023799943902789678) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 105015977410608) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 8560090967907697573900) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 8117513249515194957880) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 9298140911126400680014) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 1004423675799896124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445818464107210014928) (lf 7453313349478921994260) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3342701))) (node (node (node (lf 1188963496839159812) (lf 9150449830861283524624) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131403384938639) (lf 860290892316508172) (lf 131403384938639) (lf 131403384938639)) (node (lf 958547) (lf 1062972122370768988) (lf 958547) (lf 958547)) (node (lf 114852675792889672658288700) (lf 8560136020396645777450) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 9298275989428408090648) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 105014500917286) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 7748479262460251439112) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 1044956066809086000) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 1080981570527608886) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 127558314950704) (lf 614467) (lf 614467)) (node (lf 197920146923622) (lf 7674737324360576057356) (lf 197920146923622) (lf 197920146923622)) (node (lf 3260743) (lf 7674755365147364638780) (lf 3260743) (lf 3260743))) (node (node (lf 6509830169) (lf 1080987070501748826) (lf 6509830169) (lf 6509830169)) (node (lf 15906611397) (lf 1004418178778546244) (lf 15906611397) (lf 15906611397)) (node (lf 16846315731) (lf 8117450179329202356244) (lf 16846315731) (lf 16846315731)) (lf 783705504496336912))) (node (node (node (lf 11476885643) (lf 9298275985030361579536) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 945832893937762316) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852498965) (lf 8117197971152999383048) (lf 7852498965) (lf 7852498965)) (node (lf 9445872510601273245884) (lf 945853783786012720) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 204821) (lf 8265006121918684200988) (lf 204821) (lf 204821)) (node (lf 9224227824150619963546) (lf 1044940128051331110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 9003074032256896827400) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7674728338052042227762) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 8265123232001670463546) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503909063) (lf 1004418177570586674) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 747678905225494548) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 9003074060844199149628) (lf 3162451) (lf 3162451))) (node (node (lf 1368103) (lf 860280996443275272) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 1004418178912763974) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913441010) (lf 801731996492890150) (lf 16913441010) (lf 16913441010)) (lf 1116999922857476160)))) (node (node (node (node (lf 1409359877) (lf 8043465042451602014224) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213000) (lf 1004417075240370184) (lf 127555698213000) (lf 127555698213000)) (node (lf 15101206735) (lf 1062960569982378058) (lf 15101206735) (lf 15101206735)) (node (lf 141303956283625) (lf 8117414160427787976742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301739535) (lf 7896044216647034552344) (lf 5301739535) (lf 5301739535)) (node (lf 1387172460931514418) (lf 860288693830090772) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 991257) (lf 828737101985349640) (lf 991257) (lf 991257)) (node (lf 2105473) (lf 1044938474622779440) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 9298275991627431346204) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 1004418177033715754) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 846753699786522636) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 8117450199120411656248) (lf 3391797) (lf 3391797))) (node (node (lf 778273) (lf 9298167925027583557696) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 1062954527768805432) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2072813) (lf 1062930883168043028) (lf 2072813) (lf 2072813)) (node (lf 3228003) (lf 8707854109065387671632) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 1080959577744588816) (lf 13355835527) (lf 13355835527)) (node (lf 1548429) (lf 666609717040283660) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 1099000918584492112) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 909820588183650346) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 8043744270026546003992) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 1004418175557320724) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 7305739390291907379208) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 1044946171204288560) (lf 17248821441) (lf 17248821441))) (node (node (lf 828750302635278484) (lf 8265123225404600696878) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96716463925156082222497824) (lf 122608700391472) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257831) (lf 7305739392490930634764) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 8707908139066776682552) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 1117024662808625230) (lf 1564823) (lf 1564823)) (node (lf 14027415693) (lf 1098983325056270396) (lf 14027415693) (lf 14027415693)) (node (lf 1153054011731804368) (lf 8560117993903508357140) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3449251))) (node (node (node (lf 10268844169) (lf 1080977169930895376) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664227982) (lf 882782499154460684) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241804309) (lf 1062977068226936936) (lf 6241804309) (lf 6241804309)) (node (lf 141304224719085) (lf 7748569353144496685098) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 9150368772665060474908) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 860288695038050342) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 9002857859474782650376) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 1099005860212703280) (lf 3195149) (lf 3195149))) (node (node (lf 14698111115) (lf 9150593966940080570422) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 134148203995184) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 8117504218126684389388) (lf 16712016103) (lf 16712016103)) (node (lf 3195211) (lf 8117504244514963456060) (lf 3195211) (lf 3195211))) (node (node (lf 10805813401) (lf 1135039062123446362) (lf 10805813401) (lf 10805813401)) (node (lf 1062970472298791108) (lf 1044942872669577284) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2007157) (lf 7748569341049868779540) (lf 2007157) (lf 2007157)) (lf 1116999919636250640))) (node (node (node (lf 15944059559947) (lf 7895909108658213191704) (lf 15944059559947) (lf 15944059559947)) (node (lf 102266796662930) (lf 1044940126306500620) (lf 102266796662930) (lf 102266796662930)) (node (lf 65426781003847) (lf 666607514862911496) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105595) (lf 1098976173398310960) (lf 2105595) (lf 2105595))) (node (node (lf 85772108734610) (lf 7896134290838605381660) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738222026781) (lf 1098983323579875366) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 8707800049377184710706) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 1117024661466447930) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995717) (lf 1044957721042681906) (lf 15637995717) (lf 15637995717)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187)) (node (lf 3178841) (lf 8707800059272789360708) (lf 3178841) (lf 3178841))) (node (node (lf 10847144912192639614982) (lf 1004400582565707784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 1044957722384859206) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 909818389160394790) (lf 16712130803) (lf 16712130803)) (lf 1008923977362178134))))) (node (node (node (node (node (lf 90117) (lf 1117012567442522202) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 882810539452432392) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297806) (lf 1099000917913403462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 1098969576328527910) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930116) (lf 9297861658262689251352) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094107699) (lf 1062972117002059788) (lf 4094107699) (lf 4094107699)) (node (lf 1108007568553951382) (lf 9002677715489687502856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 945857082320945200) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 8265105201110486532124) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1004400584847409194) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564941984) (lf 6789149493632830849036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 9003074055346641010738) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 8265069192104676802624) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638077637) (lf 1099000916571226162) (lf 15638077637) (lf 15638077637)) (node (lf 1639378441399517284) (lf 9002776801278559600660) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277149) (lf 8707800060372300988486) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 6420169578360718196752) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 1044940126038065160) (lf 12550791339) (lf 12550791339)) (node (lf 15101206673) (lf 945870277333106768) (lf 15101206673) (lf 15101206673)) (node (lf 1153058410315284664) (lf 8707755006783841157158) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 7896071238244798824472) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1004406080929234964) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 990866690986606600) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034753) (lf 990899676335603760) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410069) (lf 7084387489496965791790) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 1098983323848310826) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 945832893065068556) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9002902921859335503928) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 8265105228598277226574) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 1004410481660166204) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 7674647256766074994708) (lf 16175194319) (lf 16175194319)) (node (lf 3228009) (lf 9003002015344788996178) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 9150404794865009737744) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 1004396184787566604) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089990970954113218) (lf 1062972121699680338) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 1098971775351783466) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 9150566928849641881624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543129) (lf 1044957719029415956) (lf 4362543129) (lf 4362543129)) (node (lf 6241869853) (lf 8560117987306438590472) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 1044949469739221040) (lf 3219847) (lf 3219847))) (node (node (lf 1946378251) (lf 1135039059170656302) (lf 1946378251) (lf 1946378251)) (node (lf 869299194305118368) (lf 114362027737136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 8117450201319434911804) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 9150566962934502342742) (lf 1318945) (lf 1318945)) (node (lf 14832722061) (lf 909834889686761540) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 7674692292762348781588) (lf 7718199347) (lf 7718199347)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 8265123208911926280208) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381430800) (lf 909832137485139980) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 958557) (lf 1099008064269221996) (lf 958557) (lf 958557)) (node (lf 139104664527037) (lf 8707854088174666743850) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161240211) (lf 7896044218846057807900) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1004410480183771174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 8560226073697495678984) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 9002839868166017318962) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 8265006138411358617658) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 846774592856358962) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 8707809035685718540300) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 8707809062073997606972) (lf 3359055) (lf 3359055))) (node (node (lf 12953329817) (lf 122604942254092) (lf 12953329817) (lf 12953329817)) (node (lf 1062970472298741900) (lf 1098986074036666436) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 991349) (lf 8707854076080038838292) (lf 991349) (lf 991349)) (lf 963877533110681628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355549569144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 891787499385962504) (lf 1908903) (lf 1908903)) (node (lf 53331750412305) (lf 1004418179181199434) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 7231952430489609371686) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 9150368770466037219352) (lf 1155211) (lf 1155211)) (node (lf 7852236851) (lf 860278798225293332) (lf 7852236851) (lf 7852236851)) (node (lf 991319) (lf 8707610875103090622472) (lf 991319) (lf 991319)) (node (lf 2023663) (lf 1098979471933243440) (lf 2023663) (lf 2023663))) (node (node (lf 10268893331) (lf 1080983767806066716) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 1004406082405629994) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 8707610877302113878028) (lf 876645) (lf 876645)) (node (lf 3522863) (lf 8560136028093227171896) (lf 3522863) (lf 3522863))) (node (node (lf 6936696433977169445004) (lf 8265105220901695832128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127557309087940) (lf 882806688410271800) (lf 127557309087940) (lf 127557309087940)) (node (lf 1639378441399517284) (lf 882786895388868628) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440993) (lf 9002947967751213940810) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617434119) (lf 1080949682139791376) (lf 2617434119) (lf 2617434119)) (node (lf 15772115115) (lf 1062954524547579912) (lf 15772115115) (lf 15772115115)) (node (lf 7718232147) (lf 1044949475577888848) (lf 7718232147) (lf 7718232147)) (node (lf 2056315) (lf 9002947947960004640806) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 9298023787849274884120) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 891794096455729172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 6789203534629336137736) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050849) (lf 945864778902454320) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 9150422825756193669166) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564859) (lf 122607492284464) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1098955282677366796) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 8265123242996786741326) (lf 1564833) (lf 1564833)) (node (lf 15772246155) (lf 1004417078730031164) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 6936804515414115024916) (lf 16040911023) (lf 16040911023)) (lf 3195245))) (node (node (node (lf 1188959098322862084) (lf 7896071233846752313360) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 91277957943850287122137102) (lf 1004400582834143244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 1044956066809110620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 9002839863767970807850) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233928) (lf 9298167903037351002136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115288719513) (lf 1098959680724262932) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057693) (lf 7305757404690416893960) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 1044950569250865200) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 9150449851752004452406) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 120959097602096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361843598311524) (lf 8707709956493916209164) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162439) (lf 8117459208518689669180) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 9298167937122211463254) (lf 6509830173) (lf 6509830173)) (node (lf 15906611409) (lf 1004417079266902084) (lf 15906611409) (lf 15906611409)) (node (lf 16443662515) (lf 9002857866071852417044) (lf 16443662515) (lf 16443662515)) (lf 3408255))) (node (node (node (lf 11476770955) (lf 9150593946049359642640) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 936825694683004940) (lf 3691405331) (lf 3691405331)) (node (lf 958485) (lf 6789032397843495747592) (lf 958485) (lf 958485)) (node (lf 9445872513900345000124) (lf 846774590507466800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329107) (lf 9297996768450533867548) (lf 1946329107) (lf 1946329107)) (node (lf 7010609527555859234970) (lf 1004418176765280294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 8707854069482969071624) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 8560136024794692288562) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 8265069188806141919290) (lf 51131384569877) (lf 51131384569877)) (node (lf 14430101703) (lf 1004410480989077554) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 8707908114877520871436) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 9003002003250161090620) (lf 3244369) (lf 3244369))) (node (node (lf 319523) (lf 666607518017028104) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 936857586962661446) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110105330) (lf 9003074038853966594068) (lf 138555110105330) (lf 138555110105330)) (lf 131954483134528)))) (node (node (node (node (lf 1597587) (lf 6862873421732043227152) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 1004413776705437704) (lf 1515657) (lf 1515657)) (node (lf 184724396580880) (lf 1044946171204460618) (lf 184724396580880) (lf 184724396580880)) (node (lf 8121032761) (lf 7231970444888118886438) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286285) (lf 1080963976328036376) (lf 1286285) (lf 1286285)) (node (lf 7852204053) (lf 122605479002132) (lf 7852204053) (lf 7852204053)) (node (lf 8120885273) (lf 7674611221371986198536) (lf 8120885273) (lf 8120885273)) (node (lf 1958079) (lf 936852081955274800) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 9298167905236374257692) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 909832139498405930) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 8707628891700623392780) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 7453367412465659838520) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 1080983770221985856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127557309087880) (lf 936849883938816056) (lf 127557309087880) (lf 127557309087880)) (node (lf 16980517101) (lf 945837291111579668) (lf 16980517101) (lf 16980517101)) (node (lf 3539297) (lf 8560235120479169036368) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 7895990169053459496976) (lf 11208302727) (lf 11208302727)) (node (lf 1548459) (lf 1098953083654496264) (lf 1548459) (lf 1548459)) (node (lf 63228026216531) (lf 1062963868517261392) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599027) (lf 828755793683021866) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 1080977170467766296) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 936830092729516052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 9002812823478508863496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 1098987168514752560) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349897) (lf 1080977171944161326) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222010417) (lf 122608163455024) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040927463) (lf 9002812825677532119052) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9002956965054864048184) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 1080987069696442446) (lf 1564827) (lf 1564827)) (node (lf 14027415749) (lf 1044940129527726140) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011731837160) (lf 7674674278363839266836) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3285391))) (node (node (node (lf 10268778631) (lf 9298023783451228373008) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 846753702135431180) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 679957) (lf 1098999268176199772) (lf 679957) (lf 679957)) (node (lf 114852675792889672121417788) (lf 8707709972986590625834) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 7084333436405832597532) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297241) (lf 122606686961702) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 8117414143935113560072) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 1062970465587003440) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 9150548930943806783542) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 129755190755376) (lf 680003) (lf 680003)) (node (lf 197920146923620) (lf 8560181039900245147660) (lf 197920146923620) (lf 197920146923620)) (node (lf 3293511) (lf 8560199080687033729084) (lf 3293511) (lf 3293511))) (node (node (lf 4362346513) (lf 9150593986731289870426) (lf 4362346513) (lf 4362346513)) (node (lf 14832672909) (lf 990899676537126980) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699)) (lf 131951059296272))) (node (node (node (lf 13624500363) (lf 6715317487938654404632) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1004418175020449804) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852302357) (lf 8559919828922833928200) (lf 7852302357) (lf 7852302357)) (node (lf 1056863) (lf 990889780730806320) (lf 1056863) (lf 1056863))) (node (node (lf 1946329093) (lf 1080969474154692636) (lf 1946329093) (lf 1946329093)) (node (lf 9224227823600260169882) (lf 1044957720237375526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 666609713886167052) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 1080983769819332666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430036103) (lf 990896933328093234) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 6789149498030877360148) (lf 15906726059) (lf 15906726059)) (node (lf 3195219) (lf 7674737355146901635140) (lf 3195219) (lf 3195219))) (node (node (lf 56628540203047) (lf 105012487651336) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 990900776048754758) (lf 131405666967751) (lf 131405666967751)) (node (lf 16913465589) (lf 828753594659766310) (lf 16913465589) (lf 16913465589)) (lf 1008919579315667022)))) (node (node (node (node (lf 4630585349) (lf 8264825971336519286800) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 945830694914506760) (lf 1400875) (lf 1400875)) (node (lf 1843409) (lf 1062972121162809418) (lf 1843409) (lf 1843409)) (node (lf 141303956283577) (lf 8560136018197622521894) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301985295) (lf 8264979098121896673304) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966112276) (lf 828743701672427540) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8120967193) (lf 846751500763267080) (lf 8120967193) (lf 8120967193)) (node (lf 8658067577) (lf 1062952873400696880) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 6863008546213539004462) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472861) (lf 1004423674591936554) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 882782497342357516) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 8560172056890246201400) (lf 3424565) (lf 3424565))) (node (node (lf 221207) (lf 1117024661869101120) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 1062972119954849848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1098959680723877908) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 9003002014245277368400) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 9150368766067990708240) (lf 11208417415) (lf 11208417415)) (node (lf 1941693) (lf 1004384090159480844) (lf 1941693) (lf 1941693)) (node (lf 133605361377491) (lf 990907373118521426) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 936842186350526506) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429036952849072140) (lf 8265105198911463276568) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 990873288258060308) (lf 8120639543) (lf 8120639543)) (node (lf 6510321755) (lf 7453313342881852227592) (lf 6510321755) (lf 6510321755)) (node (lf 9482761497348356702400) (lf 1062960569982206000) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 828746454143238280) (lf 1080983769014026286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96718788228421268288241696) (lf 108864469516336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 9003056044246666379320) (lf 3506497) (lf 3506497))) (node (node (lf 1826967) (lf 1135039061318139982) (lf 1826967) (lf 1826967)) (node (lf 14832722117) (lf 1099000917242314812) (lf 14832722117) (lf 14832722117)) (node (lf 1153054011597586640) (lf 8707691946493453205524) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3187075))) (node (node (node (lf 10268844169) (lf 8043744265628499492880) (lf 10268844169) (lf 10268844169)) (node (lf 35737416622097) (lf 1004410478438940684) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852417093) (lf 1062977062656868447) (lf 7852417093) (lf 7852417093)) (node (lf 141304224719069) (lf 8560226092389193351210) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 1004403883113906214) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 7674728314962298044424) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 1099008059235991600) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 9298167919530025418806) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 134155384815664) (lf 1728707) (lf 1728707)) (node (lf 1908967) (lf 8560226075896518934540) (lf 1908967) (lf 1908967)) (node (lf 3244363) (lf 8560226102284798001212) (lf 3244363) (lf 3244363))) (node (node (lf 10805813393) (lf 1117024664016584800) (lf 10805813393) (lf 10805813393)) (node (lf 990906280788394124) (lf 1044957722250641476) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8121131123) (lf 8117504222524730900500) (lf 8121131123) (lf 8121131123)) (lf 963877532842246168))) (node (node (node (lf 9887580933094851559428) (lf 8043483061248158040088) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390700723) (lf 1044912086343999500) (lf 133053390700723) (lf 133053390700723)) (node (lf 47834326425623) (lf 6789068426640514777096) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105591) (lf 846777889042399280) (lf 2105591) (lf 2105591))) (node (node (lf 85772108734610) (lf 8043708243428550230044) (lf 85772108734610) (lf 85772108734610)) (node (lf 68723839311931) (lf 1099000915765919782) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 8117234002149041668108) (lf 6510321745) (lf 6510321745)) (node (lf 3227943) (lf 9002947954557074407474) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186389) (lf 1135039059975962682) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277897) (lf 1062954527366152242) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 765693303735009300) (lf 16846250155) (lf 16846250155)) (node (lf 3227993) (lf 9002947964452679057476) (lf 3227993) (lf 3227993))) (node (node (lf 12282355879) (lf 860288693024784392) (lf 12282355879) (lf 12282355879)) (node (lf 113813078204559) (lf 1062958376529264710) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 936839987327270950) (lf 16712130791) (lf 16712130791)) (lf 131955757334563))))) (node (node (node (node (node (lf 286725) (lf 131956429316192) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 882780300131205128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125265038) (lf 936859785985917002) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 6789203551122010554406) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720907) (lf 6715398552731947221016) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825623061) (lf 1098983321835044876) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553853078) (lf 6789149491433807593480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056431) (lf 990893079265738800) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 1080981568782778396) (lf 3691192343) (lf 3691192343)) (node (lf 8389140541) (lf 860288695306485802) (lf 8389140541) (lf 8389140541)) (node (lf 9445746397716005126304) (lf 6936723446222775697420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309867) (lf 7231970454783723536440) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 1080977173152120896) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027366537) (lf 860290895269298232) (lf 14027366537) (lf 14027366537)) (node (lf 1639378441399517284) (lf 801722100888240148) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 7084252365015470014480) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 1044909887320743944) (lf 11745452171) (lf 11745452171)) (node (lf 16174948497) (lf 1004418179583852624) (lf 16174948497) (lf 16174948497)) (node (lf 1121531563521933496) (lf 7748569350945473429542) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 8265006119719660945432) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508519) (lf 882810540257738772) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 1044909887320358920) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657838145) (lf 1062957271447273520) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825410057) (lf 8043618181331607306286) (lf 3825410057) (lf 3825410057)) (node (lf 516151) (lf 1098971775352168490) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 990868890009862156) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 9002920936257845018680) (lf 3506487) (lf 3506487))) (node (node (lf 1319067) (lf 1080981572138221646) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 1004413780195098684) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 7748434233061047418900) (lf 16040943823) (lf 16040943823)) (node (lf 3309929) (lf 8707908153360427843666) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 9297978747454954586128) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189316623) (lf 105012756086796) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 1098993770618060882) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 7674647268860702900266) (lf 2072701) (lf 2072701))) (node (node (lf 7674566190327676371080) (lf 9298140881439586730008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120705081) (lf 1062954525352886292) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 8707691939896383438856) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 1062963868517138480) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 9298276001523035996206) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 122609505796144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 7674692288364302270476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8560172059089269456956) (lf 3227973) (lf 3227973))) (node (node (lf 2214830105) (lf 9298140915524447191126) (lf 2214830105) (lf 2214830105)) (node (lf 14832771269) (lf 909834883244310596) (lf 14832771269) (lf 14832771269)) (node (lf 16577896691) (lf 8117414150532183326740) (lf 16577896691) (lf 16577896691)) (lf 3506557))) (node (node (node (lf 5033271307) (lf 1080983767000760336) (lf 5033271307) (lf 5033271307)) (node (lf 167130062790672) (lf 909804096918732812) (lf 167130062790672) (lf 167130062790672)) (node (lf 761877) (lf 1099008059235991647) (lf 761877) (lf 761877)) (node (lf 139104664395965) (lf 8707908131370195288106) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161436819) (lf 8264979100320919928860) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1004411579695415334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 8707800026287440527368) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3424537) (lf 7231970451485188653106) (lf 3424537) (lf 3424537))) (node (node (lf 33537319477261) (lf 1080969476167958586) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027664488512300269574) (lf 1004406082942500914) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 8560280119092047478796) (lf 8255283307) (lf 8255283307)) (node (lf 3490127) (lf 9002956967253887303740) (lf 3490127) (lf 3490127))) (node (node (lf 15100813465) (lf 105013293342740) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 1098986069003329604) (lf 1695823) (lf 1695823)) (node (lf 1024117) (lf 9003001981259928535060) (lf 1024117) (lf 1024117)) (lf 1008913529384468508)))) (node (node (node (node (lf 1138823) (lf 1135043458626453624) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 1004411577682149384) (lf 12416508041) (lf 12416508041)) (node (lf 184724396580942) (lf 990902975072010314) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131113) (lf 7674674288259443916838) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537279629) (lf 7084369463003828371480) (lf 10537279629) (lf 10537279629)) (node (lf 7852154901) (lf 1004393986301149204) (lf 7852154901) (lf 7852154901)) (node (lf 712729) (lf 765686706665242632) (lf 712729) (lf 712729)) (node (lf 2023647) (lf 882808885621522480) (lf 2023647) (lf 2023647))) (node (node (lf 10268893319) (lf 9298140883638609985564) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187741) (lf 882810541734133802) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 765688905688498188) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 8707709980683172020280) (lf 3178801) (lf 3178801))) (node (node (lf 8117288054694580748428) (lf 1080981571198697536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114362498449544) (lf 1004410481391730744) (lf 114362498449544) (lf 114362498449544)) (node (lf 200119438647396) (lf 891794094777827348) (lf 200119438647396) (lf 200119438647396)) (node (lf 3473761) (lf 8707854105766852788298) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 9150287701274697891856) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 1062924286098661384) (lf 15771984011) (lf 15771984011)) (node (lf 5839151123) (lf 1044949469739343952) (lf 5839151123) (lf 5839151123)) (node (lf 8389615707) (lf 8707809049979369701414) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 7896134288639582126104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1004411578487455764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 6936777487219280986120) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050817) (lf 990900775847247920) (lf 17249050817) (lf 17249050817))) (node (node (lf 88520954912905) (lf 1080969475362652206) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 105015708942384) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 6789203536828359393292) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8707800052675719594040) (lf 3440955) (lf 3440955))) (node (node (lf 1826977) (lf 1080983771161509966) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1004418178241675324) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7231952420594004721684) (lf 16040714415) (lf 16040714415)) (lf 3244397))) (node (node (node (lf 1188963496369373188) (lf 8265006115321614434320) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 96218744414351) (lf 860288693293219852) (lf 96218744414351) (lf 96218744414351)) (node (lf 761939) (lf 1044957723861254236) (lf 761939) (lf 761939)) (node (lf 68726792364093) (lf 7674692304856976687146) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 936836693155217544) (lf 1117024659184746520) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136902151184567) (lf 1099000914557960212) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 7453331357280361742344) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 1062964968028782640) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 8265069186607118663734) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 122610311200816) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 9002857861673805905932) (lf 197919140266084) (lf 197919140266084)) (node (lf 3211591) (lf 8560181066288524214332) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 1117024663345496150) (lf 2214797329) (lf 2214797329)) (node (lf 14832771213) (lf 945863686705791044) (lf 14832771213) (lf 14832771213)) (node (lf 16577880275) (lf 7674728321559367811092) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 11476787339) (lf 1117024658647875600) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 1004417075508805644) (lf 7717969971) (lf 7717969971)) (node (lf 7852499013) (lf 6936606350433440595976) (lf 7852499013) (lf 7852499013)) (node (lf 9445872513899808129212) (lf 882803388063301680) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946361877) (lf 7896071240443822080028) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150620029098) (lf 990896932522786854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 9003001974662858768392) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 8707709977384637136946) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569869) (lf 8265105217603160948794) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503843527) (lf 891810589130145842) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 9003056020057410568204) (lf 16040960235) (lf 16040960235)) (node (lf 3293521) (lf 8707908141265799938108) (lf 3293521) (lf 3293521))) (node (node (lf 352291) (lf 1004384089891045384) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 936857580520210502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138555110105330) (lf 7674611237864660615206) (lf 138555110105330) (lf 138555110105330)) (lf 1116998268757737507)))) (node (node (node (node (lf 106662426919046) (lf 7084234350616960499728) (lf 106662426919046) (lf 106662426919046)) (node (lf 1908921) (lf 936853734980976648) (lf 1908921) (lf 1908921)) (node (lf 1712335) (lf 1044957722653294666) (lf 1712335) (lf 1712335)) (node (lf 136905775554793) (lf 7305757421183091310630) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1171471) (lf 9150404799263056248856) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 860285395295158292) (lf 7852236821) (lf 7852236821)) (node (lf 991329) (lf 8707628889501600137224) (lf 991329) (lf 991329)) (node (lf 1827007) (lf 945859281344233520) (lf 1827007) (lf 1827007))) (node (node (lf 14429642899) (lf 1117024659453181980) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 1004413778987139114) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 801717702841729036) (lf 1892547) (lf 1892547)) (node (lf 3326257) (lf 7674728341350577111096) (lf 3326257) (lf 3326257))) (node (node (lf 8117414157133615890572) (lf 1080987068756918336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127557309071496) (lf 1004418177973239864) (lf 127557309071496) (lf 127557309071496)) (node (lf 16980517101) (lf 990873288056373268) (lf 16980517101) (lf 16980517101)) (node (lf 3162467) (lf 8707809073069113884752) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 8043564121643404345360) (lf 13355786375) (lf 13355786375)) (node (lf 1400973) (lf 1099000913752653832) (lf 1400973) (lf 1400973)) (node (lf 50033618214931) (lf 1062972121565462608) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 846770192460939306) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398541) (lf 9150512885654113337368) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 1004417076045676564) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 6936804508817045258248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 936859778536783920) (lf 17248952545) (lf 17248952545))) (node (node (lf 6789122479188201341064) (lf 9150512897748741242926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221944865) (lf 107764957872176) (lf 35738221944865) (lf 35738221944865)) (node (lf 16577798375) (lf 6936804511016068513804) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 8707854095871248138296) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 9150593980134220103758) (lf 1826971) (lf 1826971)) (node (lf 14832771275) (lf 1062954528037240892) (lf 14832771275) (lf 14832771275)) (node (lf 1085498367919587536) (lf 7748461254658811691028) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023))) (node (node (node (lf 10268778631) (lf 7896134284241535614992) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664260774) (lf 1004406080392364044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241804357) (lf 1098999263142862940) (lf 6241804357) (lf 6241804357)) (node (lf 139105067245789) (lf 9002857878166480322602) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570453523) (lf 8264925057125391384604) (lf 5570453523) (lf 5570453523)) (node (lf 12953526425) (lf 860285396503117862) (lf 12953526425) (lf 12953526425)) (node (lf 123709890977949) (lf 8560136001704948105224) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326217) (lf 1098999263142838320) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 8265123229802647207990) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 129757338239024) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 8707773006888699510796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 8707773033276978577468) (lf 3342663) (lf 3342663))) (node (node (lf 6509830161) (lf 9298167939321234718810) (lf 6509830161) (lf 6509830161)) (node (lf 15906414733) (lf 1004423676336767044) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 9002902902068126203924) (lf 16309182643) (lf 16309182643)) (lf 131951059558416))) (node (node (node (lf 7453250302387237781643) (lf 6862891440528599253016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 990868890211549196) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 1044932977064558640) (lf 1007711) (lf 1007711))) (node (node (lf 237589) (lf 9150449837458353291292) (lf 237589) (lf 237589)) (node (lf 1548349) (lf 1062954526560845862) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 6789068428839538032652) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 9002920932959310135346) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 1080987068354265146) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489704943750) (lf 1004423675128807474) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 6936723450620822208532) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 7674755369545411149892) (lf 3227987) (lf 3227987))) (node (node (lf 10847144912193109418018) (lf 122604673695752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912858267791) (lf 1004423676470984774) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 846767993437683750) (lf 8121147447) (lf 8121147447)) (lf 131955220398115)))) (node (node (node (node (lf 1409392645) (lf 1080947483116503056) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1004418174752014344) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1974481) (lf 1098989372571549770) (lf 1974481) (lf 1974481)) (node (lf 136905641238713) (lf 8707709970787567370278) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 1080966175351324696) (lf 9731956875) (lf 9731956875)) (node (lf 1387172460931514388) (lf 1004403881905946644) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1549304248956272664) (lf 882780298319101960) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658067553) (lf 1098981670956531760) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 7084369475098456277038) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 1044940128319766570) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319426) (lf 891789696731316236) (lf 133056612319426) (lf 133056612319426)) (node (lf 3506485) (lf 8707746009480191049784) (lf 3506485) (lf 3506485))) (node (node (lf 221199) (lf 1135039060378615872) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 1098983324787834936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 6789203541226405904404) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 8707908152260916215888) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 1941645) (lf 860278797688422412) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 1004423677276291154) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315707) (lf 945849385739485226) (lf 16846315707) (lf 16846315707))) (node (node (lf 114908697059469) (lf 1080981568514342936) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558553) (lf 1004423673115541524) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 7674674271766769500168) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 1098989367538040880) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 1080987067548958766) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288176160) (lf 122608834625584) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 7748461250260765179916) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881))) (node (node (lf 1564815) (lf 9298276019115222040654) (lf 1564815) (lf 1564815)) (node (lf 15906463941) (lf 891820491177246788) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771)) (lf 3219847))) (node (node (node (lf 1187977) (lf 8265105194513416765456) (lf 1187977) (lf 1187977)) (node (lf 1369129474381430800) (lf 891817738975625228) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5570600981) (lf 1062977070374420584) (lf 5570600981) (lf 5570600981)) (node (lf 141304224719037) (lf 8707800044979138199594) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161191059) (lf 1080963976596471836) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 860290894061338662) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980386013) (lf 7674755336560062316552) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1117024661198012470) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 860288695843356722) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 8707800028486463782924) (lf 16712081641) (lf 16712081641)) (node (lf 3260747) (lf 8707800054874742849596) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 1135039062526099552) (lf 12953329821) (lf 12953329821)) (node (lf 1062963874826322060) (lf 1062957277017636932) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 958579) (lf 9002947938064399990804) (lf 958579) (lf 958579)) (lf 1008913529116033048))) (node (node (node (lf 1206973497100812292) (lf 8264843990133075312664) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133053122240658) (lf 1044957718492545036) (lf 133053122240658) (lf 133053122240658)) (node (lf 118211661586583) (lf 6936642379230459625480) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 882806686598234160) (lf 2105583) (lf 2105583))) (node (node (lf 10201768082) (lf 8265069172313467502620) (lf 10201768082) (lf 10201768082)) (node (lf 4094124061) (lf 105014769352746) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 8559955859918876213260) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309863) (lf 9002956961756329164850) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 9298276008120105762874) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638077639) (lf 1062972119552196658) (lf 15638077639) (lf 15638077639)) (node (lf 15772246187) (lf 6789167512429386874900) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 8117513256112264724548) (lf 3277145) (lf 3277145))) (node (node (lf 11745419399) (lf 1004403881100640264) (lf 11745419399) (lf 11745419399)) (node (lf 131405532684431) (lf 1062958370959122502) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 990883183661023270) (lf 16712130775) (lf 16712130775)) (lf 1117010368419266646))))) (node (node (node (node (node (lf 548869) (lf 1117015865977405536) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 1004410478170505224) (lf 1515687) (lf 1515687)) (node (lf 8781650092016033906830) (lf 936859779543466058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 9002812839971183280166) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 8264925054926368129048) (lf 10537246859) (lf 10537246859)) (node (lf 7852204083) (lf 1098955282677751820) (lf 7852204083) (lf 7852204083)) (node (lf 9076798001593970114710) (lf 6936723444023752441864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 1044936275599491120) (lf 2056415) (lf 2056415))) (node (node (lf 5838675991) (lf 9150548916650155622428) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 1004403883382341674) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564843680) (lf 7674593209172499939340) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326251) (lf 7674692312553558081592) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 9150512907644345892928) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637979273) (lf 1004406083345154104) (lf 15637979273) (lf 15637979273)) (node (lf 200118431989860) (lf 828743699055116308) (lf 200118431989860) (lf 200118431989860)) (node (lf 3375457) (lf 8560226109981379395658) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 8043483056850111528976) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 1044957718224109576) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 990906273606893648) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 8560226090190170095654) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 1080969473886257176) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 882786897200971796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 1062924286098276360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050873) (lf 1098986069003108400) (lf 17249050873) (lf 17249050873))) (node (node (lf 84626873552489231146975240) (lf 8264979110216524578862) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1099000916034355242) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1044912086343614476) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 7748569360841078079544) (lf 3522871) (lf 3522871))) (node (node (lf 1319063) (lf 9150548944137946316878) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 936853738470637628) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 8117369114535909539860) (lf 16040943791) (lf 16040943791)) (node (lf 3342697) (lf 9003074072938827055186) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 1080966174814453776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026184060967) (lf 122604942131212) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771729391762) (lf 1098993765584724050) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329366109) (lf 9002812842170206535722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936828446616682632) (lf 1080987066072563736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120639513) (lf 1062972117538930708) (lf 8120639513) (lf 8120639513)) (node (lf 8389402717) (lf 9002839845076273135624) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 1098992666072973360) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 8265006136212335362102) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 115461539381296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 8117414146134136815628) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 9002893916859104002108) (lf 3293509) (lf 3293509))) (node (node (lf 2214830097) (lf 1080987070233313366) (lf 2214830097) (lf 2214830097)) (node (lf 15906513093) (lf 1004413780731969604) (lf 15906513093) (lf 15906513093)) (node (lf 16846332147) (lf 8560136008302017871892) (lf 16846332147) (lf 16846332147)) (lf 3539325))) (node (node (node (lf 5033517067) (lf 9298140877041540218896) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 1004413776973873164) (lf 1466419) (lf 1466419)) (node (lf 958533) (lf 1099008066416705644) (lf 958533) (lf 958533)) (node (lf 9445872513900345131228) (lf 9003074050948594499626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 1080966175619760156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 909832139229970470) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 9002947931467330224136) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7674692309255023198258) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 9150449853951027707962) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 882810542271004722) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 8707854071681992327180) (lf 7315742795) (lf 7315742795)) (node (lf 3178833) (lf 8560280145480326545468) (lf 3178833) (lf 3178833))) (node (node (lf 15101075617) (lf 860264503768612872) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 1099000917779185732) (lf 44535523139655) (lf 44535523139655)) (node (lf 958565) (lf 8707908119275567382548) (lf 958565) (lf 958565)) (lf 131954482987054)))) (node (node (node (node (lf 1204359) (lf 5756068777307456864272) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 909832137216704520) (lf 15637880999) (lf 15637880999)) (node (lf 1513262256791076880) (lf 1004423676739420234) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121131065) (lf 8707691956389057855526) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537279629) (lf 7896026202248525037592) (lf 10537279629) (lf 10537279629)) (node (lf 4094107669) (lf 860280997248581652) (lf 4094107669) (lf 4094107669)) (node (lf 8120967255) (lf 6789167505832317108232) (lf 8120967255) (lf 8120967255)) (node (lf 2023615) (lf 891816085010481200) (lf 2023615) (lf 2023615))) (node (node (lf 12282175639) (lf 1080987066340999196) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472891) (lf 1004410480452206634) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 7674611223571009454092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 9002857885863061717048) (lf 3211569) (lf 3211569))) (node (node (lf 8117414157133615939732) (lf 9150548936441364922432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1044949476048404616) (lf 891817741928415288) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16980484331) (lf 909808493555744788) (lf 16980484331) (lf 16980484331)) (node (lf 3490145) (lf 8707908148962381332554) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 9297861653864642740240) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 1062972116733624328) (lf 102816082649227) (lf 102816082649227)) (node (lf 7718264915) (lf 1044957723055947856) (lf 7718264915) (lf 7718264915)) (node (lf 8389615675) (lf 8707908129171172032550) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 8043708241229526974488) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 909808494965243924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7674647250169005228040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 1044943972181000240) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715631349909) (lf 9150449847353957941294) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564847) (lf 122607894986800) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 7674647252368028483596) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 9002947957855609290808) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 9150566958536455831630) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 990896933999181884) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 7305739396888977145876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933))) (node (node (node (lf 1188963496839159814) (lf 1080969473349386256) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 131403384971407) (lf 1004403881369075724) (lf 131403384971407) (lf 131403384971407)) (node (lf 680005) (lf 1062970465587028060) (lf 680005) (lf 680005)) (node (lf 114852675792889672658419772) (lf 8117414162626811232298) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1204243) (lf 1135039057694261272) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 860280998456541222) (lf 12416639129) (lf 12416639129)) (node (lf 12839492374438441861148) (lf 7674692286165279014920) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3211529) (lf 1098993765584617520) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 8265105215404137693238) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 127556167467056) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 7674728317161321299980) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227975) (lf 8707755018878469062716) (lf 3227975) (lf 3227975))) (node (node (lf 4362346521) (lf 1135039061855010902) (lf 4362346521) (lf 4362346521)) (node (lf 15906513037) (lf 945863680263340100) (lf 15906513037) (lf 15906513037)) (node (lf 16577880243) (lf 7748515297854340235284) (lf 16577880243) (lf 16577880243)) (lf 3539327))) (node (node (node (lf 13624270987) (lf 1135039057157390352) (lf 13624270987) (lf 13624270987)) (node (lf 7717937171) (lf 945860934504169484) (lf 7717937171) (lf 7717937171)) (node (lf 6241689621) (lf 7674476113383164837896) (lf 6241689621) (lf 6241689621)) (node (lf 9335178535360133824700) (lf 936846584397054000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946361877) (lf 8043645193033766928412) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150620029082) (lf 1004423674323501094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 8707908112678497615880) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 9002857882564526833714) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 1080981570796044346) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893165191) (lf 936846585403932722) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 9003074034455920082956) (lf 16846266603) (lf 16846266603)) (node (lf 3342673) (lf 9003056046445689634876) (lf 3342673) (lf 3342673))) (node (node (lf 417827) (lf 860278797419986952) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 1004417079401119814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16645005554) (lf 8707628905994274553894) (lf 16645005554) (lf 16645005554)) (lf 1116998268757762112)))) (node (node (node (node (lf 872488965) (lf 7895891089861657165840) (lf 872488965) (lf 872488965)) (node (lf 1908873) (lf 936823495659749384) (lf 1908873) (lf 1908873)) (node (lf 15101206735) (lf 1062960575552520266) (lf 15101206735) (lf 15101206735)) (node (lf 136905775554745) (lf 7674692302657953431590) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 7084387477402337886232) (lf 3154255887) (lf 3154255887)) (node (lf 1387141674337452052) (lf 1004400583371014164) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 794649) (lf 801715503818473480) (lf 794649) (lf 794649)) (node (lf 9445859000902036996286) (lf 990895278289027120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 1135039057962696732) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 936853737262678058) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 828739301008605196) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 7748515317645549535288) (lf 3375413) (lf 3375413))) (node (node (lf 270363) (lf 9150593972437638709312) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1044940129259290680) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 1044916484390125588) (lf 1974509) (lf 1974509)) (node (lf 3195235) (lf 9002956978249003581520) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 8264925050528321617936) (lf 11208351879) (lf 11208351879)) (node (lf 1941675) (lf 860268902083624972) (lf 1941675) (lf 1941675)) (node (lf 63228026183699) (lf 1098992666073096272) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599003) (lf 882798990016774186) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398537) (lf 9298086838244058185752) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 945837291984273428) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 7231952413996934955016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 990902974870536240) (lf 17248952513) (lf 17248952513))) (node (node (lf 720660063086346376) (lf 1080981569990737966) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 70922862567473) (lf 107758515421232) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638257863) (lf 7231952416195958210572) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 9003002001051137835064) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 9298167932724164952142) (lf 1237135) (lf 1237135)) (node (lf 15906513099) (lf 1062972120223285308) (lf 15906513099) (lf 15906513099)) (node (lf 1153054011731837136) (lf 8117396136133673811988) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3252619))) (node (node (node (lf 1122439) (lf 8265069165716397735952) (lf 1122439) (lf 1122439)) (node (lf 1071961176664260750) (lf 882810539720867852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499027) (lf 1099000919389798492) (lf 7852499027) (lf 7852499027)) (node (lf 139105067245757) (lf 7674728333653995716650) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10134659219) (lf 1080959578549895196) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1004400584578973734) (lf 16711688377) (lf 16711688377)) (node (lf 16980353243) (lf 8707709954294892953608) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 1062977062656868400) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1080987068085829686) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 134153237332016) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 7748569336651822268428) (lf 16712016103) (lf 16712016103)) (node (lf 3162443) (lf 7748569363040101335100) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 1117024663613931610) (lf 6510092321) (lf 6510092321)) (node (lf 15906611341) (lf 1044942878508122180) (lf 15906611341) (lf 15906611341)) (node (lf 9224480056519836713138) (lf 9002920916466635718676) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131954482741264))) (node (node (node (lf 1155085) (lf 7084252369413516525592) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 1004423672578670604) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839151175) (lf 9002641686692668473352) (lf 5839151175) (lf 5839151175)) (node (lf 115457138689183988937637950) (lf 1062947375842476080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657363) (lf 9298023790048298139676) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362575931) (lf 1062972118746890278) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 6936642381429482881036) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 8560226096787239862322) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 9298167921729048674362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027382981) (lf 1044940128856637490) (lf 14027382981) (lf 14027382981)) (node (lf 16040943787) (lf 8707610881700160389140) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 8560226106682844512324) (lf 3277139) (lf 3277139))) (node (node (lf 10847144907794593103878) (lf 860285394489851912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405666967695) (lf 1044943978019749958) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 891803990382477350) (lf 7986667575) (lf 7986667575)) (lf 981902379597906006)))) (node (node (node (node (lf 4630618117) (lf 9150269686876188377104) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 990866691188293640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712273) (lf 1098989367538212938) (lf 1712273) (lf 1712273)) (node (lf 1153058410315284712) (lf 9002857875967457067046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956871) (lf 9150422813661565763608) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 860290892853379092) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 936823494652854280) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 936856480001851440) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759285257) (lf 1080963977804431406) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 1062954526829281322) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 909804095509233676) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 9002893914660080746552) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 9298276011418640646208) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 1099000916973879352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 6936777493816350752788) (lf 16175194347) (lf 16175194347)) (node (lf 3178857) (lf 9003056057440805912656) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 7084369458605781860368) (lf 13356032135) (lf 13356032135)) (node (lf 129754989936780) (lf 1004393985764278284) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092909203) (lf 1044950569250971730) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250203) (lf 1044928579018031146) (lf 16846250203) (lf 16846250203))) (node (node (lf 114908697043081) (lf 9150548914451132366872) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023607) (lf 1044940126843371540) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 7748461248061741924360) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 945870276460675120) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635262088) (lf 9298167915131978907694) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96718788228421268019740704) (lf 111063492804656) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 8560117989505461846028) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 7674728343549600366652) (lf 3547567) (lf 3547567))) (node (node (lf 1826959) (lf 8265123247394833252438) (lf 1826959) (lf 1826959)) (node (lf 13624713357) (lf 891820484734795844) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 7231970434992514236436) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 1253513) (lf 1080981567977472016) (lf 1253513) (lf 1253513)) (node (lf 167130062790702) (lf 891789698409218060) (lf 167130062790702) (lf 167130062790702)) (node (lf 7852417045) (lf 1099005860212703327) (lf 7852417045) (lf 7852417045)) (node (lf 141304224522429) (lf 9002947950159027896362) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013723795) (lf 9297978754052024352796) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1004406082137194534) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8707773004689676255240) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 7674674294856513683506) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1135039059707527222) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 1004403883919212594) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974505) (lf 9002947933666353479692) (lf 1974505) (lf 1974505)) (node (lf 3293515) (lf 9002947960054632546364) (lf 3293515) (lf 3293515))) (node (node (lf 15100813469) (lf 9298276029010826690656) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472298791052) (lf 1062957271447494724) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8389599349) (lf 8117513229723985657876) (lf 8389599349) (lf 8389599349)) (lf 131954482806808))) (node (node (node (lf 1206980094371930122) (lf 1080949682676662296) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133053390676114) (lf 1062954524816015372) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553951430) (lf 8117233999950018412552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105567) (lf 891813885987192880) (lf 2105567) (lf 2105567))) (node (node (lf 10470203538) (lf 1080977170736201756) (lf 10470203538) (lf 10470203538)) (node (lf 8389107771) (lf 122606955397162) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942032) (lf 8707529812508821061644) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162411) (lf 9003001997752602951730) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 7896134310629814681664) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382921) (lf 1098976173398417458) (lf 14027382921) (lf 14027382921)) (node (lf 9224444023324234301610) (lf 6936741465019331723284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342681) (lf 9002956971651933814852) (lf 3342681) (lf 3342681))) (node (node (lf 15503581351) (lf 860290892048072712) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092566125297862) (lf 1062972120894373958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1044926379994775590) (lf 16712130743) (lf 16712130743)) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p33100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1e26d8fc684ab0cbc12a440789ee101a257c4f3095d0ec61ac83b0880313dc20043ff89ee0ffa202c4f708090ab619682ac85630cb415842b3865a0aca221c35b08850bce19582f285db0cac17642eb86560baa222c35b0889121e27a8486890b13d4242448389ea120a155c32d05550abe19682ae912b028c44a4fc586563f121bac35706e911261ad844888ff13d423f448189ea12021a2c32906890d1e194834686870ca41a1450389e2140a25bc4f3096d12ce27984b2896313cc25844b589e612d2280c4f10a0113fe27884fe8a0b13c428250c986ae4322862c2d3218942561ad9094a09f0774827500589ea4012803c32d200d1b963dc86e4a1ab107c06350d38a2617b2391c7b90e4543460a7818aa19f07741a450cd83c60d222a0c5410a721882865c1e5027918a6019862884a31a5c12881c0a19300fc2a18374a18f029c0518014a18b0cb42ff810f055d430e6ca8e9702ce34927d9c1571f654306228846b08ce373a223c35b088d42fe08890aca17b117c7be46f18e7e1bc285dc63905d942e624a848b1315168624c8495091622ea2cfc5a10b3e147285bc32d021e0aaa4c9c98d0852264a85ad0b5216e05ac0b68c68a16f31fc0b38c70a16b31f4636816919a542ce6e984531efd42c66f28f8108ba3e8a223c5d5088d42be0a68087031542b627a860506e21212855cacd189211745f350a99b963d9422e8f46a14f079409c444781ca111a4e9c4c30992274a852c391072a0fc41ba50a386b215f428e50a189e20794355850285df0cac177509f834a06bc09a509d83ca140a84dc56900c6143c10f879d0e0f1ccc3835099917e3ebc21489c8a12f0374224509589e613d4221453d8a8214f434b509384460bb2848c1d90269423e1ad80dd088d423631c82eea03f1aa480f508b8d5a0d1a844c35b088d421e29680270a9e421602690838f4a1b4e3c286d285e30cac1785081865618e4178507f829e064283ec69b0bc2194212cc32f04b141ee19481dd068541b68369072a0f3148c2a7421d83da018c10e507784aa41d62d585a70a3941ce0f68063044141c61ca8fc107210d2e35c834aa0df081c1578204a0db3fb436b506ba0d632640598d16a0d702d405b8c6aa0d3361c0908c98a0cf1a0c33c8626a0cb044424150638656171c2e582f2a0c306940d78136a0bf0cac2e385cb05d941760f6806704411d1e3c28746a0b706940d7813ca0b319942f9505781ea05c282ac3290d72079c1a350538d5a19b2828c6b903ce0d22827c31b209b1ab41a4504b8d3e0cea824c34d0a4e0d7a823c06320293f9e2928fe6a08b18cc35386968a0f0d5c27b84f506e904fe35c813e819b019c10f40c7819a06a4063413f89e2079c283413b8276069c09f444b81ca112a154c3250551410e00d835f009241063678742a07f006c00b8d4ea07b006c1af503b86ae00e40558374a07300547e58275055d1c263e48708a06f06ac0de80c4a06b1e24819c7c10dd540c6088813c8c6718d4319851ca05f15d42d7502d86520d2a0cec19d017512a60a384a8880713dc0558402a057136c18e866ea04b13a40eb902509fa40a639d878f8f221e3a813c3190cd140960eb833ea047043c0f182cb02794086318814905c5407e2cf8696a03b1754072827c832b171428e85fb0bdd064e0c981a50329404628790110b15406e298802d06d11b3e3de86cea03304740264629807e0e42312c6290cf6189280bc6470b15405600b80b300f9404e28790118f521eec3ca500f8ace161a806c5690b0d402e0ec8138a0130d7c2c587450f5b1edc3d650078c12046c15747578eae1eec3a04129825a04a40e050058c12046c24150038eae1eec36b50018c2a186434b4fff82d2020a7fec1a9034e096434582b09ff718dc259458d89e2141a2c4c58d0a1616222ddcfef038204ac07c45b58b6a19f42dd4ff98ace162a7fbc1250c1e207a7fac51d0b5e171c34b4fef81b2035c0e046f78a5e3fcc2a786719fde1bda201c5ad0805095e19782568cdf19bc33c86709fc7001c0018fe29fb313dc20147538f0a1d4a37fcfd90dfd1d2e3dd87568d7f1afc3a54ff3800a000429781f69fe31d2c7f7c7bb0f3d3fb63dd86fe9fd71d343ac4fe9800a000c2b4821e9fcf19242c5477782220702363c6c70eed3f9600380010f4314b41b346c38d861e823a6c6c30e993f8e2b3839c9fc31d6c3db87749fbf1b2c3824fdd8b163f6e3ab8fd98f761ea27ebc3791d511be63de86f89aa3346411d8d2884a70cbc129475f87060de46a846cb8d961d7a7eac6f90f7a1c027e9c7bb0ded1c0e3db87029fa314bc2a74fcf81ba03fa3dac78d0dc31ed43704fcd822a046400a4fcb822e044c00a4fc9821a042c00a434986520d227e3c63702a212ca7e2c30d03ba0d2219ec3210679252e06d827c912b1a0433e822504ad223644a894b058e0aec446494b912a252c15c88a8912b0b1415b82c3112922fe24b8495091222fa7e1c44d08c23c5a7e0c41506e93efe06d8fbd8b9609f27ddc1a7035e06427dcc1d9021e04f27dbcfb71f723b7c1458f2e9f730a441418efa9f6f3b9c78382871ebd3ed60d481b103213ece340867904520bc23f3c6810cf2053c17747d78fd61f9c12d87d69f63036c00a851b04fd3ebe7d78495091626fa7d7c9d30912270a7d6c44f08c2377a7d5c1d70675) (ReplayFast.packedGroup 6 0x3c07c51178742445a8a3c5e501ea379288bc6790cfa12d43c5c1b11fb11bb6164902d0cf619f488b46e586164142315c6f102e50d2e377872e8283071c0a0899b13b6106c194834b056a1ae428284b909a2275c0a385e501ea415c37684a98e360a720a0c915028221b214dc52306bd0676012852f2071050626581cb095206744cd814122321e2c3c486e52066451c1858e928283102c4dc81410c5618b44eb815b074212dc8ab82c9203a45720a0c4cb0d3a455c15a915b0282051c4eb86430bca03d432887c30e360a6c133915d86160bba8adc4cb03961a742f2905722b31bc4328515786160d0a254c19d0952266a375c4cb0dd512a62548914a03f089412b44a9895221b2374c111202d12a626581cb0d3a13a44bc8323028a18bc375840b137212a44a0809722ae1ba44ae826905c61cbc37790568dd30b2c46680ed02e21ba43648103020e407c4e6515792f218bc0a284cb039613a4816867b22ae1ba482b51578e52455c171826912b9455e19187290d920b8c0818267055d12a60a284030f1a0e5c1d0821b13ae0b9425487330e5d129e0a384a6833b067448a5155836212d20cec19d10d945263618796833b10240e591190f1240cc3c586e50d3a132c375819d133625e48a3c30b06860ad416a82c9119a451c4ae507783f60954129868b20ed451e076810502ee02c4093511783f6096483bc1b70561067648a84090d3a132c375819d228d1e360559076833b06744364709803e0d7c370c07d04931b7c3a4419d8396132c20491190f1240cc34e878d0dc21e1c38486eb033a01e403b91491d2e0f2c1da83c51d3608fc7488e8d0436159c29389790b0e445c3d489410e96025c124839ca2a71d241af5147a28e0d244cd5147a28e266a8a8c00b0e09453e3ad86c4a29b153c8a5c6c30e85452632284f90d76102434e84cb0dd6451e1858978a28b1a24336514386d610128a0c22b05e100c60188014a27f0dac1ff513d86de1002849c1d7212544ee28b85eea26308a4898513983b2064289bc6ef0e7544d634290eea26706a41a4513184e20052897c20904a5444e0a29112a25b052c0a68014a2270c04889512b8cf61a0c33651298b16449e36f87b0a24b180434b43ed8b3a0fb22e7c5cf0d2d09262ce8248a247077483f50d7a1ae0f82890c67d04b1447e32082f0a23b17142f7511b860e1a7c19e511989961a7427e50cd8d5a433288bc2230cf219f417881b121dd4456877868505e1444e31782e4a22312dc80e82ee8eef13d43bb510f8f3a1cda886c0f70029442e20e90f8a1cb1aac20d90e4a2131ae487b510789be077c882c6b90a05437e0a890dea2071b0c3d55101836e04d287fc2270afd43f67e582b087df026c1f750fb8c8612da87cc55f0b7143de0f182d5205943d62cb85b480b301640f080c2a1e7043c15750f18c7a054c13b82f2a1df088c12b50ed8b2e1f1e2af85b48de31bc43e350eb80ba031a874c1a9036e04da873c10f056106760ce8172a1cb077c2708504a1c71374282470783be1c1a870c58107c5437e1d084b4a1bb0e9403a50db83be436626f8502a167056c32184b4a14b0dac200509b81de05c284cc09101911b8e371873aa1271a9419e9029a05213f2373c6e70e7541de2d68256a09706dc09e504386520d2a81ec1e520111c1e26f85048deb1c1c37a4031805e00c40e0503980161bca3ccc1a30f3140961bc8484a03f182480bc36b0909402620d858c9fff03942ea827e9ffb003c07f4251865e09427e0c35921493eae0f6909a8f9f0cb481c47cd869a40223e5c5a121311f2619790768f830d3482147bfa18242ca3dec01d1ffd1eee292901686430c8481247b98c6a407a3dbc32f21251ece190904a8f430d3481e40cd8ad60332254c4eb09511e460d58ffc8f0b0d3c3d0433f86420cfa124c327049108860f68220843f07b410f44fd89d213f21b1c34f06c50da61a7836883f307ac0fc41f583d607d20fbc1eb03ed092e193824a873b0d441ce42a7864a0a9a3c0c3211f550cee190833a86730c8419c473f86ae3f021afc34d06bd0d961a7836486cf0d3c1b3443986a610e21f6c4ef07d91cf639f873c8e631cfc39847278e7e1c9a385c73f0e15068e3c881a28ddf1e4437747658f221d92399c7910f011b8e3c886e28dcf1e4437347158e661c5236fc7330dbd1b5639986d480171e14005476d8f0a1db236ec7850db91c6e3dc871a8f3b1f043df472b8f821caa38cc7c10e311b263e486c88ec71f243b147298f921ca238fc7c90e3d1e0e3d987828efb1ecc3be476b8f6e1daa3adc7b70eb51c463db87108db71edc36d47698f7a1da2387c7bd0e1d1e563dd87948d7b1eec35e47718f761dc233bc7cf0ced1e6e3e586768f331f3433b450f8f32143a3cbc7970a1d1e563ca850e8deb1e7428746f38f36143a0d1c6f503451b2637981a280171b2400546c58d8a002a360c6c100151af635e800a8dd7072c27484fd0f121f04375814502e21efc31786510f0e1f24394828d05c5435e1d883f107c50b8e19182e285cb0c8c17244a789d6129a1f7c4ef07dd0e6e1a8839a873f0d441cf439986a20e627d6c4691f5942ee19590ba9ff713cc7fd508b8652422a1a5c1e706954276278909ca0cb13d4832508d8656423284bc35b212d41762b5905c8897175422550218646408280dc34f2035)) (q (ReplayFast.packedGroup 6 0x4172905c01b0e921d0c36a86c3009a0b0483c520986560cb442382691081481e08e860b111947ee00b91faa40b47245de852d23fe1532901c2091446006c8f38c11046e31642b3920186be1d143d68586a3ff081c8ff8bd70a4e31645cb91f116ee0a0c11d8bb2a3ff147c291852117ba081c5c4823b17420a0c8f751fd804e01328fdc0b1009547e628b85eca38704748e151f78b92423a124c01f06be092457451f5801e03f28f9c6630be147c6195832d065e09ec13c8513001e08128f7c32b065a2f8c5738b66a3db018c03e51eb8d8615328f4d1c9065a0cbc295852d040a00cc50451e786560cbc8f2c57d00e608c28f1d1490a9d47862b48794a3bf15ac1ce51dd816202cc5a151db8926126c42e51d990c2207c248886aa3af148430690868f0b1afc3c251d38d261a0420485b9037a101452e8a6323970f9c42c51c9865a0cbc57cc543007e081257ac12500992bc6296836295db019c2b5839e95bb01940404ad983160f4c0c74ad58b9217aa568c32b065a0a0607285d505012a2e3d6858a8e171c2c33b4a3d8b7227be1e785b291bf1a04196868f0652237c5458a3d002e27bc109821715b2189c567c05f11192a2e46f800306560cb411e823504722bd45678add0ad22be4545916f15aa0a0c1708ad9044208547f68af10f52473a46fc8df1516472c46f91d304720c7451e8ad123922a2c34981bd0d0206ac5768ad9042608544f780c30b6602c48eac0f51055474e46f91c915ea2a2c1958329063e05741198239159e28f42b48ae90dbe1ec45768ad9042a2bc48e7c51f0b0d2bb6195832d050a0a4c57651cb95ba2be6195832d15f14726545832b065a08ec56e8af9852a0a24576caf915aa2b9e2e5827a91bf0cac196916f15aa237c57c91cb11be2be4196832b22de2b5457388df15f21494576832d065645bc56a8329063e19148e48239159e2b4451e856900c6162c3d786dd00fa02c44f78213050e2b62576c8df15f20cb4195916f15aa2bb48e5caf504762b9a576c32d065645bc56a88df23922b3c0ae8af90ad2472c11c8189147a2bb403187bb239b449c04051cb95ce2be28e4caf904662b9e1458adc91bf0cac19788df15ce05748e58acf046a28f4040806100ca47228e5c15d15d2024c51e4ae980c60202573c1b90356040457382db027a0b6c340868f042e189a573c0ff0022040457388df065a0cac8b78ad5065e17cc2f7851704622b3c574805f13dd2ba65748a3d00c601f40588ad095d31a2419586930d0208e40488add0cda2b4417083cd15d216dc05b884695cf08f451e8237159e018c568823b15ba237c340868f010201f40b680b115da27bc3308213042e189c2f948df865a0cac8b78ad5035606cc19486d71fda472c56e88df15ea08dc11e8acf147a0b8482e8ae707822bb40c8816d11c20c142cb8599122d237e8e586df0f621b5c7f68add065a0cac8b78ad511be28f411a8acf05c2417457391cd239e2bb43268588a39f0cb4195916f15aa061c8e78100a39b16043448681078619b246fcadd065a0cac8b78ad511be2bb48e98acf23aa138c196832b22de2b5419785f30be2145c1188011239a03f28eac32b065e03fc00882310b12145c32285f0a3a70b848e8c56920e5473e2f991cd85b60a0c56c48df80ee1604344832b0d0206ac0d9832d097205b432681910cda237c13488eaa3971b7c3d8832b065208ec57a91cb063e19142c451cb863a17cc1198acf04762bd42b486df0f62161c28f856115e14726573857d0461471e2e485eea38b061c07f51c38c160b728e0c52d237f009c1b451bd837206ac8dc51bb8a5a41e28dcc05f027946de06e80fca36b0e1c31351b38c8a057418f51b18b92425a8d7c6810d1e187a8d6c3050f6546ae21f8486a3531abc2ae85b28b9f174c2e742a78bea09a415d82a6a03f0054863901ea34f095c12c822703fe14728d2c67b0909468e0d48fd887db026c1f651a1822204da8cfc67b0d1616ca0edc08f03b606428cec1e30685027e0ad86430965027604e809f0029466e3589194a1c70794371c6ab21c50cfe371833ea333051431782e2a32f0c4c840519583be140a8c9c3170691463e16b918ea323132c0b9518f8d6640b2441c4bd110525ce317862d12e546360e783050d3e0b0c19d518b8656053c0e05189829e0bc28c3c151230b0e9c25a5183811e031a8c0c9db10da102c4dc517f8b5a02ac202517d829a437605290dca2bf04248af517b83023fba8bcc72b0e6d45368a6835ea2ef138c3365175829e42328b9c2b7108545c62e585eea0af051c26190568e4b36540c28d248bef04242fb81a30e4a0aa28b4c02503f145862d6916085970d2c0b8414182820b2c4cd411382260aaa7e2c0930d730c4483f42cb90da19142f982cb1f8a0c341a1814f0126062c09886b89f8b3f1418687e7029e024c0c590d981b603f235cc5e51d3a35340588cd88597436416586b909be427249ac10912690b2e8b482cb056a276c4bc895d0d3a18bc2f284c704d219443e1871b053143668b386b921b145be06d8278a2db02c41098cd8a2d7046c2425169862e0d0a8b3c9db092e233249ac4ed064617dc13482a90e4e19da04cc099012e24d28b2d0c704b1458e1ad8359096145860558258a2bf17dc1544141828224528aec41b027d05060a0886ca2b70ea40ac84b4a2af) (ReplayFast.packedGroup 6 0x270291cc4f50d2219fc45e92378b2e16ca91ac1d70d4a18b425e8305235a48c68878650a45f48c49175233848607da918c44f245a29ca917c469147548b627a84f3242948ae06d80f8a43f172484a521581ba1112906c35b0895481653090c9147d47fe321815b05e1220e0f182d9205921ee43d888310f947c616782b0a3df148c309854ea3b7476c8ec51e9805a07da8f3c72b05c5404e8098586a3a718dc25751c98166020a81bc06500f93fae0a884b69fcb01942b3839c9fc718e43344c638a5e45a2622c52d0a9d30c637c86c0806b0dd401a8394985701942b38fdd0739305e114815705d530160fb826117d71c4437d4a4d8956425a39ac2a114991b263648734971f0a845cc4ad18cc217c2564c061046129be090804c94bb15a42c54a3795a229045888a3714ba2b2422e8c44946f29045378293146e08e41488a9e94df0cac196827904f6145c1978011046229bc2c08b1114821e1434486930d022e3c51b8a99151e08e410a8669153e2a442d986490486250a5c7c47314ae08e414a8ba094df2c445c78a4117d629bc2398ac494df2b4411e845b14dd2fae6028a56971f2a1411e8c62967716f413d4b1186560cb45734a5d84ce47ba520c32b065a45ba511c2430666097212fc24304bd285603284a1073d282604084c51ff1237e02590830a9921662b48567163a479c6084785a42a237c3c28859141229e410480171445282646f82090f0a216458888df2392282400b8a5d0a5a2fa43d187ad239e15a42b38a409413237c3c2885917f6279c8e48a0906ba2c442c092150d2606f434081ab018616cc4f992070f461eb48e78567142921665888785242a237c5f588590036149c51191e9046a27c4507c569171d21665f58b11242a237c8e48859141e0efc1dc838e90b348540de81ab17ae0f240658859169d283e5f58b1111be47240de81ab1856305c5de83c90196283c59d4c2b837a06ac5e183c90196283c59f4c179622159c9114bf787ce3f8c7f58fe497d7082446f4b118f0a237c1048b1117d62fdc5fdcbfb0036005c52b4bfb9406007c4f34bf791be082490a91c90d261a041e383bd206e16e45fb921f13cd2fde90a88df2392005c8e94beb94fe005c5154b118006485446f91c916220f241df83d51862305c62c8bfb07ce3f943a7875b073a15ac11a8b1e9623237c1048b11003608f45154b1191be082490a91c917ba0f3c1c74785a3fe2c443c28beb17ee301611e8bdc97ef237c10492150d2606f434081ab07920f542d88c31019628ac05b91f097d72cd41ea8b528f0b2c448ff921511be47245f58209169e2cec59a89f307920efc013920716862cfc3cf83e70f092fae58891ff11be06f40d58209141e2c5e20f80ca941f1a4c34092150b0216cc46f820910b22c5c8f885690ace48341e483bf180a02dc5074859a42a2f5c42c83bf18212c5e46f82090d261a0490a85810b66472428f91f10b0e1eac36192050792481c5f580b71411216634988df239206f41cb84070d0248542c085b317ae2fdc51183c918560f9c05b8858962347fc90a88df0d2606f434081ab162e082406185b31622288c5a78a79016247c2914c06500fa486636c86cf00952c463498681242a237c2d981bd03560824061820724322c442b485671482285457e91e7167d290652091e714c5285646f820923e202c405a8a03142a0ecc50751f1840e0cb4194884f108247c490482b716b948663498681242a16cc0de81ab0186237c8e48b5317f628ac5cc8a7f0a5a009c058804b0daa1e9c19683290aa2213c15f884096232c448e752078a5a2fa628f854c9623147c46f82070412472419683290f5e1eac36986dd0d8648a490c8b11167627cc596852d23fa481c2a74b118a3e485c46f91c914122c4405891e700fa01945f452298a3e485c52e52198f561b0c3d786dd0f523fb428f88df2392018c10f807d2432147c1038209065a0ca412d80b1129247a44fd82bb0a95489e8938ff8a44b47ac3d552238a3e14b45c7c54d2206161a58bd1ff171e485446f91c90d2606f434081ab041208dc57e80c3161a27c45888a4101620f1c1de8405162e16e48e58b12971f47fc90a88df239208245c78bd717ee288c53c83c7077a47740318c2b182247b41f3856b0dae1d2c1ce4b8fa44a0ef41e388df04122e3c911522591be082490a8a03166a481452b80b10f4a1b748f65223837a06ac061921511be472491189e723a7291453480b723a5488e34992150d0216e446f91c9243e477402586d10db647b25c7c8df041206f40d580c32392488c1de9225078e2e3a912c9e7004e2972911ca03004e2ef25c7c693242a1a0446f85b9040e08248e4832d0652487c01391dd171e213c910c2b71081487e0de8693080a28244f98a15141e02d48e552038b72032405a8858a3ff237c104835d242a237c8ff9203144647a490ec35f23d61d0a90cd2171675480e90188df06ba48548ff87a10e861b0c3a486d52432237c8e4832d065e0ca42a685530a5608141038023171e481c026521b816201f290cd20311be0d7490a91ff0f421d0c36192178a5a1532901c8df06ba48548ff87a10e8a1eb43a486d523922fdc5a79203163a009c02580b1016e29e461583cf201a316290ac20b11bd484e2e49088a423172428e520f80c60194906cb0d23ce2f0a37ac56b0dea))) (q (q (ReplayFast.packedGroup 6 0x7c0a4852306be1d143d683cb201e2b1a219c3c50865160e3d487ab0d7e1b0c1b4848f0a9110ce1a8814918ba1a4433f84f509e613dc55a83e707a22b1c2d8851f0ace3f943fa89ad134a1d643a586cb0d861ea437985490b0616f421985db0c16191484a85eb1bc110de558807b02922ab45798c4d155210dc1e88ac6886f13dc27a90c9151a0dec4f68025002e48e455c81eb00ca0d4462e851f0ace2b0c35e84370f292bce5568af315523136626814898c319942f84c4d803e148c62e921c95e70dec4f680770d2206fc33f81ad09e60f141e88ab5018a16c4059886480f701ec5798c4d1579317627a84f70a5e14b454690c9155931362318acc95e701ec579922d089a118c6244bc189ea13dc297852d15c643245e04c41a1920e4260ac4f509ee2bec8648c0295e701ec62b922d08a230f253ec45b1879282627a84f70a5e14b457790c917e901ee03b8149243e29f403d8a0906a201945798c3d17aa148c00f83e107b631041af87410e9630541cf842f08621e5435e852d189a2fd260ac56b1829313627a84f721922bbc1bf8025144131060f68c15846e2c6a579ca0900ca01dc1f08c41089a487c5e88523003e2bcc60a4c4180ca487c25084c317a2148c617c01f182b02045edc6df22a5282690f8c0b181e11545e3407ba43e052403d83c7070a0ddc5ed921f182a11346218a1d17e2147c00b80270a5a28243a78c2f06d128263ad8a08985f1b443d1804d0926153a504c6db1411305690f8c3d18a228845fa8bf98a3e009c296847706d21afc561c79f0a9901ee90f807709e213d427b83df17b601ec61e8c2915862fe41bd8bf508ee0f9c4d14bf9985201dc0df84f109ea06b427980c5144202cc431842910b92b0e6148077037e06ec27a81ad092e122424a8ac317ea0dec0628a210166205c43082db02792b0e33f84f50d1a13dc1b083e7072622b44d381310c4d01ee90f844d184a13ec612806500ee06fc27a81ad09ee2fe41f38bf121920dec57580c5143a009400b80b300962b0c36884c30db601ea5fcc4f1035a06d427984f71356130c26088fd136e198c0c84ac389e213cc56184c910c52f6e605844d181d2bce27884f3099213342cc89d4958713c40d681b509e6209c4318191098e198c4334a7da43e01dc0d681b5157a2ac40c68ab9094229f4563851f0ace28543a587a90b0d29f653e816d04762a8a53ec4f109e624242638599121928263d68a08944f036c13f4a0980ca159c1cf8065141105260a48c2f18ba2f6c1e2923c8293318490f8c410292113462641498292318462e8bdb243e310408e84f509ee0f4c53e83bb182a2b0c080815d24a22fe4864837b15e6289c0128017016648648e4525188ee0f9c9284ac398c2487c62084531585494627884f509ee125c4d1523d989a318490f923ca49f00b42988366a47313d42798445212a003c289850698c3318491c846b158549363ad8fe4a4733184916845118811f2e0c4810085cb05740804149a4720b94620814908a23182225c56709420e62172c4f309ea0524630922d15860d54225414985ca1f2c0a481bb09ea06b427b847717f24324579837b144e04dc09e802506ee30bc9268507001e03fc9278017012629f2927c04d0da21b6c0ae8093239229f2926c7cb2497144c16d85ee96f30f2c1ca444b88962de23e6c5270f99492633f868d09e613dc07f80110762145c2f782db0c4d491e27984f7248b01cc2be83b0a487036c920c5cb04fd11ee33284e487d7191427243e988f611e41f583e90f312de61468b788f971f2c1728149085213c4279848911811f2e33f868d2482187c56187cb245a31023e5c4f109ea13cc3e5524188d63182327d10f0c9d48ee27a84f324192d4615982dc918b1664336487b90f62d4446084cb11892d4625f84c5119524162e585f090b740b444647c1835a06d4318c18d0472063a0a4c1490d2219fc27884f509e62414626923b0c6226fc42d922d1882128422a8c1517b60ecc1de85b10f81216e0dd81ad027118c662686870cfe13d427984f7098e12ec2648b5113422404920808f10b6102c61783c9079e2f6c3368631030a2b0a920c4f5189a12ec27984c9120206b40da818d245a48f62268c40a47713c427a84f3117212ec45d4905920a48e65ed8c5d8c622b0c916844f18811f0661784f109ea27bc3e089c693df13d427b89ee920b1a4433f84f509ee0f141e983d1185e16c448289efa476269462e840b10bd241627a88bc82931a4433f8149120a27bc877c3cb0b6527be348867f13de313427884f5035a06d427990ef137e130c260890313960c740c850ef989a1a4433f84c716a2164c2d94b5189ea13cc25d89c4920b0524348867f0b7118c6239845d18c20b9690f8c40854f1b6c3684149a47213c427a89c716a248f46178905131a052420f885e829313d427989c10d2206fc12d893704ae096487781fb05b6086c0f8896f12a2273415381490c620bdc390872b05c9241627884f5138e19fc0d682d906920c2c8c989cd05ea0c644b789050d421bac4e74c5d837e06b42048c5ca47f0c74336523d89ee13d44d281bf035a102420587c10192217a91dc4f109ea271a62ec05b01891f06617923b189a0f5c1e983c318ba2f6c60a852709ea13dc4d2840b07ce217c5fc805b2192289c57980250f8148ee25d84f509e6) (ReplayFast.packedGroup 6 0x6b40da84f3003e2f545e58b39019216e411d80b510ca21a40c884bf105510be27984f70ae20ec403083bd076e0f040a4842f18522f2c11d829b17560fae3a486df07d510be27984f70ae20ec403083bd076e0f040a4842f05361d2436f91ed016a08ec0408b3302da2d32217c077035a06d45ea823b174606440b6842f016a2ce2217c077037e06b42cb80c910550fae0b6808080f701ec00283eb159a10bc2318abc885f2b341dd846715510fae002807b07d6487c55c83bb089e2aa21f5c07b07d6487c55c43eb80f6113455e407b829210cc0028a1900f648b4923842f0b06143c1f58b188a1f491c2df850f07d62c9a2c1d22d0d0e06d45e885bf0b862f9c5b5847b05e2490a217d22d0a3e491c2178b0f17822f440f6856906a6404a217d24707d610ba287c0770b050fae00f851f06be15a4031801f07d510be03b842f0b062c9a283d14b20f110be916845b163101ee50c924700f62c6c587922d08aa2c6203dc1ed1432052428f9247245a29f4283850f17a20d4c21787a900f5143e0a48a19245a29f428385690a3e0d3400f89ef0a1e16f434a845518911a564f685f08a0f491c0a486950d2206fc0dd868d09e613dc295852f0a5a30544f685f10a2e172c1d8800d0a0e2b9412b906e8a1f007c1a6856903da143c80886db099a2ba24f7c1ed029213cc27b8a0918ae27b42f885bd0a2e143c1d886db13dd29f6561846d14f92b0e2b481ed0a3e2f445e08bd506a6191c2df9010945f14bc2a64a1994320eec91681490a3e491c5618b27145e15a42c3852f24492b0e56185690a3e161c3d586c30bc6154a561cb1908ae2c6a517cb27182a15a49114a19837606b427984f7143110ce0028149037606b427984f7158e10cc291852117c2319c50cc3bb13da17c42f985170762004407e82db237127b6343867f0cda0c7492481008b0711ec11f44338292160c0029247164210cc000801f002e2f8451783b3186a08245aa8af7016a1fd61218c04886705240028ac7245a310c9238b2103da160c27984f713da1e7c3d286dd0866158c3fa49ef80222ba40ae80fe93db160c2a647f595d20ec40ae85db802203fa2c1c4f509ee14bc29687f4886f04c407e443386a63fb43ca90730b8616fc16f8b7d2486319a218c7490dbe47b2217c5691fda1e548e885c30b7e0b7c5b5924317cd01ee5f0900d161d001e0988100800b01ec2198431003e00142ed922d07a22f441e58b3900ee06fc0d68bcb019202d437a400582921a4433f85b3002e007c9168077086e00146058bd1143a0dec1e28bf117ee3092002c5830a3e007c0038003000a2f1c5e085670b0e1ea43a58795085e0e7a2c1c3c5158606b40df80770192147c00b800109e213d42b389ed14320dec2c38bef0a5a11dc2c189c693db005c5fb86f5016a27d41bd8b3c8deb13d42798ad0886f48b460d8c4317c228bc1e2837b186a2ffc4f6847713dd10c6219922d086210dc37a845118852ad636886db00f91bd603d843307a2052421b8521245a01dc34381bf036a119c5e38bd116722f041a885bf04762e8c11b807505e22c3c0f6856b0dea143c170870316d6033406d8fb104f2090c1008ae28ff70f9c92745db8cfe1a441e585b8886f01ec348867f086e43bc2dc4437886210cc03d81490ff60f4421b8b5b156a2ce221bc07b086610c43fd83d100ee05240df81ad086e030c5c685db18422d145f345db81620f4427a85db07961b6455a8bcb0d9e1da402884130922217a5c6c3d1146a2ad45034437829210dc5c68ab518412e365a2843787a22f9c11d84371746084c5b5828317192d1603281490a462ad41e58c3906be02d43704ab58a462f6c2ed47fba45a19fc0d68c4318ce11ec5db834916aa01dc0df84f5035a13cc4c983331736084c51780c3168910c6219807b02921a4433f85810b662ad49168c090862159c032851f1692161c3d786dd206e0204058815d143a017c08044318ace019428f867f09ea06b4279843116b611ec1a48b331326161c3d786dd06060202218c56700ca0d4428f84f109e6161c3d487af0f5a1d2c36e839f206e0204058815d09ca191428f84f5085210c421787fb0d8a4044011852b0a5e14b42838a0d04122b92604d22d00ee06fc33f84f5035a13cc6058b41184211ec1a48ba513260ccc5c882130186284c5a2c0b115a12ad6348867f0b0216cc03d8433245a2ad46058ac3078a116c5e34ac3968201dc0df84f5035a13cc60480c9016a2b4255ac1490a3e48b42b3909522a62ad436f87b10b0d2ad603286910cfe16042d9922d029240dc040815d078a040402f8ab501622b0c5a251538ace01941a886910cfe16042d981490a3e13d41af8bd1178216fc2c387a90e961e541cf84290ff542562b3806507d713c427987490e8a1b7c1f54c4d8a3e30e460a900f162b0f9c3d4874b1fc90fae3d680810b1605741f54af38a5e00940fb4ad190ca10a442f4ac380ca147c807912720292ad628f84f109ea284c50e8a1900ca159c80787a90f5e1d2c36e8fe5073e40dc2058429138d2ab6309918093db48b462184f509ee0dec5ff925107ce11dc45647f597fe432457b447b831213c4279847a8bb713c4279866109ca05740408ae900ca08dc58a44378b962b42219c07b156210dc2198ab507ce2ad403b8691037e19fc0d684f724062a4a219c4331552)) (q (ReplayFast.packedGroup 6 0x224a8a5c95d057223328a3c8a7058e266a5f5ca6104c72fac131511b9152125c4cb511982b60bca820d04100a144160128c428e331c64390406b814601aa338c52f15e619c42a650ef930a102c4ca50dfa2ce425624c8495118d05060a089e0a0f31b3402544a989521ce2065c3c9019541be3698704a0273f540fb47538dfa1d4c80d4ff388321632035c06b04a53f1e841804a99e3007c62ec52f179531360fd8baa81070b5c2f9407f8106000c03f4c438036012c61ad0410f41306e00d802515e612940254c098a1a473a5ffc52f0a9a1e7c3d28fd30e8e3fcc1af4bf7803e48725f7c60b0be52f86678829519012f6e66c8cc908e631f25e5c52322992f1e83a91a68bef13b42fb47cf8a361f3a57bc60115ed2f0600f835e94db005c8e448bf83964642375c4cd228d168617f86ea8a6714cc53644bf8b4222fa0b9c4bf02e52ede29791ee94cf147c8074117822e299a5d5c10f23e12e8e30091aa971b0c048cc4b7589b2461a5a2c1c922352cf60e591189673136486f40cd83da03323c0c6a50f01282620b8a08964313cc7e34b198a461e82587c0630ad2087a585c18901fd2bde28d8fcd002a0dcc2424aef9fde03fa575c3a5014a1002572c60922d52b8e29985350d2d2b460ee9192855317d41544ac7844647fa561c15109652ac60ef8500950718ec5414aa9835e069c0c64a8382a210ec26c84b294fb15d41d84a6d8ada147201cc0390381299e10082b094c314bc0fb4a438b9e09fa3edc7db0a39272627484ed139128fe0788880919303d40788876917f22fc46488bf091a272251dc5a50a39282626883a1222e14140d281a9096a1a147ec43218d4a0c824f7c1e7220927b6353861e91071acc44149e988a611ac23489e917cd05ce0a381cb02e527a690f8bd093c7172c2f649b9830e04022d8c54700f6031606285b108d211ac5f345b188a6031490f846917a1031634880c5070a19fc2a389e307a216c41dd80e90b0606ec27884f5035a1a3427b89e9243e114c5758c25040e04e431385a118160f9c4dc49e9818a0e144f183d107760f4c2358c211512313463349e393c6487c232846b18ad03162c183610a8e031490f8393078a278e2328453187903162c1846508d603124c9c3c50725031634881bf0cfe06b427b8547146a315c1e983bb07a20f1454480c5184216c461c80b32395160e2a3858300f5249e22f807a8d2b1a541c8492581b603fa2c1c46b08a6160a37ac0e900f5160e60a921f0b051a561e483928a1f14b42978695182a487c2878583089e2f0234ac54708d601ea287c52d0a5e151c90f858308a611340028a0907a6143a2c1c4f509ee2bac8648bf08a1f13d427b9204894b3f4c366442b83da090c06643358daa1d5203dc14900f60cd42158c5d07a62aa429183d7158e0f0c55884a3a44a403a215c07b066a10ac1e683d3030e040427a84f700be0e3c8648218885f08e43344035806a0e2a215c07b066a061c08083d3079a0fae098839487d3170c19bc52d20210cd603d80051476143c2158a6107d610bc9168a7313c61a440df867f09ea06b427384f309ee11ec103821314aa0d2452385b304b2030c11f89930dea491c19a833704b6299c49989371276129425183e888570fac217922d14e61a440df867f09ea06b427984f7219210ac544847b04260d2452385b304b2030c4c986f504b624dc214893a87d706ec3468a4f07d60ac4287847b1f7e29541418a4a8a1f2a24215d22d08a229ca1f5c4f709ea43245308a4f085e2a0c0a486910cfe06b481685b30412291c296851f245a29cc1a984f509e627a4013854d0f3e1afc1b4842b07d6290c4c9833304662952215d22d085629ca217d22f07a2296a1f5c1ed0a3e478203dc00502921a1c33f84f5036a13dc03d83eb085e1914333866d046608e48cb8a431506291c92185690a3e292c2c287a90f563f4c361850f149e160c51f90c9242e29822c1c52f04860a840fa450f8a3e08e41038a2f147d10be1f5807b000a1a4434381bf0cfe13c40da84f3085e160c4f78239046a16cc12b82f10a1e1a54921820713da314457b8b55176e2c845be824305c2249425e892693db06d434382f1037e1a4412b89ed169a2dd45d88b1b15de28661708243125127b60df869104ae13c4279864d16662b7c4f68b0a93df1a440df867f09e213cc53b8a830c9a2954119820704ae290c2d98a47147e27b6121893b097a24f24ecc09302011a566338c570c9a2eea2c1c5830be619fc34686268b07143c5448c6718ae193411c8bba8a1f143c323864b150608e45db450f94ee31443248239176110be03d80050d221a1c33f81ad036a16cc287842f14ee08e411a834917620bc44ce82f712f5143e27989d8885f13c425d89dc87d72af403d8ac7000a28ec3488687037e19fc0d68239046a0244551866d1526095c2d983490c9a0a6e4ce894304b621ba03dc00500f608f49178a5b078e29b203dc00500f608f451d407b846e08ec20486910d0e06fc33f84f5035a06d427982f100f60a6c91683eb047a290c52a8a73148e095c06485b9069210bc9218a4b0dea264c170843384b624a2217c45715110fae1ea8a76853708f452d407b847a48ba002c14909e613dc002924700f60f042b883b7077a0ec40308433085e2c6c587823b05360fac585443380ee1a440df867f09e2) (q (ReplayFast.packedGroup 6 0x426a0a0d2b70b36164c17a87d906160c640e281410932224c19285f5057621fc44e88cf04d218bc34d872a83cf479c3904141919a25740e68331122a05044bc89e101da079c134872da57e0b2a0e2c1c510391cae5c6872d0e561c8c3cd81a10551071624c88cd108620b44248871038a03b413492608fb34adc9694593a56e164c82892c5256e41449684593a12a164a39ed0ad0a39164e04c92b70cfa1a2c4cd8349034e1cf411f85770b251e4e24c881c8f130dac243478789364b1239ec56d0d16164e97284bf215a16ba05cc0b910810d0617e82ff11ed026696e873d0b26476c04c8341118d1d8e33e868521c613742cc84170cce49ac2f7473da56e19f487b8099207a2652367d05110d11b0620d84fe86834adc04c8499068116564ce825b1285164e95b80990682126496244fd9e56183479743419336276c821834120a110be49882ff12450fb60a7831105dd09ce342867d047a10ba04cc495013105ce18c92e681e70bfc4b240b9a596252204cc093256e19f40b990f713364b542c992b725aa05cc33e90f713360fb42d180770d0a03cc15a827303aa026496f88d9128a40d434e84cb01d2168405c8043213e08e411a82f112ce096c4954273856a1a2c428882d10e220fc35290f325be168442482730b3d03ce95b92d502e619f487b899b0b46047403b859b09fa075404c92df11b2251481a8b3d0d3a0c2426580eb01e61e1c3c4879301721d8c819873d117e46b40a187ed125e1fbc4c383ef004e1b0436791fc89fb13e442888712576075c35291ad0e761e3c96f84fc87db1fa43ec4173a5aa01dc95b86852492207c466888b1152168c96f88b502e6165446841738cfa2b4444086850d3a0c242d08b3d113e1e1c3c4830b0ec640cc1a2834907da05cc16481a5072e44444615249812649222cac595063216d41e69052a4934b7492452df881243d2924d2df00ee0cc495b868b249219f418c8349034e13e434584bf215a405c2d7926b0ada17bc96452e78b32414a924c1d109f2278448a8309249205048c081a725cb405c25f52e3a206161246cc8f504b62362970d2b710d94b7e96a92b725ae266a96ed2d525ad02e605c84fca5af107487a4945928a096c4cf46f190fe22744678145099618bc37888bea5ab085496a867d04720d128ecd00523b14b562af92b71336085433e92d500be125496b8994a5b7082c5d552d9858a213a96bd0cb213a04ec08591c4a5ab4adc2af92d3a58a4b4624c899aa59f03942245173a2e621441638814a2e70b0c162881e907f45cc41f8850a2e70b148b95193a3261632966c31920a51fc61828303105d1fa63f8825b0fd10d0619882f506320d040a046a38d46213a965c25b123d4b26342867d204d476e4f783cd027d47668ed91d9118e123c40b498d931a217a4cac99510d1263649b825b131922a6454825b111526564ca825b1279266e436899b04b62502963c84f24da20aa962c8a7103a096c44451db823a476a961c36f00814b060d382b0a57f276c4f084cb12294af60b6882ea57721ac43884cb10594ae67978db3052a3c1a95bc05d255148fe17e8966980b00b460244e18d0a19f4270923ea56b08a403a52b38d0a19f42f78668a563084c10482b0a55f01c494e433b8d460cea956c8f112c60c044cc5153a2a64ab4463848f1179454e4ed915311994ab624d8493138d4aae29d8374a553107c94952a781421002944d28912ca0bf44794a3f81ea28fa94cc5272209451e94c9146a54b48ac1888a26a5330b1494c52a383ae072c0e88876a5430c244cf529f861223ca94ec57704614a6e2618990a5330b0c466529785123b8a76ecf0f1b560a3476e47cf822e1f3a92cc79124b123ae17b8303060a23aa94ac8a5038a23c2949c091018d4a4611f82ef04614a3e2938c42a26f0724181926d226e05ba946c303060a2462945c30305ee23a2944c30305ee239a943c303060a245a93fc6930d0a1a4433e927ea50b0bcc18f528387220f1c1c95281888212ca93fc53d040940d60e590348b2710742c9527d81ea21f293dc0dd01f149e600880faa4ef418c2f652758bc6372a83ec62d098a051c83e52738e2e0a62938c30320ad49be06d91c4a4db0724181833a8843157c210526b8a26145c2d7526989a212ca83ec1710de31bc483e5267834e120a932c1a50691493e266924e8b27164c2da5263840a0862930c4cd05972e341808145059528ee2d48a3aa4bf07f4020525d85b649723c8c35b06ae11fa376c2c90dda07ec3c8525d8cfa1a2c92dc5610c4d49667e68484a4af099c2eb46e388361b8a92ac0db1615494e0e58824a4071214901847ea4a318b40a3924f8ca21bc40b8524981da40d2210c4210b69046e08d82b2a06b0c2481a523d8cfa1a2c30f522f859a1882912c7532331486626884fea40b06942595203822a11228f8c4b5095e055484450298d4a40a43c051e99f8e485a8f0c36b0b5d3cde32686491e6d472e0ad815308913e960698fa4a3931b4c02551ab80c6143410f51a7848638a23dac11b056102e63da80b8a33314c48f45193834e12120cbc1c9060e1eca0bbccd702423722093c0ed024d05d60ba819702ed40d62658b3d206a05da8c8c69d0b41461e864903b04a545ae000835ea2cf12dc27251538922273241fc2bb107d45364cd82bb1291452e8a582c70576) (ReplayFast.packedGroup 6 0x4a8e1c38c5ea52b01941cd4c47916a2f946238c1f252a1d9c94fc4ef09d2103294ac4ef09d61d2c1cc839b0ace019463283d5150d311e45a8be50776311a902c0dd0029311e62a88b517ca0d5427784ed09d24a541d483a7074248144d18fcd089a311c21d873d86aa1cf2902c40909fe477c55885010cf249ec902529598aa102494a91df156249ec2268c46a52b315427784eb09da13a44df89ab074a113462380dd15ee425a943c02706c92c962e18438916b4a1c54384ef09d208d411e8b2518ca15a42938587116a1032943cb59016a007c27784e9081e1dbc3b486df0e864124632823723da2c92930c6130aa530162718c04a4bf1ab41a2524985c2090c10e439f8ace0e7a918c0170095482e29780250e82482c7e99168a3d3085409d489f86f2227a84ec6b1213940a60eb9028a3cf17a451d51e1865a17fc34b51df83ca14028edc605090947662e7827aa3a317942f1880ca35b17442e68696a32b18742f742a984d20aa28bac76b0e8945b62e385c50d2d44a62fd85f90a39446e11b9076a2230b4c87350e386d6405c84dc1b70809400e81b90031fc942562ab8632a0fb1624893807e93db17a44f650718bfa1212028c441096d013e0288001009d415e242925901123eea753ced508c23a9a2b8c5710761410629f8696a06b02cc6955021857602e27f9d06103193ec635885028e17014c92f459d859e3ee219fc5e509823daa193c4c108523e8a125c4ef064e1674385824a81770cfc05d4f3b8b92110a795c4df03be388e20d85009bbf11bc7504d4d9d463b2422e8d94980b0c745d5c5990cdd2e8e182869f246246325c6c6850cf216ca5bac093032515562aa86328b6316c40a449d183ca261e358858c928b1abc2dc42d985b217ba49ac0270a3e47a2498c16902da362245fc357117d0be617c92ac925f1a744ce48ef899212ec477490b899212ec485492b8a462f02491c52717810fbe2ce83ee8f6b18243da48f7822a2e8a46cc63f16e9231618a9174918717d483848bf8a76147245ac7690f5510c6218835e9153183c3098ed8913f0eec95347ed8fda119c2348d9a90e30dac57247bf8f7e4304234844f1bc11b9e373833890a7122445e43f38a760fcc2d7485180ce477a424c45308ca3e8a421c46b08c611446ef482d8486306a3f7c3d30ccd11f623e84b68fdb3a9c2358d8a8fd3159c71c47d787f240ba3cdcfc902791d8e3d0801b20811cc601380251c451cae01380251bed17562ea92ce8e4f15a4031912900f9166e2cd87268d47446c24c86a28e4f4a8c94a47199bbe116c6e846a3892a22922fac35706aa0e422cdd2a3039e072443e42f985f20bec18388e485f325dc17c89128b2b03742eb44338a6230120a0c14105f60c1c474414192320be44be40998cfa050481e809887ef07947f940998132165c3f4434b8a764782154c2fd20420d2c82b41a18abe0862081c05f0431026635081410fd21d8c33e814121ee06843f481e5256e1f5c04c859502061e6c1548677047e07948ca83f70312084c09c43f783ca46540c4813685534adc33e814121ee266c342859b0222043c351898d01720aa426a915a855313b434d80f312e617d4219896482074adc33e814121ee266c0d085950bc21fa40f2809903ce040c18f823f0cee043c05c82bb0be61c9a081c67d028243dc0d081e7256e266c2ca85e10fd2026434282df0e5602e415d85f30e6208fc08182a91a863cf472580b10ad247446638fed042e1ea48e78f3a8553084c0f286930d2219f42c68503026e2c2c5778011001e0fdc05641038576040c0d782f304ce0aa438c82988e6319f40a090f703424adc4cd80b90576026411987279a9a45b478746a382824adc33e90f70fae3f22270c1af036e01d47e441e78b2a4a1c94f41a182821fa40f2867d21ee026495b86930d22166c3458727108e1cc4270886f05fe18bc0d082cf021e43cc08b8677047e4ac4848817b144e3ec40e080a524d506864cd86a3107e02e413485f50342067c0f382a88e634adc33e814121ee1c9c3f481e501321d8c423899b0d46166c437831f0c5e08fc33b8111021e263441f893501711c9e95b867d028243dc3f481e50fae026434986850d221e6c3958727062619a411f822925663f242e587ed05de084c0d88aef026d1cae0f2868b059e043c8798271256203fc09a4727a56e19f40a090f7133602643eb879b0d461fa441f92c7133621bc2f0882b0e561a8c0f2867d0e6e1e7428184b90ca218b426888648cef1a4c348857704624abc03681c08beb0c8c2fa82bb04d219dc393873103370aa40cd82e28fdb1a1433e86690d261a442e582ef034a06c40a98aef002a014c84f479b8d0a1a4434581d9029e0c448c4818b05de08a407b910d1f921e6c8c547e9a56e19f40a090f70b411e6e01b80a9175649ac13e41418d420502396cd3b016232f2395c7f10e430c2442946f1805a07e2350c55f25ad16864cd8495132903ce18280f28b270c74342867d09c623120a0c141256e19f4568899b0b26436c4ca45938cfa2b443c34141a56e1a1433e868b02821f641648345205a410c17a830b0632070c0d281a7055e099c7ff91d90b26233446386a10de202d443f889d0b42233a2c9c593122a126c48745938b2603b424d897513ba0b2c83e84b9096627422c9c0ed12f21cb44f041c5899a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c80b40a18812103c05092190596028420784090cf619e43c885570a0206940d384b5096642b421d91da8aaf103c26880a087b7069c28043af8cfa19ec87142cb8142103c27784ed05960ebc3588a09134d0ebe20480a12432103a165c0a1081e1d9c27784ed08120b2c2ef83af09fe163426981a90f8a26a21d7c7670bbe028420784ef09da1aac95942cb8142103c204867d24310286207876708120ebc2ab909b113e02847ec836b09da13a42d189c6814313b427483af113e0dac1b682cb06b61d9c27381bd07fa028484785cd0bc617944e4904513950286204840f075e0b2c1ad80a11312227c3b383db0aae4b941c0929f016e1fb244fc409075e1d9c2078557213613b427483ff08021a2c0db9017258e4b2a165c767081e155c84d83af08124b3c2048767081e155c84d83af0f1612e495f80e909da13a41ab836b06da4abc3298feb12064aec27684e9033243ec7ec896d0d1628ec92b82ca8aaf0f6c3b38557113e0e1c93345578ece103c1d783a10aae0f6c20489c317e60de41ff8401014a02a41d78355081e28ec220801497e711ac56049c387420d5406e89c322aa0dbc00a92af22b5270e06e84d901fd1ba61b586e90d160ffa4c4c4ed09d221741b5843b1311227e3b3840f075e0e841ed84ed09d210243c583d31386114461f8a1b06f2227c059842110b9270e2288a708aaf0ebc207840906da16a41d083fe875f304c2ad840f0ece155c23183af1832287a1d7c4ef09d20f6c20784ed13461fcc4e183af0ece118c95792e9087614742b18c1306f213ac6258c0d17e6009c1b2874f0eb60e62625c40f0ece306627484ef09ae3062609c4ef07b6155c4e183af0ece2894609846318960f4c1e88a7b18b602cc00b9002a5d312dc0d7848106f2499e2288c3e8a6b055400a43af8aae13bc27487f309da268c20783db0ece102429a839308a20dcc1b883af187d14d627784e90fe613b44d1840f0a6a10ec2ad91db874e147229ac40f13860de427784e90fe613b44d1847f074e14d21d7c43d087614741d780149387103c3b389c32137119c231845117a612ac5e749c389de13a43b38c1909da13a427789a3081e270c3f9855708120e341ca85370876163c28e49c389de13a43b3840f0aae10241ca838d0a6e13b44d187f3255e12bc25b81af090617f44da85df24ce26da2abc76707b6103c84d84ef09d21fcc27689a309ce4b941c089c30aae120423f81af034e06e408a8535096e0ebc01845578ece103c27784e907b6426c204838b138613b44d1843b0fe6476c0d781111f9a22c497484b5075e14742ab92eb893226d24e1c4ef09d21fcc31b92af136e155c4e152e989d213bc3b383db081e426c204838b24ce26dc2ef92df8ac226d2933c4d7081d476e3b383db081e426c204838b09da13a427789a30fe612148388535136a177c4db858f874e135c2c783d8a13713bc27484ed13460dec1c3846308d611446258ac1187e135c26c927b136e044483889c38bbe26d24c4ca3b07fe10141d681b723b614723e2c3a11fb1194e0d883fb096d103e27784eb09da13a42048653081e26fc4d58fdd0843120423f81b70d161012207c4eb09da10243e2840f08422712207c7c50ca61d9c204909b12020dac2074901930e17f493347c588124b9a329c4eb09da102496f92e90ca64b9c4e2465388124b7c27684eb25d210863b383f70d62177c4e143f7827e13b427589890cea19cc27f87070972240418383f70dde1f143298581084227021fbc4eb09da13bc4d083f71172067c0cc81c4a5d3102496f876709de13ac84d836b25d217944d852e988124b7c973c6ab09ba13fa84dc4ef09d6426c0d381a903ca1214838868b080a26bc24c88aea137261c2c6867b0cfa1aac242909b081d4b962338bd8a5bf102427484eb09de26ac7ee84ed137e0d6c5758fcd25bb476c80b868b0c020ffc96bc3a30a394afe95f8bcf08e62ada95fc45b257d4b561ff84010d16121e0db8486a59f0ffc2008685036212da963c409258d4b2e2f289caa58f135c8aa52bf88be2a9a95dc4d7139545561ff84010d0a45523c5c4af09621a143c550fb82b643ea959ca091351103e27784eb081d4abe31d863f0a39313e2388bd2983317944db45358a6a180428e440f935e177c4d843db8ece0f6c29084ef09d2183420687690eda1eac3d285490a1a161a1edc767081e0f6c2338bde8f7b13bc27587bc87b7103c3b38c1907b60f0445a43db89da13a420483db0c1a119c52c8bc50ede1d743ac877d0e9a1274578846b08a204745df8aa7179e49ec26c84df1fb930661eb88b588ce22d2207c76709de13a49578463189e0f4c1dd8a8118321dbc3ac874d0ed22bc42078bfd01660dec51652af87aa0f441de876709de13a42318a75181a1dbc3ac874d0ed22bc42078bf301660dec50f52a78d6213fa94fc46b13d54a563a68af08eaf007c3b7875706bd3f7627784eb09da13a44df836b1355315635584fe988f159c7ee92ac95971da43ac48b588c62f4a3dec74f0d7e1d6c3a0839b00060d7a3b7c4ef09d64a523b3c8b517ca311c56584ef09d64a9c519929f0ece1dbc3a586df255e2a1c05987bd252a307a3dec3bb0f7a3152957c3d518ca4ab41df8c1ea55b13bc275856707314a9e45a8be525464a7c3b386bf116a2f94578837b18012bc627784ed15e1) (ReplayFast.packedGroup 6 0x159c3c5c7a10e8a1eb429385868ecf0ae405c47298d6a2f5410b8a210036491c1dc83b7163629dc62880630a4e134e26984e68dc3487c61e46b58d6a0e0c0a446b58d6a0e1451046b58d6a0ddc5fa46b5879229dc2a3807b003a0f1c6288b4d0b4702c449a458f891226ca2abc47308b62af49168c3c89cf1b843d044d590ae122442a44d381622d32253c4772381121e2438da908b63692243c47308ba3bf223ed013043d066e15d82690c5e1784939871f0e52066a165c4c3094d0b060d3902c83c317f423f41c5865e16ac34b40a18812071409f82cb0142176433a84ef09d6067c0cc867309da07844d08981058212e426989b1090e261c4d784df11f60c1c23e924f0f1622bc07482b50222429a269c4dd0389121e0f288af03be11f447d42c189de0b2c2758409038a13fc35a89ac83c310240e284d5058204fc16580a10cea13bc0cf81990ce613b40f0848712fe134c47c44d589aa2ac2269c9a90bb211f445689d10be5121e05085c50b92171c0e28483035e49a20f0c409038a0784160c6ab09a613fa0f0c409014207142f586b12431071616580a109de13b427489a3038a078445881110582120c2e285fd0bdd0b0627684e909de0b2c4d180a105820dc40e283790fe613ac4d584090b921474243858f0bd5121e2b081c483c315844e041c589da13a427782cb13461d9c2fe848711fa02842ec8675033e066433981c50b9227b483289b70aae22c20e2c4ef09d20b2c27689a30ece17f41608371090e23f43f984eb135602842ec867509ce067c0cc86730a3a078445880ef020227940e289b70f7226ca0e2c1c505ea0c044b5822b23fd078627784e9059613b44d187670bfa13ac4d5848720ca10f407f82c103c20dec27484ef059613b44d182c106e21fcc28e84eb13560284204858f0be1078627684e909de0b2c4d18111090e23f409b813b03c6078407a89830b46215a3b3c4ed09d213bc16589a301421d9c0d789890bdd270627784e925d526262e4894f8b8a120a3b3c4ef09d20b2c27589ab0fe613b44d182c106e24abc0508767096622e626b85f28ecf13bc27482cb09d626ac3f984ed13460b041b892af0142172428e9185014217242f584e909de0b2c27584d7135514d626b915a82b3056429a42c189d20b2c27784ed1346028416085c90b8a11fa160c4e9059613bc24384ed13460284160811120e217ba160c4ef09d222c497584e909de13b44d18ae5129a22c416088fd09d626ac2fe9071022a03bc07c8aab153618745608af124b21d3c03083a90eb60e6c55742c1856a0b0415e8767136a260c44fc5fd0d66189a3b3c2c125bd121e16584ef09d613a44d584d9090d194e088862b83b204da243c0a1059613bc27584e9135613b44d1862b08121fcc32983f711b21474302837124b2415c1d4848707bd194e46c83f701123f3439e462b8126028416584ef09d613a44d5840907c60fdc2e6c5990be1121e1fb91f2875b18ac32842cb88120b2c1d786530b9a0eb4165867d0cf202842ec8675033e066433984ed09d2102488b83a11672196c7ec8487120617ac4e581a9036e47dc359861b0272262c23e88ba8ca728242e6c2cb09d613b427484090b9a0ebc4df45cd89da0b2c35a84eb13820b2c20483ae875b0b2c32986b50b9a0eb43b3478b8ca2443c19d476789da13ac4e043ad859602842e4867d0cf610241d646538b9a02842e482cb0cfa19ec27584ed09d210244df83ad86d60eb22e6c0a10b920b2c33e867908120e84243433da21e0cf2243c3ff0ca63f621d6c48708090b661d0836b22a90b2e20482cb05b20eb42e684eb09da12642c684ff03ca134c45c45cd81422fbc16c43f78b8e172456143ad85b2182c05085f309d613a427682cb137e028420484d709d613a427689bf0c6e0e848f885c90f150b6616580a10bb219d427584e7033e066433984ed09d20fdc4df87f91392173448180f505b20bd492789cb0c6e479c2f48665113e47c48fb83ad13ca1d9a44fc63723ce17a43328ffb23e206cc1d68767832a1a5a2d1c19f0ce60ad40999137016627aa16cc3f709da0b2c27485cd120603d42d188bb1392028416c8aa10ece2494862476789d613a427689bf129e3efc5b1826912da18c60ad864305dd0b6618483031396262c2f482d903c60d1a2e6c2cb07ee13a427685a31176028427589bf03b217342f885c709d213b41fb82cb09d62ce44df45cd82a22c8426d91f70c61168e16583f7139213ac27484ed137e02842d1890301e21d9c4e58b2123ee27942e647678c8a13b41fb84e9059602844e485a3120613ac4df85f10b8e2ce22d1c4ed09d2168c4c5832901de057408e85d90cea067c0cc8673020217342ab89ca8b9b13b427487f909d626fc273863723ce478434b894f0c2e0ae454d45a381de057408e84ed09d21fe427589bf0cea139c0cf81990ce6168c4e5863723ce040416189e51536185c34b43f7859613ac276840909fe28241fb84dd1389168e2ec85578612071223ec307038910862fe90168597108416581b709d613a4204847d10020dac96e447d859606a4204858c8843108420483a1227d108616581b70d160ff424241c5899a45640e242cb81421024165847d0aae17241b584208aaf1a2c1b5920288fb10248a1440f86b24b5a165c4090f8a1a1420482cb035e0e8423e84008597)) (q (ReplayFast.packedGroup 6 0x1f7e4058805258e4a7c8bc87df0ff945e628d85190a2a0d5c1ad849924ce1f6a405c80b0ff21f768a19137100e12643ee480ba566122c40392b506aa0d6c8bc87bf0ac2202a959c48b100e4ad400984e3222703fc804c2db10a9202e1aa835722260e42402d2c709164a7c95947dfa26e450c80487df259e202c24d8804a59f0d5c1aa841d0abe0e2a3efc35506ae4b3c1c5855f0fbd4b3e20e87dea59712543f0529f88364a7a963c35506ae106c95fc05f07194aee7b2844f1e8d4ad6244848d0fb94ace24687e0a53f0d541ab8561071540263c8867b06ae0d6c8048480a4e707240a38170a4d318b434f8650a4cf1e44240867b2013069c80452658bfe0ab292bc14f05d510e627684eb0871493e36b874b142949263598344a433149c3d0478b8a4e1e2a61acc350099484634186790c45483e08782d321951bc629886f0a3e718848edc6830cd11fae35087eaa3a705148e947e7861a1f9a2fac5610be9474e3178301227d46e63458254a30b07748c7508b9f6a096218dc1dd0636422a8bcc51b0be145d633c8348a2c70d641ad91d2a2b31ab41879265211935a626684c70fc933b66b48ced01623b528aac6bd0d9a01328a1c5fd0f2144fe07a85e5249d44de1ab835b224b0444240511788364b9a889c1310c49433e0a891628fcf1f9c8675111a4823ffc0708ffaa21f07648c550fba22645e40cb50e3a2ea1042868c31121a143360ab92b4a1830d5c1b89211155d15b62b6856f0d2d2ec65d88348a15b164428e50a981e203d443f50a78bfe426e3538626a0af17cc7af50539056096c46b5017835219f412b46ffa01a1bfc066501389ae3fea7f5c9e507613f8e35887069dfb125c4e34da5802203f262bc115155d314631386a70be1312e345867d0c4d30f62f4851c98630c5c83d42cd8d660b32455c8ab05fe225a614c499091a27324a4c94905720adc45349db87460dd24bac9db12ae27740cd897492430ae44904c19983236fc2338dca983311a42358f46982743048544969861225a2607c6ad1fc52ffe78b84511e3d252644982c312912fd66e984631ba12fce15081f88a7f14fc2fe837497df090c2b48a610012087a5f1c42b1cad2f762b491ce97af0c6486647678ece4b125eac3750a220ec221bc0dd086d2f3600f8bbc978743ec2724bbd816a47b2552c51715492ec60d48258887f0d5c1b88115087d2e862918bfe887f120c21f851c9713007c5b3c5230a5e48722dcc6a90b712d8e0439278969b02d42094b35816a007c031807d0dae1b7c7f68749043e142c1af48b3881622ca58dcfff200d2c362338e9e957b0444557c5fd0905046e304811a8a0f141c58c4aa5844e1f22550c12523f92a6e0128af4885b009c2968353002e147c0f680630ad21e5c379874d001610b48e04a778e021c3c13041f58a5e147c4e482430e021be4361870f03ea152c15f825e8b47005c2d14335866a47f2224c5c90956112252bcf6b08e63d0a510c1e5021e0b3c8dc4a098bfe4442501c2d5233927ae2c586ff20b9279628b85f09393090c58748e191d60d0447049c3812606424e0c5c90be126de1218af2936312ac8d849af86320d224d6c4f5224926a635088cc934b157c2d949a1918a0bbc31e85f0931311942318d9a8d6f1adc1a249838c72414a4c0c31924bd25fe28985f083370bfc0cd42cd859a24c62ff86269237156428e48f989be2ac2457c5ff055d215e896818a90ab017c09d47f38b3e16ca370cc3103ed1ad63c2832b065a0cbc59a87f3161a1ad442a8a57146e2d9c370823917420b8448d82a1042a2e22370c855146e2d9c59a87f30d6a1b8419586930d020cb419785b3125209a448f48558fe62c343708bdd166a1ad458787010df21e148cc8bbd0fe62c343708bdd166a1ad45878fed0f5215a48e78bd707021fcc58686e117ba2cd435a8b0f0e0a1b74907807714062fec90d47f3966a08d452b87f30162280c1198ba110aa215c5b348ad803a059c04047f3865e0cac8f28bc30dc22f7411a8a570ace08cc5d0885516ce22b45fd87f3206e2f8c36f87b11fcd22b61198ba110af084c1418b888fe70cbc19591e517861b845ee823514ae483c1a8878503d6280c5fd8025206e1b5c3a586bd073e0354068849f179a46c455246e18dc22cd411b823d161a1ad43f98b6710ab2c445208be3052a2a923f9ca570f0a0cac196832f05c2492448d870105421be45c48785042608545018af317ad1b8611d8ba08d6b1e141218b0c8aaf3fbc57780fd02fa04a226ac1cf03a6206a269c93119e605ac68c40c989a61354348867f081216e437a8687035a06d4064823504722ec41788349031e4a22064c4d309aa2d34348867f081216e40df84f109ea06b453b80c90aad163e8938ae889ab13545ea858f08d22af22c7c4d517aa48b43f944d589a6102434881bf0cfe13c427a81ad09aa0efc1de8a77169a03242db8557816a217c244886889ab303c26a837917ea134c1f384090d2219fc27884f509ee16dc2c789a489ab0f541bc8bf509a60f9c20481bf09e213d40d684f714ee03241c38a2101661352269cc2909a601ec35a8bd50aae11743708c568f7307b4394c0630d79134e35a8bd50f7231443948c0f047a29dc03284d30a52315c90f87f3889e30f2269c23d14ee085c510801b09a51ee63948c0f0d6a2f5410b8a210a4e) (q (ReplayFast.packedGroup 6 0x2b7a49cc20b1519216e062820b15f503160a4807b018a0ad434681bb03e20ac437a867f035a04e4313885a91832d9411c8a4a90c714dc1ba47c1837e06b458b45b98572251a2b8c477203513de05984e688f320bc41384bd105110a62ad851c813708e41ef4005889a026c90f800508c22f4202cd20b1631001604d921f08ca01641c183c9000a29ca02cc09b243e1f0402c84650cfe2ae4080869109e21a3427b8c2508520e1c02d8131029216e43138aad172910a604d921f00b211e42328ab901fe003c0088101037613d40d684f7027a10a45f8924b06e910a690f8c2509e613dc1b083e70726302c30e913b0761026e3e084b90d0e19fc27a84f309ee199c2148571077a0044222809b189211545f3409b88ae026a3e0c05909e213cc3ed87c10976130448947c189e613c43ed890d098e2422214c059085223043e0847988f2130c43148c188c63082431c4f109e613dc47d84c913551f061f3844d08c6312491c8c0288f313c427984f711fa12ec47d44298f8210a49168463159a30e423784788f83115c22a8c3908f30f1c5f344299892309423683c717a1092e02a8014813711b45e8405980b212e43e04059a25a0c74916912d030a03a404d84c1138a10a418b8a73000a01645ca84f509e2272c245846313be1874624405989e226640df868d05860adc16288cb12b6277c62680590aba26545a4409b938a44b425c81bf037613c427a81ad036a1a3427984f7135626fc0498fc5062e0c740c6897113222754916862f0d3e179489982b505860adc4608955055e0ac46268059248607c449c88631892305404d825b08f2092a899c4f309e227542f2922d01d244cc2268b9514e6312430e8004a26713c427a84f31f5d271689684c70976122427a84f3063a2712898c2150de944b625c81ad036a270a214c4f109ea13cc4e5842913a940e65be828d18cd160e01280270b0526d624c849713692c3e8b880db1f7e282407e4797961e0454240426f8c3a278a136c025002e018c2b4826f18c609ac136903884df1bf437c800b04de1e5a894c6c318c6041e14f8106a1b71ac486d510d94ba3f6c57641078a9e470c0264105820a041c3a950fd986e04da01cc03d007114f60ec909f031514e60f8853d0a7216c2867c0a90029431e0438c32a18719942e491cb21192c3e23f8ae50c0209f253bca77161d0ba6174831ea15b1a2c33e8620a12b0c740c947538ea61bc2820c01b2382009c3aa86bf0daa1e7c02684992375154e05b804f0daa1e9c2a8c5530a121542537c01914dd30f629d904095933f4c53086bd04822b22009c0131879424e00990aca0eb004c8b24aa580262a92822c0132409246e009891aa067004c95747f380261fca0acc01302b1215e0098856a03f004c8964ff5802642522aac0130aa93fc600991289f9b004c87e4fcb8026479a3cdc0130f35138600984e09f93004c8984a3b802628ea299c0130a653ec6009901e813b004c04e4bc780262f1a7d6c01322193df600990748063004c018459f8026167a3e4c0130f91388e0099044832b004c0ca4633802618ca6e8c0131fe935a60098fca986f004c7e44c3380263f3200ac01300291476009851c9567079471149ed862203e2403c80707b91fe618387f88fbf118c3ef470b814e1c2a26ac1d709a901460aa8050925f17e44f646a58d4a24ba050c0a115652f260508bc8942f028450b4c2d814230b2613c0a1184d2dbe0508b6e972702845c94a6b814229aa611c0a11865301e0508c0697ff02846114bed814230da5d4c0a117d91f3e00990c68bef180c3e74325864a17da424c46b10910d0617b8340935f02a4961480d839249c2404c78d230d201e1f184d9076120160508ba8868f0ab4155867b034e0d1a401c2d72491200633e91328fff132c8494339a0661cdc19c47fd898a49ca3fcc4c524d10b0615682ab0cf60b023fbc2eb034a45d417647eb804e14c43fa47e58a4648723f1c9891b291f862fd85448fbf119c2288f7c8fbb118c230844d1efd1f6e26184cd09922752269c4d321851e460e581c9038e21322fac2d71301146e2b082188a2b3f5482e435b8d62496a1acc6b306160d121abc01b18690d567f88c44864f02641ff4013864e004c89b914324cd0c9e1ab835b002612040d387df0f2219ec28187dc80271f7c28a8359213a146c00985f51011004e28d87df0a2a0d6484e83270fca004c8b1880109860d522fac7df0a2a0d6484e8327002635a41aa435986b20c9c28a801301fe1f6a28dc48906b1146635689ae86b30c9c3f185150fbe146c1ac835b0a321fe44f781e50a061fac7d886990cf21aac0e487fd095e1ffc2f587f7060e13342ef884924a1146619387e3002613241aac0ff0fbe0d541ad8fad1ba2114c7be4327864e17d428a43278a2a0c9c28c47db89121f7c28d835506b6122c3df8807214217aa193c4890fbe433c28d835b0bde122c4038803214220348e883268a3345e479587f88a2b1f7c28d85190a2a20143f087db0ff22ffc8cd84990ff92ffe3f087e30a32145428d87db0fbe004c1aa835b01f603bc7d68dd1089a373a3f0c7df0fc24ad4360c6b10d811f86246848b0fc1202e5ff8467089e3cca3efc7df101612248bc913724cf125c9655179892a1ff2405c7df228617d4402c4f90a36146428a92b5092e1f6a2fac05f0be9) (ReplayFast.packedGroup 6 0x48ba093c1c90586049a348c1dd029e0c340c5468d85b604ea01cc5fd0c4d001600280388d0f001461e467f800a47622b6c0050ad91946002910e838b00140e24557800a155a2e7c005148516fe00291ac8b7700148b645b1800a47822c1c00515dd04a600281288a1f001457144f5800a173a279c00522f513c6002918a806300140184251800a094223dc0051c450eb60029000869300146e84339800a16ea173c0051fdd0a660028696838300140e0426f863a054426d913884db051431783ac837f07241818339101906ee4528489114506d6286839c835b0c1c81441498a621e52064c7fb07ce49343a740c5801e230a03dc5130bdd00161739131000a06ec33f84f109ea06b43468213042a04dc30f84be800b052400280c90cca24142ec826d018a052417a82990e361f0c03d80050192199423d82e7037e06ec27881ad09e623041098239026e27e459580c3024202c44108819103618b434e865080f7052400280c90cca11ec173826d00f609bc54b414984da1bd40a4921f24762e0a0a4c2e7226209b400280c90d0e19fc0d681b502922dc45b282ef0b7e143c5b58ad9078a43d41a492888a1f0b9c898826d08ba2a5a0a4c687036a052417886f5000a032428783d307a208fa287c2e7226242ac17385cb107d052628782e7226206fc33f81ad036a08d40c585bf00f6084c1a480c30292291c539858308ba296a2c1c5b103e206fc34882e704b2084c03d9131000a03240dd81ad078a160a0a4c5b103e206fc34882e704b206b41098235018607ac03d9247226206ec00e8149143a284c4fa835301a6019445686d70d7a00b4506845d140e0ddc2c1d0f5026e20ca0a4c5b1029201ec92385830e2e1b845a0471780f6059c348867f016208dc2d9882a8dc301941a8801d03d62d2406986bd0dae22b2287c6f505ce44c45d68aa317760d4c06985cb232a211411a8a55248e2e9403282e722622a8c37a82131402006413680c505321c5c38f8691037e19fc27a81ad029216c4287858303d61b8400582410dfa45a48af82370b662ccc1a480c31319211637a8bbb0b960b9c34381b505e220fe13d872985a245c237ac4f309ea0b9c8988729241a16fc37a807a8e5309b45b28295152d1bd614a845f175916fe10a82e784da03143488687037e06ec33f84f5035a06d434684f316be48345ca835305ce2e7c2df86f5170e0a5454e807b042e082c4fe82b115b60964597916f03d60bc49238237046a2e445cd8669149e030c29285670c9202c4808884503e620f237ac233018a1bd410b89fd04da2d7c4b88a9d003213cc27a920d172a034c11c8a4f06a62c1c11d8b9b165e10d41058ada886b018c0f6802508691bd606284f309ea09b45af920d172a0b9c4938b9e85cf03141368b5f0b961a340dd82e70b6207c4158827b000a032433f86f50cca189c4f146f58d221a1c0da868d05e21bd49238237046a147410c854506f60dfc1ee46f58d0e06d48a042e7818a13cc27a826d16be48345ca82e708a62a72173c0c504da212c5af426d837613c427a81ad04da0a2437a807b042e04f42b084be84db0b9c146826d1776487c2298bac84db0b9c14680c504da2e7c90f8453172909b610982e7042a1ca40d681bb05ce03a409b85b1029227a40df869103e209640d6823901860014064921f0a1e07bc82c83d10d42463c11988331692291c5aa8aff06a6147c13689f4906703c49624729851a099c51a820715f62d6c11c8a89016208cc11d8b27207215761218a7685cf0314173855d153a1bd610a807a8abb07bc062922d0dea44c45ca835301aa085c11d820b13fa08e41198b9b15b6293c5838b2f004a005c0318435a2a22722173c0c5170e085437a8aa2818b10d490f80c5042e15744fa8b4906a620fc59585cb10962a4c147801901a620cc5998a4704160ad40dd868d05622b4c13d81eb004a2bd417386cd0e522bfa425c20b161d20fe2ae8435000a03241428283152611ec599455d818a082c0d680c5042e15740dd82b5026a19fc816868d056224e2419c435018a0ad434381bb036a1a3411c823515460bc4105828505622b9c5b2455d8cfe06b415a902d086a031410b81bf09e213d41058b0f0aba0a0c19989f91066030c52580b1109a12244254833842e082c00280c9161e27e427884f307a608f40c3823516d62df42728b03003615a43e0c6450f991576105800501922c3c0df869104b20ad434681bb056211ec33f81ad205a085c56f8b650542157411e87c1079a16dc05c455d940219fc0d682b5205a06fc0618a55017202c42ae883e886b031410b82b5037e06ec33f81ad0d1a216c0f882b112aa40b421a8287052220cc11c80c312e2292c595895b13f125c600292550191256e0588561107d20ce33f81ad056a40b434681bb0562085c34381bf036a28045998b6522de0bc411a80c31066295221ac67f035a0ad40628955205a48b434681bb10b607c415882170d0e06fc0da8a3518922d6c21a8bbb05062e0c8b782f1046a030c54488338162188c41f443586a628d40128b5b03e206fc348825903d613d40d684f3047208cc11d80c315122c9c63380170162018c4e482430e0a20d44198435001525560d681bb018a085c15a81350d1a216c0f882b10cfe40b449cc5611119216e06280050192216c1498287052224e41058ad724aa)))) (q (q (ReplayFast.packedGroup 6 0x15ec1d64b9f973e425a55acab51a8544ce29785068c2b186430a847b0b7617c2898c5c70caa17c2896c3c719892cce660864719892a8e13e901d18ad25f617e830912f9131e51d83fe89771f6c26384ba933f44b44b38301133d26665998aa292c7258c17f89988ea711dc3a95103a206162243ec903091a21f27a0c46708a23d02896c14111e944862d692aaa23318c4272440f86da103a38cc1af0e31100e20190c8a22b0f4c282510f82b212da459c8b31039440631285fd03c2426c4e04ad982a62b62871d03309652cae3458b2a97ef08d41294aef851239a22e7c27f24d6173a4eec8ff061226ee43789dd081626ea06fc0df17ed1816302863295c71a3c34086268dc32b8c370847115dd430635886ab0be524c63588930a17b491411f50b185ce03f2855c6570be141f66c584551b252e0e7de85cb01c2037c5c1827a9fd72b746c744318a4e10c2255c5e11d15112622484ab00223faa836ce7d08d2361a5d6c6ad175915e693585ba8aeb15d42bc427584ea0aca42dc85b14fa16c268dcd1b0042007c679467788020ffc8bf81a9036e19da81cc57b0aee2a4a57dc32d15f540b626d81929dfb0a4c6cb45738a2215ca4edc64d02da41f245ec48b11791826303860913b6180a429cefd10a6231a77ec48d1df9187e34186790c3d402e80591e4a0031a2c8005029880a1a2c34285d71475402e318924495730f7455c83e29d4f3a2c6c384731cf926264c48ea6a0031a142eb4ff39d3a118c74b498988ce118c75147e393121f8c2358ed4915322a4743860d1d1523fe47f882b0816243a7f7ca3b08093f467be82589a37346c00e8d8a9be337c46b8828d1c053f363018fcc9eff150c4044eab9db2365c1468e7495db03347ef8aec9c732ba404080651c711c660d3818a8e17028c38c463b821a1c2a028c63b00a1388e02b80148a7307c429c4de1a18241c2273c01b09cd3746184913e9b9f15a43c549a1829e268237fc5270dfd30e60ec8ff297eb005413bc15304ed2cce2308b3295472a8c5fa4b3388ce2cca2b9c5170ae52eee2e58bba984b30941828c3898cf35a41574c4d964e0c7a624cfad14e530f695088f495df11645778f7e98730c244784c2592260c0c4cc489184664a122dcc5b905860adc448427784ee0bc25fbc0e1038110965fb8424984340dc893900e97ef085c5fb4969804a14bc3fa48e591ca0c0c17e896291cb23c417b88e48f670b5c18f464f8d3e193c3d94277845609dc1774341868225a260ad28b131d302e6198482980708d482f85f080e301c41184ae3a1622b8c85e86e0884b10949494bf7884a43d25f8c5fd213510ce1218432935b26b414c4be78d5219b25e8c3c309652eee2e480e6976319246734085810a00525d6c63705312e96342866c8a731e1429c4ba18a42237a5cfc37106e62a725cdc159096124e60d98938972b06bc03a8d689723111c3df44f585e2054c27a82ec93171474302c60513152e1e2208ffa97070cac0e0490d802619a225dc4bb121900f601e811106e92b2e871904890a30f9c2088acb10a12df601380251c292dc61f38fe5159610425b5c12b05ce0704020807100292d96020901e96bf148c28f8ea496b7180c1574b558c0643ca490c3dd07c61344922488b8c060aca442c885058e2482442c88511152d2657b843f11ed2d06179863d0c812cce5518de48c471a2c33e8622965f18f41794b2b8d062caa310cff10c3d15062a086210bfe0812442c2bb11092cae2bf8602964f190c88c4b1b874a3f6258bc1ab037a030a583d0c9163640120e4c6b303912c0e00880ac95ff47c42214afb8c060a6257ac6a70b611e5e80e879695b7125c56d4aef88de1b82571c6e108e642c256fc0e7002916e62dc88a48adf15bc31e851c935b26b4302851c928f251c4cb4adb891a21724c5c3710a8906ee0dd8497091a262a252c4a5009920560e8881495b343c417986418c82147256bd0f105e6190c2214ad38202078c2c14acd8162013a55cc4ab24892ad63068d3e955b24642638910954711a423584651f01180e30386030a392a768198159096915e62bc8298952f16ec2f74a938c2e186c14c4a8d81ce1f3a544c06d0159292e52586130c1e3dba539c1d90315296e4ff8b09105a2eca52ac343068a293e0d4912094973c3c3068f0a948f291c6a242bd90820af44274a47816a02c46674a438d4e19a20c7c1b10352063a51ac6830cf2188250ec52f1c29284e06d84f484ef09dc28e4a0d9fe211ea503c6ad176128061218ba093fb148c5fb48df804a14bc46f49f9a03e07024fac0db002927ae323864d1d3927a607880f5101d27568d38ec4939741b48f649c5986e402a4a3c2bb128d26460ac84b292e301d400a495ba06612ba4aac64d0c963e8249cc6890969249e619848091831a3c340862291470d3c1a98eaa8f7347b43dc86d689eb13d413e485b8af20ec2425c56913d521167948f070c9a3cb241fc3a70afd206e81984b482af055c40cc1530029203600b921a8ff7140427f81a723491f0e0d491008f2b0cb408781c08e3f0b4c2ff8561213515ce851857307b91c661178157222900ee1f890c8806f00ec01b81c089ef006c27b4717956a013a37ac5211fa104562419065022a03f2370c6e10dea37842368dce8deb115422b8dd28dc31c646f2469795f20b4480341c98bfe) (ReplayFast.packedGroup 6 0x14028bdcec71d82115c75f5035995240d47634fb381ba249a527c4ff149e1402774d23d0fc12cbe3e4825303622cba70cc4711c313b9e30192049b8b029420244939336124c9624da7932a125c962415982b247626d1c22513bd2c6e00a80a51635031610980c485d30c7c19582e88aaf155c0c54d598352163264bc99b0bc20a6a174c1c105d20a6263fc7c921e2277a5fac25513be2024345843e96f306a428248178916205a400c2531002095248cca47234919de8f28676919717942f189e0818b08540624787932a1e1c4cd4813a3ca01cc5fa43b7a2f60052062c0c5076e08ec82843b784764aa411e80c514060eda2d5c8cb01ea17942d5481198f202d463445ab8612372a2b7c289192d0ede06282d7018a24645bc82c9097e2dd42c88599065216041c8839506e20dcc1db90930c0210fc11b8207153a2d244ef83f30ade09e42d584c9093221ea2d5c5f3102616ac4748499102130e63e488f713bd2ab66ed8ce113d115be7d9856e93bf1f3c129485783ba215a4becda31b863d7c1468ee692332de40628329020207747da90b091d325f448c82ff11d11f7e63f8d9489932ab426484cd13bd16ae3ef85aa9043482c61c48139ab233b46e2828b1b4d2046408881f1026066c4104d5999da0a541468ee899c33b046ac80b119c13d067a092ba96073ff42c18b0301fd33ee4cd848b131931fe63f80b119f5491e08081e7106649d44cd4493892626320f3c1e70e4141fe0ef907ea477137c0c9507f89be01c2310c6b10c4101c60c8907f00e1100e201838e9bbf353422c8dde9c9f08dc72744e78012139a062c237018948e604381d91f5a43f2062c23d018903ee07d922b245f0364175522d8af217ba40dd08f242a144c40d51b995f20e3a899c2070b29368e8998da3052a3bea899c289051637727a1c34105da1b8270cc46d1b7d296e6e5846f1e8d294660b921a905b3a6464d8e8d226637d22e8d22b01f2035c15945ab9aa23a6464d8e351d1a018c29184e6818b16ac11d85d10b32296c4bf85f10be627042fc85c70c3603147a18a511059031607e81150189296e11d859914b63d0c70c4a5b8ba203f406e839507961f72528c8eb0f0a1ad45988a5114b530f68fc888b05b916ae11d85d10b3216ac61e8f4396f2064a61ec5ab187a17c44e085cb040e2a3612981b1036e2a3261ec23b0b56393c30f923d04ae06c41788c3c9d4306c40d4818a9c9f0b741038275a37209d22d5c20704aa094c2ca868b0b5606dc05389c10906230a539c44d1d410fd61ca83f5072117462cc85d120c208ec53982db0be6386660c834105da1efa61ec341183120b661e83948fbf38646698f431c9e20b47b345d18b3208ec10382db0be616543ef80f70be60e541e585d10fb91f7e2f980ff01b2036c1758341072a0f2c3ef459584aa1f24129868b0d0a1f3c06d8594a43f1f6c25d890ea43b04543478fa2a40b369407e8d6901b60aca13ac7c904a606dc13a87ce987b48141c848eb86520cac1a048aba51a30f2450c8ab05ee0c1445048e180ca139a1a0c8e111d60d0227bc52909ed12f625e8826a19f26ec2f09180814b029486752058ada0fcc14c4fbda176465c0a98fbca05f42442414c33825607020c1c18302fa070259cd1e72009295e03a8c3292e30dbc1fa83f112e117461ca841b072a0e447da85990d7617441b98015203e0edc03a47dfa40a295a2e9d16f1296174c8c445d18326485484781510a2617440c8881b167206ac81787dea43735a4159497782ce359227bc06309ed181634286048fbf16fc84747dd8fba1f7a4b1c963060a0bdc4bb520588c2118c7a351cb83b248127d1c111090626b633d89ac9f03401425f42eda3fe175417647df8fbe3e042278fa294af3dac2338f4285db0bb417585d12395244e52b8dc48983244c2608908935b1a0c34589aca41706440a68faca3cf479c2ea5205832641fc51351e7a3fe3ffa563c5d5158e3ffa8f0c44324d62172848c6830d161a3c4d6453da12214f28ecd033096d30d600d802518691536012852f0a992d9630786131ad92a0e5b2819091b32364541851c94a327fc59880b114a147460588e78a35b02c480151a79cf632d40588d349b3f469c14982871b3d469e6e582851ddd263e010801b18f9254e4a982b7131d256600281c100da00524a3c947056e0b144ac4a47948e02d405b8c6ca34b346474980b3193545ee61b8040a1cf180c8735091810e30dc8484f3d87c645ec1ee4b659f6a2d9279bd1e5047d037e00780ad01bd28762968a1c9e6b3cdc79e864b1e69465674e8e9b0c8e3a5a8c5cc8b048632528c3ccf3016636423f8c2430ce11c863f88721104942168b09244972b06dc5ca499f802e2e822b7c3710ade26b2447c28b052a3672435c2b7111d1536842854c90bb16fc22142f9933e2174245886a82830be424a8140a2f70e842725179933e269e20584950912269a4cfc495091221820a0c141133d45d61e392a693df04fc1e289eea0d3048c834516d88360e528b4c1ab037204f2825c1a9209545961b98040a12f0a6428785aea0d71284576472da0d61cb47404f1fa12e36b42358f1ea2c7143c28e51438c060ac288fd11f0a3945063148543118544fe30182ac824704940918c789e73148c2938f38a273006c0108c7aa26f42cc2ea509788ce11a46de457b8aee)) (q (ReplayFast.packedGroup 6 0x357c0588ec6818b165c06240558b3201520e2c0131fe2071208bc5390409015602a861d022e017c12485f324ba412c11b82568493017c09d85f30ac2146c833905b046e0bc492190c515f24a0a08bc055049227042cb83bd1296158430e9249022e446c11b823d07a227942f8897f032a0f1c2e5905f12b60d6c25d81011f6a312c12b44bb951a064c25d820906822bbc52385b9092e2072124c94b0ac2187408b8055046e164412480fd001e035c6f08b87189609525c3c97f0ac22e1a124c0550c3a045c4a582370be2172c4bf89c10f1a158488d8a8d041207f46258c4118ae482a08bc61d0b2e015408b8249078e0f541e885f30be243646d28101254e49242fb89a124ce258c4a48e7a929717cc02a424980aa045c30e8597046e08f44f285f30be20654924856120be0d6c6d3810102ba258c74c8e8d1c6a34642918248822f01542cb861d022e27041de8237047a0f441e385f30be225fc953924920be256c6d384ba822f01542f885cb0be615844f2819512fe165c30e8237047a252c9328b39022e2e1e10488c2929717c482f85f30ac227940ca835b0b9649244e08da717ea1c64750819307960f044a5814d00ae2e1a5fac3411cf636241428e6a95df2dd46384277802209dc1184aad9cf62bbc6c3461d80aa165c06285f305ae0b6c1e883c7254e0ef44bf89c112b618744f281950be20f5411b8213040e417c1c98bf51b4e12ec08a885289772dd4269834109763a5a4b6c2ad1119226e4b6848d113526268698ad523b101562cc859700a920661758c17103113260588cf88883338455690008307424c6694055a05e16442648a0300be050411b823d03060ef41e883c7156604ec825905b00aa01d47fe80ff13ea0374175921d0682246417c4183847a08dc81784c91406050402f85910276412c82d916922460e541c684290416156c5fa8183156616844c4418387821384865818309ca393c22080fea24740bc2648a030282017c09d823d0796015407f80dd0fb9424e0588d46a05f303c16b85970281218e431838c8fb71f6c25d4e4f87824764272405583b23eec77380550279258624a848b120523b647682fd12c1258e4b184971141303e2b08624980704047fe90f324fd0af615e881c970f388c80f80e68dd7111c37540a9815244f2044c08922f905560aa8b86861b0c348914bad86522eb25b5c30f181d2b260f58ac895af04c45b54ad38cf62a5a4f7c239180510d600b8434921b1a9c48649dd86522b4a375c0e315ad16ae00d87e4898323fc37589ba897712ec26044c9a53e0ef41ea83c7205e46e42cc8237020227744f78e4f042a084c1c984bf06d6132447f9181093212542d54e4f8b3208dc1a191a3034a069c0d4807524d616448a185f70406424a4eed29f205e040411b859907aa0f1c8dc8e4f22ea491c945878d18e227748d2912ea53f40bc8dc81011331310662082189637105458d502f9e5646e411e902f065207746e2502fa37208f40c985910b323eec35d91b7205e12fa946d1b70fb937167da90b1032516b62d68b1b9b8a2c6a92bc21504260e528dcc3d707a20f2c1e085990b22031411b925718620d141a1867b034e46e48d1813f24d7452c4ee51b9a3724ac49425257846e0f2c86f88f907a249aa4eed25713ba433c78751b9972a450a6e2c36f1b89405e1a290170685468e1a283430cfa468a52bc1af036e295a773d01f032131c639689e90e4236aa556c0b7016a31c2264c97d155a479c26485e31dcd0b961728080944f41ec080494ba372086227bce7d1a2e38cc64c8e8b09ee3a0213ecb95055d038613e827b01c24202328ca271296043c328528ba2362232848c67b2121254e2448952880f0df420344fd89fa183c3098f9ea4a7075492952579f6e48ac95c5175a4ae45d2942c20b07293b761bf8ae49b3f367c76e527584fa09dc13d52719cf63a2c1458e68a4d704043df8c1905da4a2259ccb39200d495e92b8d9b051e3a7292bc2910526362290fc99b058e4b128bace7b1d160a546c35137869611fa5bcc3ff080219f45bc45a986da16a41ff414d829a01d26ecd1371ffd050611d8140867f3b9c23884571bb1050692b814124d645d40624141828249ac5ba80c507aa0f1c2cc83bd24ae081c11b821305b60cfc6d387e2867f1f244ef8051067e487c556526b87a2031292bc0c5040e393c0a083d100be2acc11b9256867f1f248b089df1376277402886eb067e24644135257a1d2094c2d087e2a45f28ec7ec4e4f8b3203141e881410476393c5ba92470fc545ee229846b1ec945e60f281369bb73b9c7c8845f1bb5400665180b31a493fce1bb8ae49dcf37747cb84591f35206e90a81511035050610a8140904320847da8040828308ec06283d5078e0f44773814101b603f407f812f059e3f1413c4ee7a36e0374098812f01fe0e4c0c8882102a20dcc90a4141a4d616442cc80c507aa0f1c1de83d1040e08dc1098ee7025e0b6c09591df243a0be448c81411042495c4d7896322f245ea0a0c0ff245e0502773c10101fa3ed406c819103be3b9c16e83932002315c0dd8ff324e245ea800c36d1fb2400428e5271860a26ea935c0c507aa0f1c1e882372266499c16d91df0b41499e962810101fa03640c881df24b7125c4ca525583fa3ec2928c6010229492e3a98ebea4173ec410251a58352) (q (ReplayFast.packedGroup 6 0x62401b85d30f6e0bbc7df862300da2c6c017406d830e062407b814f065607643e7822f0aae1e6a017c1890ba6076401784f1045230da017c05b209601b401747b786561a1483392110c7a33822e9c14f0ba60baa01bc0f7029e0cac0ec805b14123ee43ca80370f9e0294544821120ce46223ccc0d913451c3e63b8e088d6f055c1774611936a22c22d5c0db13da45ba201c3cd0805159689a87b688ff26b423f454b884a0152251d02113350a965ca8b2b05610a8e1e5823e84c704943098552848b031c02a416582c208ec11c82331e0634cc73c8e470ad205946598017016247b436b86df1fda1ec44e491cf1c0e082c780416582c208ec78182331c8e08e46998e791b8a3b8c10b8f0103ea082470341619dde0584699823502ca3c041058dc51dc639e47238e070486098c1228333212624b2131d249233a405c1608884848b37147718595051e36a20b2c24502ca3bca122c1611a6608f42a38245048f0f242da42459b8a3b8c0b08d33048a3bbc73c8333047a3c0c1e98eff0cde19344ce41659b8a3b8c0b08d33047a3c0c122851f0a8e08d472385691dde05942da91cf24021ea400180931fda088416f9288848b1adc1a19249068a46740d3867b055e452a0b2c1611a663bbc1ae8dc51dc60a3c6d4809301160f347fe90450fb905860b085ab196608247038e79016a3bec10b8f010a5e2e2477983c707663c0c77a851f094505862d58cb3042e3c047778dc51dc62e045bf8611041243fc73c8e070e1a1c4c38a83330a5e3f4c36e87a70f6207dc0fc8263048a091c15182a51c8e08dc781851f239e01fc2a5856502c20592308ceef00120004387807c82cb059430887988b57005c8a182371e06451477985ab1e02431c8a182371e0639e48a28ef301624a628a2ce791dde371477183330162005c4ed82651dfe1c4c36e903707763bd28a1c0171dde391c8e891ed0e1f1b6438790ff9b8a3b8c73c833304c9431e1058e06a17b0a9c02350a78166411c816c2a7246140ae05988de9b8b371459c8cb3047a39e469980b1042a3c0410392b71c0e08dc29780251c8e098c2cb833102813cde95b80549b8b084c6598f03042a3c0428f82071cf2381c29780250ce22fa412187a51c8e1b4c11a91fb1a652fd600d85aa97e3149c90045ab8a3e16ac28692009673017402a4a0f8a3e283a590cfff02352a0e1af87a117e9223e010801f1a0118d61f084152489044e60281130b320acc18e86350126138c0c991f71e3118d6049909517e20c74271912b1f76471c24144dba27617bc0ca85c918150c6e44792971b79044e18d8599212a0c74089888d0d4e47cc2cc831b0226223431a831d0566136c31c865501263cdc1f044db8636044c26d888c8c6b17a4353831d178e024c7da823f0caa089c0e245d58c6a43fa26dc6a70b320c748bb4113a12a429c04984db200a0acc84a8ddb01fa43640898203041247d446144db8b3246dc2ea84db0886111400885f689b7136c81583f70bdd175618e8b39200e08d481685d48ca3120c86387188567166404981dd1bb509be7be929c83bb138c04981dd07be0c742c982b304de03dc58d90bc8567138c04981dd07be0c747da8fbb2256164c8db8b2109060acc1bd823f080a4912159cda523ea138c04983df212a43941c98bd5081e24bc25f41dd980a0c7404984e31f6a19447dd88152256164c84a90e5070a0ddc2428a831b8a0774159909b097d0ace1038545056611ec16e4a839f76076409e8207150519462e5865121b143be1ff8fd906f643a284ad0951809101e2038fd8a12b024c18e84e31f763ed484a8599174a44ac11f85610416085412c82b11f7e231489d90eea27b17a448d512f8cf6476a6edc31d1bb5448e32d86550b76458a849c2152125446e2fd9274a1df01c411881d91b49434e337866d00f618ca84bcae9224e29721d7d097075d35667d684be875f10641b583af1ab2101284bc41906d619f4345919290c7218c1ca42ad855a172c28e45758aea425a7e1c56904413cc64468b2c88fb14c423e4f199f863c642278f30974b19f45d24a078632281a856c1e50f35187680284830c3a2be2849c20b042e06826edc4e3032500be01780ac811f023c02d81008ba30b7433d85d084c748cc121826291df15443d286d30eda013c24b8412909b0f541e9866e8fdf0f543f747d791de213229dc53b0fad0cfe19f8dda93d7192c4f58eda9dab3b4c3248ed496a30bbc341861f16a111f6121802d08f940be250910ca003005c00e8c789f8f149428f8ed89f7b14bc0fc47e98ad21fa2619cfc70a9d254e0bd8c32928f251c24a89529f2f19f434286689c9f11342318f9680b7016c9544de181ba4712673c6ab0cd13146628862499c317c432a83ac98ef009465a4bf7840e2fda638c5c704ed31a66c48e9508ba3a324ebc4c313ad2b4e5698298914b18dc8f8484da53623c240ac681228917b67de905f0bd9032e15b82c512b9030e06580c289ab135440a41cd89aa22940e6884c982f02cc653428d9e8e3b941468dbe914b135440a88a497eb007c634495b92b63a7a3cbcae50f2d2e1e6798d2b051a3452577d0ef109d20560ea8814934705ec07c495b88d236422a0d0ad231e1acc0d482570a81252e27484ed09de268a30ec68b04ad164652b907080ab08ec02a44bb816e02d463b424999ce) (ReplayFast.packedGroup 6 0x16de1048d788b4f0f2c6f244bd816644121b3c0b3174106d63a586bf004e0f9c0da8366880712f441743eba32a27ac76a43e9842641ea0b7c20720f501ae11c806b14062762043c46114e501ae04980870d4201ac0b78235047203fc49280dd0b6e4a24174ce95089a3a5a043c08707a60f3492b42219bea326c01283ea80d7021c1098207042a08d411e823917ee44cc3e4825500d6029c2e4851304420f4c4dc82e9118508865d288c10be503363a087490e863f4c36a9128810f024c0808093019a021c31d86a1046a08f411c84030c8a249407f85b70022035c06e805f0b4e4a24110851b04162be41f442218bde171483290cb0441169e2fb90c50bdd088673d8221128d12de293884a8807024c06680870be624947fe897f218a081402f851a87d7326c74d8e8d0343149c1ab40cd847218ec06681a10cd503360d082390c7611ea043c2350f1a090431d8239010e165455287c904aa277c03585c9032a144c00780d9096e0ec41f58e351d2237d406687010df246647478c0b25550fae04382350f92144c63f86a1047a08e420183eb0ba1100e2ca825518fe17cc5d281872511021e11a863b047a08e4105820913b207fc3c6808701fe249406e8ad90806182c55e90c911460fac1a08e6b1d3638d474c8e951d1e07bc2b4851f0b8614b48a48c4487d7058431983eb121a0f0c2d385d48807021c07f81ff01ba249456c86952096095c5e38ba524a2100a1f4c8a31cd63a6c71a8e991d2a3a3c0f785690a3e0fa234ac3410be619ae73d8e6b050e3a7231dc08b0c761a840b789d9046a08f411c81a9025a094c12b8bc7041607f434586850b4e312c00a89f501ba48742eb85f3174a100e1e983c3080512de8198bd1096d18ee4ec805f0f35021e0b0817902fe021c7d680050c75174604983408b6f08bc17544f187a63b4a23dd27105060a440b2442385ba081c902416f82de0686049892482df08d411e8239034205bc21185b7041611ec2e884f1238e3c622e8d21f216e128a23dc3bf0ba2487c23d84a28ba313c404584db19f516de211816f0126068411a823d047216dc1df810108f6128c278805f1ffa01ec93144f18cde13c414d45b782de08d411e89d900be08641ca839107722be423dcb2b21e5108e0b780930202431411043eba2562e9423d422180be158428d8af90d2905be04981a102de2654110909d02010886103841b09fe477c2e8416f856a024c0d08235047a08e403b80e902020b6c4cd816f0536079c2f0829d0e3a1c6c37787390f0223cc265817482df13e485d866f2512176414e871d0e361bbc39c878111e625943c8814502dd06860b0818707a6068408083cd00be0882174cabd09b508861ca8561013217cc89d9122834337841e183d3030e08d411e823902023ff440c83cd0342088410a83ea84434a247828ee5050e3d1a0d0c10104420b6c0d042219336178c944844f1ec9068631192110c4a15fc7f885d71235058603b822103420ba435a8a370cd608e40b085b708460f0c11a868906560cbc194823d19ce23ac14d83410bca2ee2475cb3116ae2ca457e8b53167e14a417086491095108e33581bd0356108c84c4161834208840c3807705d208e451b89a511d626b411a878516ae0584591824305c218aa475c07705d208e451b822111d526b64d281a10cd6439403b82e9146e0cbc194864b05162ca4046829a934b061c17482390d6a08845dc846d175d19ae11c866a8fdf454c02d8995131a123c4cd466b8b6e37840c382210d121a040d983c307ae19a48b345b780ee0ba451b81a104421a24340832f065208e433580910b6e0a6c11e87ef11d7314c5b9828b175d1fbe195832901e62ee43238bb48b6f2d5c594828b16610ba64d281a1044206e43448693037a1a040d5868f06520f242c685b700b6024c1df8fd90fde23ac1748bb9219e2e9a2dbc9a50b6e0cb419482dc934b16dc460c2db13b116de11088c10b6e1a040d583c9222916de2db805f134706e434784bf06f612122dbc78503e208640dc868103561a3c1e4858d027a409425f41a18d261a0451e82150d261a042a585b70f0a07c41c481a084431a4c340823d134a02441108215042e06e40d5868f027a46dc2418561065a0cbc19484931e6108861108213046a08e402e805f065a3efc3c2832b065e22144d18b5d160a286459649a3865a0cbc194876711630a0c5944885865a0cbc1948b850ece2cc2110c0910f0a07c410c823d046a0cb47df81eb065221645a78b2915fa2d4c110852f0a3e15a408e91b705ba2d1c30583530b86478a42cc78506560cb41978329017221641218b0104d2259412d920890b30cb4194832f01721e14315826913ee2dec5bb87b78a3e19c2315c32b065e24a2110c23d046a08e41968fbf0f0a2d3c59489f316622bf45a9852f004a0b842b48be90f3e1e947f686d30442000c02645d380aa16ca2abc85918b113c679a8f0f1e12191c786422f865606940d8814f0b05080e10190e68273490c86c8925005e45c2086c797088d01a623484611b2900be0ec802f00d204e40ec8311215e30da036c3bb21dd01a6109802f0c5604340ec923921a100be16d802e806f403c03291cc805f0cac0a78037025200bc0ec80f7006201a41888fb4806f00dc7dc83110ba500de0ec832b029e03dc114803180621e6a017c0f7029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47aa068c0e905be03446b58d13136e090c37d802b0e0626e482e83b31aa903467e780e9016200ac1218e6301a21a8441540eb8622081c63f832b02020f141dd812f124a03fc58185a915b1034625c809f0986131435088648057208c418883d032e1ce439d871b0dde0a5c1338b270ffa20d2014c067047e0c441038c7f05be084c10a80d1005232046c08d991aee33fc12189b71faa0872014c067047e0c4c188830b040e31fc16f8213056a03ac5168a29192a329c645918b18ea14bc10e8063003a1c1438086dd0df207dc014802b01f602d467283c5010205a467540fb904620c441e816302be1b240cb40eb80ce08fc189820701d6344c6f78e4101f6114c73040fb816227044cf8e6681d7019c11f83130616081c63f82df042a03ac6948e0101f63b344e082479db6041e0128a6f0c1a27b207dc2071c020094297806303da00641a980d30d8a002c35e87030dfa1e94366907318c6142c08340eb81d6342c05880fb0e62091c2298e2c848f2704718860d0242154c1bb8e2881f7018c816801900f903ae12189b70df61c0c10e905d1aaa0ecc2da89b9107103466f38cef1dae38bc7328d6b0032009405881eb0486018c41187d1043a03ac8a840678426081c10a8239046a31fc04980fb01a2379c6778f6d1dae38bc7328019004a07ac04883bf048e3e3c394835100ce10ac16487f70e0a40747d2800a81f701ac02d80fa81a308541038213012608d411c8091077e091c068880305921fdc82885ed203a2dac04583d30792145426085a9015200540ab90f1223d145672e8f8913aa3e648358f9481a331fc16f83bf048e14546538d991c82380475d801903da00941a8806720ba1c1400580d101a639dc8f38ecc8a2b0efc16f85150e53079c84090bb034a06c442687291705145666b8e531c3a3d5428a89b69413024403549eda1061bd24f5c289196127661458002937302c405b8d5c936b009c2989232935b02cc61049a58ace01947f391271159092612480b3016e34aa2d1c5a31d2d05ae4d2816b02ce359a4d2cd4b02d23da24c1c0b1184125de4bb816b02d235224bbc9771ecd24d62b48bf08c6b18d41f1491b8c1a37fa206c51f081916b620a85ac8c9733fc6e480031bc619bc0c9864b2579012605980170daa1b7c02480092029219e170884a82930d3c0a444c3905e130c43345d5804e17522b6c51d0c6615b433648eb8d0a0f0c9408a7c9183145c5a4459b9482284a26ac527201d0c3e1878982839b073427c84d483af075c27c859b00b6494a447c9e31879214617a8f42904307644104819825e2b5a27ac32b09e91c4e26e8baa8dcf076477341cfa10629ba093c1cf06061b9c093463b994a02cc76145d19a52305c76245a7a0ce312c2bf40038b4e3cdc6f585d11bd2000c31d45d1842e320c6cd80031ba63cdc6f585270ba2340405887128ba3085c6418f371bd6000c2e847bf80362d9a3c5c0b10b6f148c38940038b6e085400145b78006085c6418dbd024a0e0c6ee8d9b016e013c36887110b6e031c13282390666372a2dbc0030706377410b8c831b3602dc6de8125027616dc40e440d87ce299c20687aa8007000c2d3c5a7190517560328017016606d483c42458c26049484340039b3609146808003016e0f246ee40039bd2091468083d51bd6000c6ea83771bba098c6de8235040e1752001c51f126a485c001879f0f4e08d411c8fed0e2a360c6e5826505ee3f0a3c0c043255117566c189691af109166f480770baa37ac1e380430489175628f80b1002e30846eb83b31bba237c6bc8263040e36f22dbc5a71906165c6f58d9b0b6e340400b80b10baa37a42da851f17ea374c1d98c211bad1c4e2738c428bab17542cb8deb1b3616dc68085a71906005c0588dd30862360c1198dcb0b6e34042cb8deb0a4e169c6418d9b01622a0c3a487450dbe1a563d6807f061216222fbd127201917561bc85a7190637540138d9b0b6e340405880170baa37741d992291bad17562d38c831baa009c6cd85b71a0202c400b85971bd62dc46eb83bb1bca012c368876b0db61eb42098a6d099616222dbcd9b0b4e320c2ea8dd70d2a0f246ee80b70bee375442885b68bef17dc1bc86958b2e37ac2ea8dd70ace169c641878b1ba517de2cb8deb0b4e320c6f485f70c772fd46e945f78b2e091a2eac5971bd6169c64183bf0ba317446e9440d8a5a1d34361876906c61524247840c8ba3149c00d92010ad216de11a8d828b4f366c2d38dd30b6e37ac1e38237047608f46ee8d831b96340405a82171bd2084c1048dbd1af20ccc1218a2317d61c4c00086dd177916de2d38dd31b36174468085b70466372c10b8de90a3e084c1048dbd1af20ccc51787a70f461c543d68265201e02d46eb83b31bb916de6808d9b042e37a428f8d83201a1ea47f689c90b6d17466cd82171bd2147c2e845a79b36085c6f485230b4e37ac2ea85d1111d175610b8de90b4e37ac2ea8ddd0a460d7c90087450ad2159c3d68d831bae16241198dcb0c9a0ed46f245a78baa377410b8de90a4608dc11d823d1b06372c6808063185e05b42d345d5842e37a42918d9b0baa37ac11b823d1b06340403180b50e11175610b8de91b361024291835d0b021754680888f016a4804565856907ca360c55c87be8bab085c6f48d9b0a46174611a8d83201a1ea47f68fd317de) (ReplayFast.packedGroup 6 0x7dc041816d05420adc58089f7048602c4418416d8f0a2d74582816d13f507de3c28735149105de02e8b1682db09ac21a41638946016c44640d18d6a034400f8b4f0f0a0cac194823b0466316458e852713921c147f686dd0f522ba48d98a5c81a308e453c4089804a006c291852f1865020e3c28b8f16f500a6184807e8017084c01481f70b8a172404182b30bd24adc044800b0202045485082f901a2058c0588ceb089a33a20b1ced30237113476640d19ac611346b3400b83ee020c2f480290b8e4b342e58517040e002c16e811b1116069c020c6e3097d002e04481f701061a8495b85e90b92171c2e580290016084c103821501a208cc32e8a8d00822b4c04c8ed31d9a11646cc40d18b92171483290a10bd2171c9668ba5047e05b411280d119f6058a0b6c517186e08c483a825903622eea044c1f701061a8495b85e90052171c96682b30b9217142e58207047208d403583bf0792022c3368ba50a2a486c86082dd21de23fc57780f506063722041d2b703ee17242e280290be60b6c3508083020204548cd8852810707dc2f986a10c36020c0bb85c90b8a172c28b85130052002c1098207042a05b411987b3151a01045548349135e022480f8bbb002905b60c9834102da11946e44177847205dc117c8030be505de035823903ee1724014800b0426085404985f307920d043058f5d19ae3db417481770aa507de2f88215045e16d495b81f70052002c10982070bde0e4c168861b15ce19b411c823307be1f24020853b152508be01481f70bde1a841e483b306ee445c16d861b0cda08cc2c8885283ef081c10a85f1171a17bc88b860505b6214a0a7d08523c900a689892b70d420f141e98213042a00a463085f10bde08fc1c982b305ae0b6c080814f065e2d4c4198ac4829f17bc81c81f680cf2b34153880c805317242e58517256e1a841e283d30016084c1038215072600a411f90590cca0b6c3d987cb1e562a340208a930696214a020c85916a500a61098215078a0e4c95b86a1040e08cc02085f300521374194832f0b422d4a020d2b7078a0f4c0058213042a182c16b82db0bd2010426f8341020224644f48dc8808301044b18e9a808301044dc89631eda23bc7ae404192c6335a014c5c50b96145c28992b70d420f4c2f982b30cb6137414c8029044a458446083751ffa08bc02082f9137227ac5234041990233fc05882f8805302641a5822e8017084c10a832b001608cc1158229044600a40208067078a0eec3508393029e070c0fb85790cb6186c86086ba83ef17bc45f8a92838718f431c85f0829f0dbc2d4801518e2147207dc0a50801019e005822b01f618f411182330a2609dc0a7802904520f1407f8af700cd03ee10a8213001608ac1118029029e0cac95b83c50a3a0e4c1b8836d00ce04040978b0280cf08542da92b70082002c111822900ce084c10381c303ee03ec16d87ef045f174417c421d9a5202cc76241f7838616d407d8c3722f1053e159800b0466053c2f885cb1341053e10a82130656019c00582330452053c01483c5043a1a8495b822b0446010410381f725221a0c528861f05b908760ec8c49000a0e4a0fbd0d9038620cc74d82951db5070e6f38c811b3235dc67f800302d702c44cf40fb9066329c038ced7048e3802020c06705aa010434890d90fcd0106014800b0466200c0208b6b20a20b2403883bb178501c680e9118808317cc8b8915880574244605402980ce00ac01482d5061a0402014c067001600ac111822b02d6085407d919f001600ac03380410052085408082db00e105b66758f691da6359c05887208083019c0058233005608a41098207042a053c7da8fbb01f616d45c682ef13ea0ddc020416b846641fc559810081f7002c119802b00ce081c10a80fb05b604040a78fbb21b226845a840fb801608cc01580eb04561aec07d86830d16180c2cd815f845e0bba07dc02b001600a4033821500e3088c11582330656084c1178423025e01c419c8b03082a0f7c1fd839281d70774492822f211900ae014800b044608a411980670656084c0158639061e44ac5d2866d0cde2f9c54986ab238e03ac60587ef194d03ae0af8193181603440b180eb016220aa068c7ef1b3100ae033800b0466057c014822904260ad401580d10bb2270404f80fa82bf05ac6e48cff02da378a07dc19301f637246cc8cff1bc602c4201815f0e4103ee0c980eb01f602c40b1cecd08b23b4a07dc82f104e18b407d8121101d057e828882881f720bc5018c37026e1c8441281c30c9d03ae6b184591acd0346075816b01a103ae6cc8cff0162192a068c19301a23da42388f7081a30a546b78edb1f52034405884270e42027c828847881a335bc76d80b10e420b241448165203a3e9a015c00b0466084c66b8c8119d6116467489c117c100a6109806721a9002e033821321aa019c11f831306220c2c17a820718fe0b7c10982b5005203a47e780eb001633ac64a8ca7231631d4674802b01f602d466f83b319c9002e033823f005203ac189831106160bd41038c7f05be085415a80d11dae34a47208e010a5e005c0f6806300161c143d290730a16040416d854f0c1a17cc76d400b9f9e3b341a982071c020094369800b019e406407c40fb8ad641747ef8a1481a30b7c0688e2f1a1637bc00b80b123da272c36c850b0a1a)) (q (ReplayFast.packedGroup 6 0x58611582291f99054e8b780db01fe43640ec86b8826b088c17581b10ac903461e682a28187088c38582f102a60054057c1fd13bd023623d866a81133a0476382931b21020e0328567033901060448041010646f416d805b065e0ca434080d081071a4c340910a8083020c3498681015e0e1c0468083015e0e1c109868f0d02189c020808901860e1434081ab065e0ca4282878681870174057c08301121e140f881bd035604d410c80af01860cb419482dd03560cbc9628497132a106c4c3413580821a040d585030abe158486f40af8d261a0491b408da1f20f1c2d940418106022434081ab0d1e02bc04692b7078a04d402083870c4e017c2c689a2826b0cbc19486a10d0206ac09a82db0b1a369a09ac32d06520cbc34082dd01a340f42d040418f0a07c40dc81ab0d1e146c8e385f3237a120c02040af87a2020a046c08301120cb41978329256e0f4c1dd83c50d4202340578a310426017c3b38b9c815f0cbc19486a10bc6266c2b091ae811b0cb40448329065e02e43c281eb011a298c5428a7f14d20d442b385e50bce177405b901103e620e2046c785004a02243448681065e0ca400b91dd24621b4436d880d23da01945898c1d04661794334829a8113020c0448b2d042a084c5a789f3011a2d5c29092b700aa2d4c05783d307760f145228b3f1686005c4d640afa56e0154046868906561a041948667015e0d0418f8b30815f02345ab8089165a4adc02a8b531696191c10a8b4f0a42084c4f981ab036605740498191148a08cc00b909715f90236057808d16620cac0d581b306524adc02a881513860d02057c08301122cb410a821313e62d3c1e983d1077629141e28b53167e005c5a1851f135902363c28089165a084c4f98025010608e41198a4515fa429c5a183c516961e140448b2d042627cc0128239148a020c1198afd214e2d0c0dc868f06ee0ecc24289391e7611345a3408981122d3c0468083056a1e140f883870a3502360448b4f056a020c1968329070e45a444640898a8e0ad45718547056a1e140f8832d06522b3c10c4083811202345968083146e29145948161015d020e04187850112023459686b501a201644f940d181121ad400f80830f0a0234596852f065a0ca402f888d0c162f2a057c2851521023610980890f0a020c29786b50a460cb419489f3004a141c8e183568113020c2a386930d0204d403b8235146e0344109823d0b66216409a82390d261a04041854701a208f42d982130f0a1ad4195832d065202bc02d808d05ba182c044928913fd03460b3813500ee058451b82350106151c3498681065a0cbc1948239047a16cc05c80d10f0a2e141508b6082cf04d403b8161146e08d4212805b047203440bb413582da059c02e813482ef0cb41948949170904d6197832b026a479411b86930d02020c2a385b302da0ca411983e102ee221494480f309c60a6a0bbc16d00be059a0b6c2130d6a1e140418bfb16cd04d609a816700ba04d40b6832902ce020c3c2852f065a0cbc02f80550ece2e645078b0482db020c2a386930d02174a0b3c0830a8e1e140f88218826b020c35a8213162e04d44f88bf500aa2c7a09ac2130f0a090c0b681350476059a0b6c6930d02020c2a385b30f0a090c29786b50a460d34195832d065e0ca458b862b017209a40b689e7145627dc59d8faa82db1a4c34080830a8e16cc35a8785183602c451b885882cf1ad404185230f0a084c33889fe826b0bd4062823e81a30ba454782891601020e35a808301a204d40b38b1d046a29e400f823718b2155c3e0808301a204d40b3832b17660ca41a086b50106034409a8167163a08dc62c8527065e0cac8f28c11046a29e4032815d185d059e0b3823502ee05b40c5821514822e140fb8b60831705b40bb8a9f042a2e140fb8b6116220a4c5dc416d865e0cac8f2816d042a08dc1ee841d02ee091a0b6c32f0656479411b817706560cbc19483dd083a05b484a80f3053505b610a821722d204020b3cb0902ce05dc11f829714820bea0b3c077146e024414b413581062d3c10a8b31026a2cb452088b081a3020c13580d1169e04d65988a91042a05b2068c1350f0a090c13580d1010606ac0d9832f06520c3455f8c59047a062c53c80c502ce2e5c19988d2861b085417d8ac5051e2e6217dc32b035606cc194823d031616641a0413584d6034404181b903562ecc5da8215047a05dc2cb8217026a2212135c16101a2020c520826b05f62ecc5b0821502ee07dc5c242fb8f0a020c068826b0486058410d823f02c20cac197832902ee152c315859905360bec217426b82c22d4c0bb805481a3086c041858101a2058411f40d18b02086c041826b042a2ecc55f80d100ee28dc1448b7684d7160410d808304d6034403b8a3705d22a7c5c2828516c10ba63c2824305d22a641448b5c85d31e14196832f06520ccc147891d05422a52135c08315222cc40b6c28f1659034611f808381a2020c0b6823902ee424c1354297842a2c040fb8b0484d70854123c1b903560cb41978329042e04d4962876701e22a620fbc785065a0cbc19482a1212602e20b6c083152203440b68b1116ae0a4c10a8b2c82db2ca45488215050a2cb2041c0d1010608ec5a9823315fa085c4f98dcf0d69020e0b0817714821ad41a68785065a0cbc194823b042a085c11990930172) (ReplayFast.packedGroup 6 0x40221cc43908c229d221cc4390ef21d2c236844f14e111b605f8a3914d601142e48a4d14ca4ab41e58a808873011405f8a39023a13b4274849d089e182c53888b9236105de2e180d5087103063ad92ac817f02fc2328a74817f29ac23483c514b101160bb80c10b76011405f83c508c629d20bbc0c1079216ea060c045017e11cc060817714b22f4c238806b154d116e9568bc482ef03042398045017e11b40bb806b14e9030626a805b08e616ec022845b14b22a9c05ec0c1017a152a22dc05b017e11b422d8177236e30ea26ac473017e313c05f80e902ed11ce2dd804509aa02fc1e683b5150229645328567255a1d2c3d484731472011426a8a81017e116c53880dd16163f9c52945bb808a02fc53585bb0baa2ffc2ee8bc908e6378405045df80b601aa2eec04514d60f4c2dd45d588b60f4c5e445bb984e135461180bf0c8e14940228a6b08da2f241df8c47180d011605f80450b76118c61345bb808a02fc26a85bb1845174694a87588b7716ec2338bc88b7711445ff84ef0776301c2b38fe50e961ea47f3880506aa11ac050435581ba2c2a022c4d5008a0d542dd8bde86ab135405f837707062ff462d8af10a5a148430686bf0f3e153a022c0bf06aa0ddc1c1838508a2118c02283c51875011627784630baa17440228fe50eb61dea2eac4ef1416289450f8af107761d3c9268a10808b118c235852509de13b427480170ba23f9461590030eb2177c3a6849d008a0d94555852509de13b42748fe518561d2c2ef849d023a1b5c93d85d382ba2b722e8c3c5076630321aac0bf09de13b41aa838906fa16ec5028bbf004e0d943a7875b1fca174c5e2435586aa16ec5ec43558b7602fc29285d1140a0dfc5df8af10c1a0d522e9c463076a2f4a2e8c0bf09da13a430685d11716049424e877f0daa2b3459b45d18c1a005c1038ae1020e009437a8aa70f4a1b4c026811d08a246dc5e745bf86ee0df45ec45bb88ce02fa26ac4d50b760f1c0c545bb817e119c5e483cb116a02fa26ac0bf079e0f5c1ea8bc908da309a0bbc46d08e62aea05fc0bf18ca05dc5f640bf817e2fb426a837f146513565f680bf09aa307c1d98be517ea174226acbed0ace2d6426a8be507922a1c95680650ec21d2c36f87a9101a473c9518a3289ab4ab47ed84d4817f30042dd8a330b7e1afc3a08bed070a2f9405f8923150d16fe2e98bec817f16ec5198bed017e01ac00185bf0e821afc2e9caf10712317a2dfc021209116ee27784ed004e0d9435f8741243216fc54385bb17d916fe27784ed004e0d9435f87410e9e1d6c5f680171fca307c82485be8ba30df462f45cf89de13b494345bf87662f922ddc3c917c916ce0138e7e8b371254368876b0825139e29384e7251d160e03281b48afb45ec0d5457b83b242bc87e40bb83a602ea2bcc05305f5105e20b87068aeb15841c9456f80be0e4a2b6c05d083e460a257c3bf095d10f600a843d132115164eb8914808344ac2a280408ad73cbc79285d51e45159642488430005155e08081aa8aa703b40d54041808215b22a5c041216100c6020803088ff010423f453b808215d229cc0412459145602089528a1f01048f0450780823e8a282c041160513ce020885c89bf01044ac44c580822a5a261c0410c291306020857a8947010481c4485808215e223dc041103111e60208a92885f0104506400580820012215c0410d0d109e020867e884b01042df4403808216ea1d6c0410b050dbe020877682530104094434d8082143a1a5c04109e50d2602083ac85cf0104173429980820a620e0c04103810ce607a832f8bc6000a0aac011227617bc0aa83b081bf01042e7801101bd0cb617e81aa865703d40d540e181c242ea056c04123ea02b4858432985122762187c01105d10c36103816c85f701040ec89f885d700446d142e9a4aa41d20d6c4cb035909c61388c6683bb01042878539043103ae32e8c9b01d631e435385ef0b9615ba075c65d1936196435686a905d203ac0ee928885d31a9c8e3865b1946327422a8ca0826b04d41a042a39cfa119c7454297881e48ba135c46708d2000a131c29f2039091e0cd89148453007c5f841f7845200520f8caf9200a43220dcce9f24ae07c411981b91e7d07c678a8e5703723cfc11c823b1a9e3de40f88cdb016215749428e2083e3085c1048f7703ea38820dcd257027206e20b0cfc9040205820dccef105063c520d9c925239643620d5c1b31b7e4adc6c481ab1b8e0e1c10a8c7d1b5606e46e180b7027604942af881c837306cc6df81ab0706371a0d5cd890356370c0d98dbf03720f2467b41b9837231f479b8dc90a3e06cc6df80170766260c6e041b983660e146df41ab8356084c6d58d89037235d479b8547081216d46e4851f145e1e7c3d387a31fda3f4c38a87ad17de299c6bf8dc100e615f47e692b7046a33dc05a922104c906ae6c481b91aea3cdc6e4851f18fa02dc3f888df1afe005c0d541b99b12082463e820704c636aa0d9c1b318fa08246c48f371b9206e46e38d750a4e07c46bf8a2f0f3e07ce7f68fd317dd07c60dc8dc71aea14bc4fe81aa837b1474118863d04ed06e60d9821718f906ce79b8dc903662fd46e341b3842a3cdc6e485270f421d2436a801b041635d4012804d024a36aa0d5c23519ed062e875805482ef107c02a416d844631fa0b3d0c10a09))) (q (q (ReplayFast.packedGroup 6 0x195432d829885a72744169920f071224c221ccb1514cd108e22387b520390fde28985c704a208121ebc5f102ee03fa1e0c4b31ff625fc819439b8b96249427185f0873307842e4920286cb01a42328d8a86c72a947e6431d870e47a210ec9b904390b668c380b7099109fe0f2879484df17a47be8af481db03b418181aa834717bc2ff82d10366314206fc6650cc6172c189827f04f6444400881a301be17bc20f809104dd068e2e5831304fe0044332911104f6198c2f781a304720f82137c1a307bd07a61d184c681bf19742e5831304f6195c06f85b10bdd037e16c826f0b960c4c13d865d02ee3df451d80df0bde0b3438f911703d10c5644082c510ed0b662e5831304fe0044332911104720b6451d8a7d070619941ef42d98cae19740c6426f8b96167c8d485ee846346041628aee836715842f741a38cba195c2d88fcb10b5067e006800f006247d20ccc1bb0b720b0c244886a808b01140d1418f8cba195c14c418d869213120bfcfb51412063a0bbc17702263014827817f031a44ec0ca8422831b05dc089820702ee05fc60281131b4a17a42cc831d0ada04e403588c5047e09bc251847904621954845417f8126376a0bbc59903b20acc18e84e301262dd42c98fc5047e0f8407b82e923c9059e4fa8c66826f2aa40ec8137031a06c42bc40cd804a14bc06640c1821e0bea050cddf20fa353204ece1914b502162968df680db090c5764045810a11a4060806d013a02845e4837f140a06cc022808508a62f3c2e4812109da13a43ae877d093a182c2f740a1810a01b41e983c908ca309a042c06d010a0b64050806d02fe059c08040a1810a02840b3c05b00d601b2050c0a100da059c93d817707a60ddc1df85011fba455c5cd4177979246dc9158bcf16d206640d94167814201b40bc8187236e059c5e7844d17a5059e036804506ee0efc0b384b11fb90286060806d013b2efc1e48ba8810b05dc050806d008a1724847806b01ba016c93d817902fe021404e811903810286050806d079a067a0bbc177089e2ada05ec06b00b602f20bbca0900d90306276817706c603041b283151436410461f4315818201b41cc83150142118406e91c5184d0e661b18365073210e21b2c36302ee01b427784ed062a0e6c61f8ac101ba0f041b28023002a017c5b143c186c60e6c1cc8c2c8737030418a81770a5a2bc435f879f07362ffc050843723de2e4a1cdcaf10733030403683cd07720e6218ac46901830d8c0608bc917b20c54578436381820f5c1b181b30eb21d341e0436380da0f5c1dc83cd06c60e661cd874f0eb613bc27587bd0a160e621cdc46118190d8e03683d7077213bc27584ed0b9e0d941b18009000214241af87410e960e6c1c48a1087af0f5c060806d1792308c1fb8c07078610f21ebc0c100da0f3c1eb8bc9087b118461343f789de13b429392ad0f7a1d2c1b2874122d50c563a7875b036701b41e783b908b62f7a060c06d03660e141c38c2d01822bc20d9c06d0366285c2e780c187aa0efc3a78c230182301a0d9c3c900d905de227806d089a114c18a83f702ee06cc1e483cd17a50fde3ba875b0ee61d34227806d09de0f041ea83c907a6308c61383bf0896301a1e0cbc915e211c45ec431580da0b6655383c9014106ce0368b6f24de309a0cfc46908c22aea0cccfe102ed01b60d984e9033213bc0cf806c8367106c0364199882a01b205fd2430b9624940d990d9062a00bc2f9406d80da0664611852707ee0f0405080bf003e011482487570e82301c3b8843d16de05dc16c44558c3217c4898834d002510f61e080a10272011216cc9b117fd06660cc843d17fd06661e083f7008a198405085c923620b6456a84ad033230b221ec44f00d90fde613806d08aa2ffc02285c907ee173461143f780da0d7487043c188d201b216cc06d0a4602fc1e08757180d0666299834880db01b420a819900da13bc274819f883a26ca0ccc41b00d9056623f81e123f101b60cc80bf179202840cf806d184e05a427784eb09da13a40ac88fd12120b644814159984e0114953911715aa11645ff406d814213bc27483f700da03d447e406d87760114036836b07fe4b542e48a3a80db0eec05485a9008a028427584ed09d226fc481815901de172445d8a3b00d90fde02284d107ee0ebc79d845317fd0fde27784eb01ea23ea0cfc0a1008a067c613845317fe138c4e0419f88ca02820ccc0bf08da06645e4837b142e067c61384cf008a2ac41598fdd07ee17c20cfc01707a20eec6118c07255a1d843ae86df0d8e174c2a54199817e11b40cc8377083e10f402a83e0833302fc1bb837f140a005c2df867509de067c0cc8673076a2f14032876f0ec21b7c1e5808117be374428f8c2a887b0fc420d83b51fba252c1d4837106e640cc21e446d808a13bc27584e908da2ea45df83b3078a106c20a89ab129642cc572924312d625341348b6c88db11b45e484d5185a11cc578454b89d613b47e7892501fe2ffc5b780cf164913561c38a170b9e11ce3a8874f0f061d6c3b78c070776309c239815d099f3f3c2268bfe88e7011427584e9099e113432289c117fd11c62e78389140911b627784e90836107420a89b288732bc42e78a24817f29ac05f8a59078e2a041d983770706299452f8a7b0ba24ab205fc439017e28e40228461089e29d453891b109b2) (ReplayFast.packedGroup 6 0x1e8c3d685890b0e158c2f28f0f1f9a452a0a4c387073a0f541c285b50356024c0a4439d80ba01541ce427d965609f21cec1ab06f60e141c3805f21da0e74795871921be41c4429439d8b6a052602f90a881df23fc077849c8113312c3f04029a1824b9c20185f0800300046c8802904263a04044840c8053052476180291bf600046c88c9f004a29bc36a929300aa1e9c762851f145d00a60a480291d8e00046c882071d0210342e581a30be2133c2f7428b8b96037c2f8414982920a2c1c38c9e85cb471c4e08fff0982037c176428b8002364410a8e81081a05241058dfb05161b3435f84231d7e15c47eb428b841637ec0008d91042a3a0400c8a9a829300044ad4029800211ac6c8400189aa39bc0008c9f1412348400b839d029237ec01280291d8e0a2c8db811d009a1b543d382870dea0b92145c0291d8e13547378a091a42000464f81491bf600940f58ebf06a603540ce80631c7608cc14544d580523b1c000892521b2167480e84511d7d0e760148ec70c1e1834172ce81042a3b0a0a4c0291d8e00041038e81050e0a447378e930472036c49290d9161616740a940298002327c0148ec502923b0c10a820b1d0237ec092802505ca068474f42e582923b0c1058dfb042a3a0409c8e6f06f213a20cec01722aa1af408e86d705c9020e00b851f010505260a48e9f027239bc1eb8ebf01aa170c1a98001193e2824690801703de151c1c980291d8a147c2268ec107763ad42b38065033a37ec1038e8109aa0f941ce87590a3e1b0c93044d5807e432492881150a7e17ba0a4c00106ba1352000c2171d86084c7408149041237ec2758e9f176e1e7c7e984ed00023ef414f82a11f7e39ba276c2131d0208246fd82171d8613ac74f8bb70f4a1d1c01490491d8913ae0a482091bf6084c740813906f639bc274c3d71d520a84925414984263a0410b8ec31d8e0a1c7378b0d041237ec0148ec505223a4c1198e3b0ad207b4306851f06f6017c37a8ea9254a1e7c2de814887af03742e483d689c726042f9428b85163a4a26ac547072910361428e6e8113084c074840d22e20222206c40d09a3172c10b8213120a068c267d0670b96037c88d909a881b084c206408f80aa023c87544c9820223240044091812243aa263c1d70f2223c2259c5f308e112b6148828f000512ae02182188947005c28f902a893b22cc4634493897e410c2494473937612ac8c04431836e069c2f98177075910961d086e888270e4c1d98390881b3a041498ec6865f266c419832e869b0d3421583908803007400c8c6c879f13cc212898a877b0b5408043b99c9e3e442288f9a86d312648c04229a2fe19da0dac6471eb1062e18387fe8097163c8064009809600246d9818b078a36b20c5c04b031636ec00483cb1b65062e02580091b66062c1e68cf48317012c0048db3076a36c42b382288097361c0258cf5001236cc0da818b070600246d983b31b6236ec6dc83850a3e31ec108c0171305062e0c581b59b5a11846db418b80120f1c6d9404b9b6e012c6d6818b1b76149c0048db3077236c42b38235047235f46d5864d1096219c88687cd205e0b7c6ce849f227236d41408edd2419062e00483cf1b65012e00483c91b6500260048dad009633d40c583bf1b61062e0048dad0316012c67a8409072e06d46db83d5070e36ec09d837909f636bc1f382110ac2184497383690c8e000c56a844d1b690da645b84991379084620480a915d60ffc5bc8401002a28ec0d881b711ee2eec31184be836b00246d6804b07a633d20c5cd87001236b4204840c809700246d68409009610346c3404b809631ec00483871b59012e0048dad036a0ef40c58db91b7608440258002842302cc0da80091b5a0eec6db89db1b56005c29286470e4e12720dacd87031636e46d88065101a1b5c0048dad06f206d46d7418b801236b420485470826361a014c23d031500260048cf5005208d46be4029805231ec59c8dbb0a4e15a42c387a91fda361c1b48db917e23fa412182111ae50da61ae820908e500a600d8029126a36ea014c009047a33d2004c00918f602cc0148db91b0e10c46be82371b764a641b44431966a090c1b4c20b1ae500260148db9003e01dc1ae8409167236ec2938d87016a10c46be8bc117e22b2c38487410a1a0f9400486bf07022ae46d78db508ee0da2014c92b0e8a1eb42568b391b76128c6d58589005202d46c3402992561d2436f8028895b31ec05985b6894724ac3a287ad17ba12761198d7c88e736b46b9852f08e627f467a44739b5a35cc11a8d87140235f2101c511040510362098c7b1b6636e41bd805d1b5e103402a8dba881b481c20687a51b621db41dd83bf1b6e33d427d8b4c8827104c2da8db91b6602dc021847302761e4c477447380864a4a209cdb91b6602dc1ea83bd19ea36c4032880d00ce1b6436187690aa2126c209404b842e31ec1058d731b0e012c2398dba8097009411e8cf5002e02c402586cd1fda3f4c24e82371af912769198243235511ce10b8c7b041635cc0128d8708e636b489c90490e821d247e986d5009602dc0588db319ea0df411a8daf136a35f2239c21718f6082c6b980251b0e15841c18379238e36cc6d78db5016e15c43f587551afa1b5411a923119e911c62f2800288db185c0c785e91ef9116e7cc86491f35112e1dd82a4887b)) (q (ReplayFast.packedGroup 6 0x5841a283430cf6069c25f8483203a054a0b0c6ed140616b41a283430cf6069c95882b102c2082c2b28993078a0eec8d181f08b5b289c2d642af986246740804161855e479c0b08ffe8b5b30642568f1e84d709ac7bd846b1b990a36146832902ca0a546d044e98ab2497c4f1431580b601ac09d42b7862a21dc15b8872862b0b0c15c88da858f0c5416384e88b3b17bc89d85c908fd166e40b881e8b332b544a785ea8b27123424c88608a6b18dc29a450189fe14042c7c67b2581101e2d284068af703c493e4553a0c2154a0bcc41502f1154e1db8c3701cd14f61bc8cca893f30a445e89a8832341640c8439f91fe26ec184849c81930e7c65e8f37198a03241bc8cb70a7a31ac00f89230e921b7c64c872d179a2b2c64783e51572113c65f40c98192330424f800908fa113465f449f8192119466040c9893e32dc65c8f37198a0e7c65e83bb07a632ec63580c90416321224fc39f06ba0e321cfc383196e14f4635801f0aa60f2c1da8cc51976149c03285670836248c61787cd0e820574322874b073e127c27245538aa615ae79b8cc48aa70e0c29e85810aa515561bc87fa8aa714cc1f0453d996e28242794533876632dc1da8461198114562aa83488a1f08cc31844e1820242a400444df8ac20b5c44f44b39eea2f8c71044a9831e0c7a0c3c48b030d11f68db80311f9d11ce1a08158883b439485081008753191425943098612154a1b2c10113d200221b1c31321190d3e0188652866f07948d043358216039a0a7c6b3029d01a603483651d4504de0188136864f00c40ec90af13890c6e19a8570800b00141fe837485f70efc1e483fe852f0b0c2f280f10952463213fc0312011096e2fc85d68403414c47941ed9252096c42341db8c661ab4813419fa2fe0c9a0c8d1c70141061e25f805b05f2269c4e3410f92c224442448906818341dc112836280c315b439e404f80c234fc1098c731a4e4adc35080c1023a0b6c0c380b7009e166c43640c1a56e1a840308d3f042631cc693810f1ab602dc40e8121091a125c24c8cfd10be21a443691b71201018669382b5018231cc1048d09070a2ce41bd805f21da35ac6a9819102b208cc6888569048611f4912806108ea11dc71188531ac21bac82191171e560c7a0c8c28f050633f486c8d30818303040c3cd5b021f0f146b28463089a11946b68d6107ae33f2060c2b5008608646938409016e031c876817d108207ec1008125103a04ec8259023018228840878925115e16820bec2b905760adc40e886d1106213a0bdc0db01fa00c407f4179852e3fba0a9c31b1b3d0546332905913ca053e7f886268283416c825827e827b00c429e41318ad2473c0f987a88257083c44540f782ee25fa062c185030e05e40ed806a811f00447d940819a8615ac663406f8af600c607b813d025602040be91c500de04c401881d9018a08fc26f839c810304f416d81770be6023c040806f05aa04c40ec805b0282024c103823f032214cc0a883770c69023e20e808180de04f40ec808f1f8a024c0c883df040e05440a7823e80df04f428a817b026200c40ec808100de3eb40028412810304f416d81770be6081c0c482cf030a054c11d805b01ee14543e782d5026200c40748f2b023a0f7c1f082330d420ddc2d0815d010207b40cf82a788c6328a0cfc72b033d07b617a8d511a1a1c9468e8d1503da15a432385c11a4e0d3c2908336833f005c71c82a7009902066958ca91c863acc031801701020a9c8fe413d833e017c01881d9027a0e441c9809307660f1427082331f75067e02f81d92062017c018859d043203dc86485ad15f100c6018805585aa30c2018c05f01ee076402d819f05f6416c018844500d601541d4444587060de457543a9874a10541ee42fb80be04ac10782fa833f0854222855f08e60e0c2b081770be6017c2ce80f703b2416c0189031033e06241d4419f9e5605dc35d81d90126416c0cf85f30dce136428780cb1015111602f80f703b2163a1d4c7dd088a0ea440d447380be03dc0ec84730b1f085482d858f006111ce2b0855f042a05dc2f98f2b00b61684000823108e50bee07b80a5135e0bea2c7c20b05d5161e16d8c0e838b1a9c0e244eb9fc613aa276c05f09d9109620a84248af3005c8d641198232459218dc4ad063515b630088c08ab3037c4f14271802209c2101c2cf0405152e242851c8a830b5c2a045498d16300a299cfbb1041120630e84808a471a2c89b4367802e0d9a093c2c3024d14560978514807b078c01e813c8a170b6c2f944fb8d06063489744f388d20022043c0871d92113c75144efa5b221b2065c0cb229913b62b0839489d7274408044e991020b0c47a44d582ee0402267cac322ae26420e0c12b025e0702211d2110846419a261c10102ee2792260c5130bf63142211c559098510362e48afe87ab119c73e439d93260e4219ec69f067a49a2171c62f04d20bfc17140c587a203120acc05d00aa052205fc39b017d05261c3814900ba01ac0ac8d49070a3d6c1bd805f21da3a6408080fd236e02d479580d709022b6c40e415984260dec0ac8f0d1e9e184c1048e1d0aa21e7c35f8fd3203615c437884751ec60a842238eec82b30dec0ac852d0a5e082470a4159870e0e142da814904260dec02f8209020236948db839d05663cac0ac8852873b147c52586250a92) (q (ReplayFast.packedGroup 6 0x10c1c983d3077607040408f510c9206147c541c1808619146a286491abe061610a818481030d84021839307760f4c322821501020616105851b0be5020610a8065002e010c1b08081030a2a82040cf070c9202020c2c6d10db62034000412b9abe04ac7c5416b9a8a3d44095c211000104a64aa845a809f011c094804e806700cc01f8392825306140b5860b025204ac2f7847d24a104ae23e912506f2070a094c185006224940b5860b01fe03640948379025607040e1c20709f907062f9819f8cba1312095d0c900623ff489083fd03821522094c185006203fc06c812b0252082c1c9412b830a00c449280ff01b2035c7fe816b0c1606a40cf85f30bde44ec32b865d0b8a131412883f70ade04ac2a4419f833e0e1c107904a833f0e4c10684fc830b05ac305818520b217cc2f7810123ea46dc6d28c5524a235620c2c16b040e13f41bc838701fa04040e1818482d7081c0b54185811e15d425f416b847602240b5819f020206140c480fd01ba0ee20e1c1891561067e044823b02d600c4825805b08fa03fc1d689dd01ae0794119820b21da12041c980011efe16820c2c28b20b217cc2f7807b08fa31542e29251097e43cc018904b20b6043c4ee90e3128e274c794416b981e0a2c23e820b0726419c0b58abd218a4324119878d15f105ae23e81010f96130c07e84cf1b4a06141ef834b07f60ec2029d0331321013e023819f00a6022411d8233047211f400081c302d6338c0278f9d1cb6272403187050dba20320b5c001011205ac0988fa119ca08744cf8d5c82d7397c687816b1925070e71584511c49067e02981c30112067c6448e271c1a08ec1198239001637b40008d070ad2018c8e791271019067e029808907262c3c0e181f5033e3bdc76f8f37001608cc00081311c8907d623e8f271f263cdc0058233000204c472c419f86f60d4c06a8053047608cc11c819f0002002c0fa852f02622fa46878c930f4a005c0588025239107d6671804f086a396a0e1c2b5033d06e60188924833f022410c4053842a067c029855f006211f42b08387124a412c85b89dd01963c9c2268f2880a700c423e8561070e249482c904b216e27740298f2708a23cba0cfc2150472157c3e5847d000243ac1c38233033e155428d83791872249c3c38c3124f1067e87580010abe146c2498a4f097d05b61f2900a812333945d88cce808f024402382151e29011e000825d01220e0466d8f371ef2082c7108025085e3cfc09282390466353c81f8e57016227248378046812343d40cf8d4f01223ddc0b68f770a3e070a0b6c241000205b478a81b9047608cc7bc8e5714ee07d40588e210412336a0dcc3431e29067e7bb80911e6e0bbc7bc851f048205b6109820719b619c4710409180023cdc7bc8f77012205b4198819f05aa084c10382d719b638840dc8e57046a353c058881d10da126c11986ce8373097c0f9870c833f000478a81b9060a336c058819f1a9d0d0e2178f3e860b3c54104838f1406200c1a283430b1e452a0dcd0431862260478a809110de20ac434842f23223cfc185884682db00047bb809103723cfc11c82331a9e395c0b68f15071e336c058884f05860b1496284ed133505b6109820719b605b471041b980023ddc79b8f790a3e10bc78a8213040e336c71081b91b9a006422582351cae07cc2b482430f5224b418285848897336c7bb8f790a3e353c05888de8373336c0008f77012201ac0dc8d4f207e3dec0588ba0885f0a441478f7b0372373212ed0ed085e000412e8091071a017c9628833082e3732217c38d085e084c78a442f871a0e3c95f82b5071a200c1a28343229619ec0d392b0871f0004104823b042e08e41198e211ef23ddc6a781f51cad0976120825d1e6e3de410a8213040e3ddc66d87b71c410bbe78a819f812208e4035819f1e7d097678a917f04823dcc00082ef0416085c71082eb19b600948cc86fd0df61b4c381871104ba08d44ef82530f92095425981b111d509760008d4f207e02c402382c304b90bbe7b982411eee14b41c782091c4246647e9879f17d2070e79b8f78833f0a3c6e6416d816225a2044c38704260224312837b0ade070c0cf837b070e15bc8768209042602243128f3705de05b411c914722960b04225810d0ac9067e1bd83870ade43b410980890c4a138447c90de82db0dec1c3856f21da082410980890c4a3cdc02e82ef02b208fc0b68093077e21340cf8151095a4ae48ae839e85df0224109823302b20dec1778153095a04341db42ef86f60e1c10980890c4a017c0e1c10101fa23e404784be82db45d486c808c82a30d040b681e68113017c876808906f6084c1c384712202214a044c089222e23e409f8213070e430422985f109fe054482f40898466056402b8089027e23e488b8341120a070c35b408980ae08cc0ac838706f6084c238880320ce022448282ef1342258a177c34102ae0bba044c21306f60e1c2388209011208cc4018c4b02b23cdc2da842f056608ac94444718b3a12fa166c9e3059a2b9a177c45311220bba108c51f0421114e18f8472882f04740808da525a2125c4ca86b103be105c0564281823a4b4c360925a84f30a0462b827883db07b44b243b78012114c2358f32856303c423841f184462c9a029c55f01950036006800f00a6412c1db41619406289c501880320aa) (ReplayFast.packedGroup 6 0x4ae66a80b10042149c1da88e11ea5019e010806700420f1c060c4611e8902de4068e988093012459c8f6c809301241048e1b00ba01ac6a481591e8a00841bf805f12463d349158741005a14c47758fd317e5019e1e58f6680933a641f4803104121a840ac8f4500ba01241eb844f1ec1012615a86251496266c060888c804343d4024815919aa3d6c0338d4901660174010812b016e04ec40e40b780420abc05b412b816e01240ac8cd500423c2c08f82af035502de024815919aa3d6c0338d49016601740108f0b016e047408f9173035603f40bd80d7115e0af206ad0bd208d02de024815919aa3d6c0338d49016601740108f0b103a213c162886d00b64022033c05d1eb601240ac8cd500423c2c03581ab023e3a6405b881d027a4752024c12b1d3216047a2804900ba082470d80671ca208fc121806b0dfe06ac7a983c300e711bc7b340679d3243d42c08049041200847858f5b00ba08d46a483dd0ae602d40398fcd02fa2102024cf5b1e8a149c0108f0b19aa1e843a487151d3202dc13282c30ec5008602e8f371eda01246a4806b0356019c7a28021046a24d47284067809235247ad805d02b2081c8768cd51d3208d470d80b71ca2009412184330fea20e47a6852b13be2a943e488090c0210fa024c05d00ee012410990f5123233543e987d5072a081c23e8e1b1ec20094033844d1ecd019e23e8f61077605ec7a98eeb00ca03540ce40499e6e3db41098cd500ce3d142938bc10e921d143d686df1eda3d6c2c48049061229b2033cf5b0426335405981ab00ee01748768e9904be0eec7a9806501e2019a12fc977032620aa0fdc3b51ea504ae79b8f6c80bb01743c08cd48103008c04040bf825633e423480be825702fc0958d5f07ae113c6ab412b88ce02fe05f8cf91a9e022412f81fb1a7604ec1458c4b00020864063894502550a2e0fd828b1a7507ee6a7808918de097c6ad80bf19f204840fd8f37040e3574683851f0a990a2e6a7808918de097c6ad80bf19f2048415a861302763cdc3e388cc84bf353c0448c6f017e33e40fd82151a7604ec00090eb0ebe2a8436686bf1fa615842af820b1a0e406c8cc84750482124a05fc28b017e34bc0278d450522085412f42918516008c0278f37017e34bc6ae8d451ab6147c1418d3b040e341c8818a2e851b016c080428b9abe11f42288d5684bf0a0c69d41fb8032022463740ad9b4a02b20bcccb907ce32ea096c573100d04ae8549185129207ec419405b84ba097c09581d901fe004410881a500b611f41e08abd1ffa2494096812f03c606a484e811d00d63cdc1ef856124ba15bc2118bd502f217a43ed889102be0d047ac8cd31ed23d9c6a38f090a3e01243d39260825709740ec825f01fe2494097837707060f1c1e483b320ce1304095815f04662b62095c12f0982312c10881a508fa0f040ec8ffd124a431409681e30352427408e851b040a095c5e382330bd21f6c1a0812b19a63d2c7b385a31a8d097e12e812f181d097616d825d04a204ea12ec25d04fe0eb212ed04b04a30e14044421185b615843128c4b078a084401883bb00be15bc8258fd907ae13047fe8abd06e908461e280890275083e0fd80c0808b051402241f598260ca4243828c83870c7c1a081aa838315ec19088c8836b04042bd8008830b2c1c57c416b92461e8463541498ace493c81b412b9ace33ac7c68ed300ca019a094c5fd0731020679b8081042a0522040c1291e0e04ac0ac8ccf01020de47a481250416385c0ac8ccf046a351423e801706363d5a040c5b5046a0202094cf07025604a40ac8ccf024a05ac307905682d7234418a823e825704a4095816b030a3c1c2da925f047e177c8a341859e0e05642da925f046a246406384ee82d704a409581499eba3d6c28f8159199e081c0008e17026200945178e4d0f4a08d43698d45123248c2095c12b042a3c1a095c159199e0494095866f07a60eec6a28f5100ca019c000412b82b20de488b8a09256e24642ce82f8825304a42b08159072624bc0bb81011ffa0b6c84d904b02f214fa094c15914121f1c040d2b7123221ba011c0230c8a013c0238f37010204a42f98023254e011c0278f370102052409486450be2172c2e3815f100604aa0a4cf37010204a47ac83d7089a3d5a094c129036a3d7a048c0dd173e4222040cf5d025204e40058ef905062112011c04f008e0f44011808107a60eec6ae8f8900ca05240488fa082930f447ae839b00163be41418f2c812335740448ce500020874033899f024a38a41038f2c8103011c027809107760e6c322802301020f4c2f885c70be613ac401815f02d604ae32283410062258a048c02301020f4c1dd816b0c9204aa040c3d10102022404840818046151c0408089072502061dd839b0046147c322837b195e33742b38cdd06a207bc66785f10b7a17cc30591e30a5e322410382831979008e1e880810292061401181c106f60de46714185830a0de47a486491f0906160e18f5a8047010c1e88081029219141e9839b077606141c98d5b1dee3e1c0f7835100ca17c41eb851324a23e4c06a819d00460dd41f2857900010616021818482933e741bc8f8281030f4432280811f3a0e1c0a481851f4105267ae821505223cb2040c36107a202040e0809102920e1c0e1c6491f3d07063228089030a264a040c3610c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x94403483e1214617d4854820900121f241e540e18bd20522068c5e9090e08ac07080d10712084c62540d18bd2038432a86610cca1a9c0688455121a22fc4c9834c81a3038411586650aee0342070c22b0caa1a9c14c8479069217f40708415078a3102070c17701c2199402f836484570384332817704560d9608083648457084427640e181c2497411541bb8ace01ca070c4dd09420c0c24e85e90456167c45384a1060612740dd81770bd208ac332849711ca068c0708aa30aee430c45f847e894305dc2f4822b0b3e137443f8497121d12763328802868b226c2448497113108ae332865508f208ac3538344856f21f4244849710f108ae32a86a7053217f43328177056e0bdc181822b093a238a15bc6550d4e0a642fe84790b6219940bb822b11da0adc42a865508f205dc35385b10cca08ac14c85fb0bfa23b415b821106923ff402f88c2893b122426e88e4856f132415b82fd091a225a115c5b1053213d41158ff0892717a4243c59f0a2a0522241c2f706060b0c43a448183520e02136c68b04d910fe848843e8293165c0a44005836200120edcf3703b5032630686f4815f0854064400f801e02ba005cf37001511ce79b92c88053106c01444719e6e3cf2041c1eb010505560aa85f28603017c942426d8cf613ea0dec30104d904d617a8134802300440de446190e212fa22ac4550bdd09260218248855b180c15641e98a2e07a2221c0310275042e02f90cb10aa042c07f43d1856a43b410780cb00be04ec191c05b09d907e619181d703f20f421b2d0a903550c861908364813b0274489427b96ca2ad2126c5fd24b1039e0ff827b0a3a2f1c12681b1036e039c221863f107d10b66798d7b1b2e31e46c68d99085a364a22dd0a90385114e2e390aa8897171c32044358c2e085479b892f08da3df411f821308f210f41128227072218dc86b44338276016c1c8442f84462cba211c7ef140612fa20fc2eb0ada1f2220bc1e305aa017c818441187a608548b6424d849a2f1a0fcc1d303f101065d28040880307b414d82f9033602e2123c8dd122e091c47343fd8e560132095d2b7025503be95b80ee815b4adc05643f7a56e105a0f6d2b703d90fa695b849285034adc1404151a56e05421cfd2b7073d0d9695b836487cf4adc64b4231a56e08c21e8d2b7098d0cbe95b832e86d34adc1b44201a56e08021e5d2b70ecd073695b81cc87834adc57743b1a56e487a14dd2b705350e6e95b85a087334adc24e438fa56e433a1c0d2b70a09079e95b81e686974adc3904159a56e05621a3d2b713750d0e95b88fe86634adc4f4432da56e20ca191d2b70f2102e695b80b886434adc8b94315a56e2632184d2b725890c1695b899485f34adc4cd42efa56e4602172d2b71fed0af695b881c85674adc42342a1a56e20da148d2b705f10a2e95b886884cb4adc4274263a56e20ea12fd2b7103d07ee95b882a83f34adc41441f3a56e21020ced2b710dd05f695b883882db4adc4324045864601120acc5930b35052635787f2825708040f680f50659031e0ac80c1835611a474640bd80da0304664806b078e335a035c0bd0042147c0608cc900d631b403683c50766334c6668567201e1ea43d7874b0dba2854668847d035642d42008adc8183113c234846719a206ac1eb8cd880d701b420f806b035601b41e683c919a611bc66440bd842a32d41058c8700da02f40608cd907ae0df46688ccb0ea60a7c1508fbf19590306036841f017a01ac6368215196a082c6438287195a0e0c1be8f371992332c66b89230a6200b43a086bf1fa615c40fc826319a102f603681ab070611a4664406d817a085405e806d196a082c2af8561018242dc1a391468183032c8ce914a817b008405e8f3719ae326c28f8207190e01b46678a2f0f3e1e943d387a303e61db438a87ad1922299c11a8ccd12320984208824102d902f601080bd19923cdc66b80c1018e263a05ec12b00da32b465a80bd050e336205eccb5004201b465686130aa21e8c3d68a67199a05241eb83bb0179052614281aa82573cdc66b406d82f601b2063c0211992030400f8a0918d9030682487450f5a30243f2406d80da3cdc0d580c1072a1f1c2e585ef120a402415990a8818306ac2358cd880db3cdc66b806d1992263c06085cb17e20e342b185370a3903065ed806d80da335c0d58ccf07a631b420089190776333480183e70a7901b666980c11992326c0958cd1018e0efc66684a10416321c11a806d1921031e85a8193018e24642af882a825706ac10a8cb502560a4c66c412ba38e2704172913c818304ac669408186ba020205eccd3089a334205bc3bb1975024676b8ed90c8e3b42039c5510a3e4b8a02ed227206d01262e4809080430124785821319aa3cdc7b6805d00e63d1449187490dbe02dc02e80bd1ece008403281fa817b0304039c021078a3d9c0398465035501ce74c802107663d4c1e28f6700ba056466a80171e6e3db4058814880bb3524010805d07923d1202ec021079a01cc05e81aa809301240d5805d08d23d12095c46f0355019e03280d3229e285202ec049035600841e284651ecd012602480671eda335402e806b1a92005c0108e99016204ac7b381491ea60ecc2738f44829301740358d490ace40dc0a486df1ec21ec41eb87bb1edd04ae02e806b1a92008409583c51e89) (ReplayFast.packedGroup 6 0x1941a8852f002e00940f586bd019e18342a787a50da61b740268add023a05740b480f91b3103be00b8b671d4903b620184c501cf004c2f840e589e600b2070cb212009035e2f1832902c902de5078c8c810b14bc04240af84663132051c2db0145026e2fb904680c3026c047804908120e541c980fd020236948fa84c301ae018407b83748137023c0578437013502be0478049016d02b60c080ac811f102419183d70bde1714832808e809308540708049081202bc276808e815f012420484ed238e02ba024c04906f2038402d859d011d03861cc856106d1012602480b787320da4833809b23ee46c493d88d909b20dc48ad824c8093102402d808f0222166405b85c92362037439e84d70a6a0e9c024824b072502de02d80afa276141a04dcda50732130c24b848d0056271a047c18705dd02267d781bf2172265c2448495139901de79b804300be00b41ae83dd06fe01dc25f84f300ff023c07e407780be3cdc021802d06ba0f741bf80a70c4a214c838824d09be04a452b81b7044a43346d284d9063e04aa036c6a106ba0ed41ca805f00ee01b447c84e080ef05dc270406d876a0e5402f838b00da214c3128c4b00be0dac26f85fd08922abc60581a7061e02b4196800880db017c86f404783f2110c0e640379a82007469b8bf51a7d00b601b801d005a011c79b8f1c808f39f40238e490412085c70581311e35011e0238235041208dc73e8f1d1a6e02d470582331e0a085c78d852f17d21e943d186dd0d2900b600e80370059012e8489258805b0dfc78882091c1600b420a83891e363cdc78e851f0a5a39f45f481310f3e1e8c72486bf1fa61eb4119857114c21bc48078f1704820a7c789901d201500de128801d809632dc0368cbd225a01b465e804b196e026c05b8009009632dc0368cbd003a32fc22c807e803b01b40258cb700ee007466380af198632f41e28036803b022465d80b7001200742c0806d197a012c65b8525134a02f41e28cc1166605a484b8233191d02de0258cb700da32f4070804b196e01b465e83c5198202dc2b38351141231ac0368cbd009632dc057837702720f5c6618cb901ca32ac65f851f0a5a1b2c0f785c30de503960258cb700da32f41e2847d0766330465f8a151975026e1e48c6a811301b42998cbc80ff0f14660406d80da08cc044406d9e6e3314647856900da102404d8009141231ac64c872d0aba29dc1ef8c850482082c6618bdd24461ebc65c86dd15f200fc03f860902ba176c0b3409b80da33040258cb7013632ec07287af0dba039c1df8c6a81cf05a400e8ae881cb3cdc66280af17ba330a04dc08900da3cdc20483970135022607280ed01120022072cf3701ce01b420483df01ca08d464740e59e6e33140368cc1017a039c65d80af1986147c3268867109640bc65582df197e039492040ed88123cdc03680e714120f7a073c0bd00da33040258cb71e6e331420483bf01ce31aa05bc463198d022605e8295198d01b60258cb7016e012c65b83d318d601b4004801d1e6e33140578cc30a3e1024076406d80da012c65b8089017a1f2c10890588113012c65b80af19860f4c6358f3701123312036c04b196e01b46638a09077603bc05e835508a232fa077ccbb18d6012c65b8f37198a14940448649198630ac1bc817880db01b4004804b196e3cdc6628cc70a4a1024635801d077632ec076c72d184101b602583d3196d012e2b5804b141201b2025c35d009501b61ae84f3196d012e6358cb7003e02bc6618bf10a1a27f201bccc107ae002401b846f196d00de63583d7001205a400e851f006e012c65d8c8f076608cc03680e78e5a276a070c3b31975022628f840901120eec65d843900ca299c65c87a90f5e1ec43d5874b0dba1c543618fe5115a0f94004817b01c228bc64240e1807e150c8649007040a3264396824104c1037e08782fd060642e44b340d18b4a15fa053c0070c4900ee1d7803a8147001c607403b82b6017c0f28f2b066e0dbc24080a3014e27d40f8403999520a5463c4013800e3cdc5218ff50c3d001e2b0817700760a3407083130cae3cdc2fa849301a217a43539009000e0524137846d038a3df41748aa50072039a003d00901c208cc11c865701be3cdc88b85f5000e03440bb86a70c16191407680130ac603bc6cb80731b3103be2498177215103b68048f370856077415a841307261644204840d01da11940e040ed9b0a364c2e1842c81c33cdc2fa849301a205dc35380e1201219b431c90a9251206aa034c399068603b41e0403b8bea124c00380d10d4e00ec0708f37174a19b4833820700d210d411a825481c303440bb86a702020b6c79b90670cd900ee00385e902ee1a9c06f8657007604047fe82db0206431408b904b178d00ee11982390cae198c2fa8493000e03442f4803b031e3df4034c68d00d100ee34585fd1fe2185c2bf821907c600ec1c8400781a217a43538f3701c21a2c3428a3b1efa167c0038c4b236a14ec1c483d8800f034407085e90b3e3df40bb800705ae03bc16d8069829201a2077c5e91efa08340bb80070b3e28ec02180d106f60e1488b8133029200041cc80ef06860f046b88d8d020a049a0a4c281061104ce099825c81c3052410980e082931a9c7fa818c81c3034479b85e918a244ac11c80e102ee017c08080d11e6e17a462885ff0982)) (q (ReplayFast.packedGroup 6 0x641528ebd203a0d4476780d300ce1ee467683c5049102860018251195200640138ed91e6e028400d81211f8e421c75980a51c06081c09d862504be0ddc12440a58a5e00940e7854e814322a410982071952028476c80031e6e006c00c8fc702421532050c91b1c05022e350897a80cb1a84032829a80d3041c6fa406585fe07b2028cd690555009e04986a100ca014411a82391412022c03481ab0152004c01385ef0b92172c0528207151a0282052c6a124be04ac854800f186e0292054c6a100a2241411c8a0900d206ac0458065046a17c42f989ef0b92200c09590a9001e30dc16d80a580be427c56f406980a208e403485f313de200c1a040698d4208e411a8051004e004c0328a0900d2028604c812b00fb1ab426240698d4208e40288235004e01a49444065847208d402880a90026191411e801b141217bc2e485cb00ca0f4c06d80d7078631a417082891b1612dc6c74065941201440548239002617bc2e485c70142172c11a802702ee01f411e8065014a06ac74b84591d29029635088e512160292050c4d7095e0282054c07d00a208d411c80a90182024c27291ff045e0d02060c0a907a608e450480c0815303bc028890500fa08f400d82391412038c04983c9015206ac2328e9681531a8400080a50c9a1f6c1a385a901522a72077c05114120efc1e180e39382028206bc0d71c6d036e7368e7108ba361206bce3d08ba35ea052cd95051239ca013c013004d01f603e86c100a2445c2f9409d8d42451a03eca09047201441e9807d20a2027410a906d218203b410581b30ac21a2c2e5896c813b282411c805107a601f48b69051042608248368217218203b4625888d227601ec156407d80be2824208813a80a3282402887ed14120f4c3f140598d42116a028c6a1046a08e4504809300b202940288803215201f40d581c3001e05441868157041628d41784051814a08e411a809300a2282406d83c9079a1b8404e82ed23ce035c47440db941209ac1df83d3067e37644be40a5941208f411c80510cde0f4c1e6826a80d32004103901680b31a842c38093046a08e411e8a091406016410a820700c609541398151004201a4038c6a1119501a67b88e550262387a031c6a100e10166350805f0472280c04982351412427c3e180590256465c03e40598126014411a82391412095c342827305e2070c1a0806307920f3402c40639ebe0a4c783405181261a8411c806920a2280c40182351412014404c82730f1a0e7a028c6a1047201a48288a031006102411a823d1412036c1cf805100c60bec1b584be80a313941e187c50b520294819805101a2147206dc23900d208f4504866f225e497c0ed8b6b0d5a0f4c5d68215040e0b242888427079e07d2034c6a1047208f450480db0cde05dc00983d300d201c6100833905f101a63508239047a3e5c0bb8409046a28243c6807104aa0c0403440db846a08e45048093011601f406d81ab038612b4186800881b71a843c690a901ea017c61b9179068501f635081e706560802038c2390e25016611e82391412016404e4065900617cc35690d280c728244cc4059847219bc11a8a0916ea2142013d05f0bdd006e00d8ca704a23a94013844f08ce3b341eb8eda80371a8401380590c160194038801b001617cc218913b1d1226045ad80ca8037016400d8ed700c6081c3098e8880e3016400d8ed70c1a3b6a032c17b004d018e00d8e01004e282469480ef1dad0166013805902f639da02cc0591db601c41438e8880b3006c76b80651d4a01c474480591c022c643a186c323763ac401f8027141234a400b8bcb0a1a1d047f685b7043a018c1198e9b050639dc06d81f72485018e0138a091a523904031821f20e6090416f8af9030a490c1f8827c80e301947528027141234a400b801b1dae081c62e8e0080cb009c5048d2900363b5c0328e89040e002c7008edb01ee267a032c02702f639dc032802708fa0ad400d80710be617bc89d8431222e26049288b5b128d01c623e82b5014e312c02d89e50be200a46d28195029e4944633819880cb0a1c76d4049856a12ac00dc0490a8e01941be801b1d610196024806507c6282401340658092009c0328a0907b9019601380f91d4901261bc83831d62000402483d3077634a410e8ebb002e160c03286d700f901261c180271da601248ef88f924f6046a024c6a107060004013811b00e201242318eda80e303741c1837901f60e841d1844500964852013c02700e2085476b407180e204447528ca701c61efc70040e3840e009a038c0271b32044465382150016081c0384027820a009c758837906ee3a2476b86130222329c09d8d99023e038c31280a7120a045a071c111194e366412f846509e20872013c0e31dae044465380271b3229bc36686bf024a406c1058e00824b11d423b8ecd1d1236642238117850a39da071c3611b3204446538e89023e00642a3824523fa475c5af86cd1db61afc8e084a708ea3b342e492131e76264c20980e3096a2294833898882230944082cea508d2366207cc467089e3b6c4d88ecc80373b5c752801b01f23b6c294835f0e921b5455082151d1103e6013801b042a3a240928aa106ae1b3428486bf237e11a423b8d9907ae3b3207bc21d1c0234a407783b31d760f147698547008608640058edb01ee1e7c06440f78a42) (q (ReplayFast.packedGroup 6 0x36c00f8d031a6a1bdc120806481b72f2c62e850d17e2383a036c0270c1602e40ab9067027201b205cce871be633c468b406d989609540368c4b04aa07b482184df068901b60138f3704d202e48218c31029e169c79b806d07c6102406d41579a5a38146788ee08273055c17940c7806a04e4003890480a300d402885cb0345014610980270412014203ac0c703890146155913f00a206bc0db85110a2e08b411a8074818f031c3058139a2e200d2063c027006a084c79b81c500be015c10b824f04be278c09c888d0ab2044c11f922b058e3f240638483247d097e268803484bb079c16181f6849f26042748359059908d61d5851c838b084c02f8209046a027493281c4849b22440ab831e846b085c104805f006a084c4c082c1030605864f2814e82730614107888c81b7036c04a9191027100d602f823502c2085c12682510412084c607824f0f1a1f2420f8513097e106c01a424f843a1fb211ac0271e6e058411f824d04a20c5c02f82090426303c11a82c10f6a2e420b0c24f0466084c0b0424f84660934128805f0426303c8ba821d041e223478f424d80be093401382511e6e08fc3e5928c849b08240bd82510466084c8db8da5181e0abc028888d1015033610380cd1ae104568db81148127024c91d4003841a000c1d485e301050246048805c846b060c11a40618d420182044c6a1011101de3508076848f1a8412341498d420522125c6a108450926350840082571a8409542458d42127a11ec6a107ed07b635081ec84771a841f442378d421f620a8c6a102a108d635084e084631a841f3422f8d4225d2115c6a10a95087e350823081971a84065421d8d420cba108c6a106d1083635090a884031a8410041638d42058a102c6a1079507ee350853883ef1a841e041f58d42148a0f9c6a1076107c6350829a83d71a841cd41e78d420e620efc6a1071d0776350834683b71a8424241cf8d420d0a0e6c6a106590716350894883871a8435241c18d42437a0dfc6a107e503ce35080f281731a8405c41b38d421fba0cec6a1062906663508308831b1a8418241878d424a220c2c6a105f1060e350914a83031a844b9417d8d420bba0bcc6a10b5d05ce35082bc82db1a8415941698d4222720b3c6a112f10596350892c82bb1a8444441558d4226120a3c6a1126504e6350895682671a8446341318d4224da094c6a112dd049e3508950824b1a84145411f8d42099208dc6a103f5045e350889282231a8443f41078d422502082c6a125c103ee35081f281f31a840ce40f78d4205f2077c6a1125103b635089cc81d71a8449e40e38d42235a06dc6a111b9035e350891e81ab1a844ae40c18d42233a05dc6a1133902ae35089ce812b1a844af408f8d42250a041c6a113c1014e350893a80830c9c089401183820022002ca090009002e350816d03f60acc15481f2800b030479b80d5000e0014332865b020203fc03d913b047e03b409782e7049e0042002c0d5000e17bc06a800b05ea030479b8215040e0014020841d07ae144c7fe805324a2001c07481f90176176415a810f053a1c743778171028e3eba005c6a10182035407f8101025e0b9c04a85cb01b20d8c06783d70a263ff4029811d083a176c92885c70a2e16f479b8215040e0014020800704260ad411f92910cda09040558155011e0e44005808301760a44944818281771a842a2890b0916271a041c699000e191445180eb01061f5c06b801701760a4206bc72b07fa1b343688fd30f5a035c75791991bfd035e28f8ac91ff237e2041cd251d6e3b440418dfc80830c640b986ad0b8e0102002c00501ab142c0608100800b001c0608f370202176c0bd80ff09b601ec89d812f05aa0364173911d0c660d8c81d800509524a42069c3d7022903060bb85f30c2e00c48db8115018206248cd80a8818300c407e91b702ee17cc30b81150c36130c4bf80c51e6e08fc00880ed049e0b9c0ef80a98d42214a02ec0271e6e006c7e38ed91a4e329400b80a91b2e01747688169212e38fc11982950041017665280271a4e01741e2863a80bb009c69380171e6e006c7e3805c815332940138d27002e3cdc00d8fc701520f1431d805d8776017475c40a988fa3b2c76c84571da1029676c864900410286052825101421a84654862511524b840608a09049102863508251014a00040508f370036189445492e101822824231845108820eec05480b31a46347c0dd83550c923462060c6a1027641a446640a984a211ac2288c7908fa3282052c0a1078e006c7e383c9078a0ddc0528e8b08c63a12052c0a51a56118c69240a584a202a40528eb308c63ab2054c2a71951029600b824481433a1c76c80a114123bf2050c251194a3a1c3128ed91a4e02841e2863b05ca04ec0bd82871ce9028676c84631da100e600d82f5009245d42928649052a081c67982151ae2365c05282510072028480084a3000202a42c587af07661b747f540a98ace0ecc6c740a580920a5417a9175042a365c1038d711a362d9c6c540a1803601242698039052a081c6798d71200208546cb852f0946000405083c51796362a050c5e30091019e1e2800080931fb400180a1070e32a400c82150416009c8ba8e8b1c0634ac11d8233023e0a140128e4302ca01241d9800104920352024c38719523a2c0248e430ad2380c01281eb1a56) (ReplayFast.packedGroup 6 0x7aa0aed133005d056e563802e82b309d401741478b2a00ba0a2c24103b5050e7e8802e827f090434b413384820732098caa5005d04a68b0802e824f09040df409984820262088c24103650436120819c821309040cc410784820632082c241252103ee120818481f31bb401740f79f6200ba077cbc7005d03b612c802e81d7094c01740e784aa00ba071c24102f1035e0fe802e81ab07fc01740c9844e00ba063c225005d030612b802e812f12e404b403b8076002205fc0e70bdd02e61ef8ac3081e2f5205ad277063d029602080a500b902460208090815738740648f708147122424a8c14813f445c04f89871fc606942f890630f65027e88b905907b6223a04bc31f013e1f6a047d1c7000e2702022c0450001022e503802e8107102416c881080cb04740f190f7008622543cd405388120e4c25f836b008b08440f34043a2ba00bc02181e31106019402f8519204608bc02f902303c6146420b80651106015402981cb00c2025c0228083011602ac04a814504d20aec19240458396023c0b380ed01aa05141718109008a1cba047c08f091e04a2047c19b091e049a030c10501f603e40cd816c80a7017c81182468087014c8ae813301821a7405f804310064614185811123a605a2029d15d0bea010e0998495135100be01780530dca051a01dc12100a100be01781650076010c029c02f02c9010e401813f01d500ee1858146805f00bc047911701d600ec0ae84950146041a01dc02f011e445c0a1402f805e057401d8499020d00ee021803b21b6038a021c02f0286057201dc307005e0a5c0ae402f8076035c322802f01722884075402f8076035c2ff82cf0c8a0b4c075804304e200bc889403b853e017c0308107057e191405c80eb1e56038c0cb87370f3a1ce4391829f0bc2031c3fc80530c86056c01d813122be099c28782f2805f00bc795804301d501862b082db08662be403a4043811e02e40a381c301de05640eb80f702ca038c8c884cb081204340308043016a04c40de84910bb2161c0ae4159817209fc24b815c828f051c0ae8883028e056405c80ef028e057487b8699221201540ac893f054223540e391d282b3445c5eb88870bea04fa0a3d15d0287125c075413f892a041a05cc08f0172125413140b9820e04fc05c848f00be0d3c098413f8936057205cc0e3017204fc0b2818b00c2043209fc1070936057420b848f026102e626581d50d3a02e4083849b0bc20574501830b01de464405a81bc817305943228231030a13e41629235035a06cc029840901720432021c043074a012e1b581e9009504362058146817f07540e88172816717cc3f6406181ee074c24b81a30912057402984250261011e4b18f40807b01043f6401d8ac2412c221813b003a07941d6401d881201041c6801d06d600f429b8f37088604ec05f905904720f7423883f9063218cc32f8afb0196082c1198595036613da00ec40900820e3429b8f37027603a422182f5023a007201ec04108120e3429b8f37027603a4825844305ea0474030801d807a087c0fb817d039e011c00e833b0e761bbc05984b9017f08e41f140b382e205d40a180b3002e1c5a030c3a3080d01062b0821506f20e0c1c38041027e30c405f84bf15ca009c0c1806081a7034c25f40bfa09621540f183ac80831584020821506f20e0c1c380bf10aa11f4892810d02b20a4411c872c82b30e1c1c18215017e2154086804106ba013c825856106f2087c06584050d164b6a086c4430bb642b205fc561013a010411c8215017e15842ad804106f20e0c1c3814f046611f43e5820b021a2b9428084be821b1e642d58b41021a3a142268e82821b092488b81c0817f08542b08387041e22340208379070608e4030c14f0e5a01fc0ac40418ac20104013821507060e1c08691171302018418e83210e5a24643518303058d018608680271e6e01042ad8633042a0e1c105826d1302445c01a8379070611f40bd810101fe057c08e8229038a145c2eb827700c20f4405f8f211c1a00747938017063507161c38215041601040868101209605ec1bc847d038a445c2f78fd1049602320efc4511d150436020820b042a0de41c183870be60434157847d02f604042ed8fb7011a42b482590b702a240a406581df1e1d043610a820b0be601041bc831d02a645d43cb810d0426295411d421382a215f2020c21506f20e0c1c38041088623e42f9821302a61e5c25f421380fe12fa104c60324350716892807e835f046c0b680f921f6047a0d1cb450e761ccc3778307099a18b419e927308be0b2a0abc13b20d205cc43d87df050a39ca0a7c01d001204843968172825b11f41dd910e80470d74011808101160bdc05d40e5847a066206dc4950209034e16487b4818f041c04780ef0336035a05cc3a106d64b541ff843b147501de198855680eb007c10c406d844600d2032c30b1405015e23e84b080a3007c00e4043884206dc852402595e600942524035804e08fa016c2331c65007e0218035042601d400f805f01ca44ec08085f3032a034c87284be803f00d400380c700a2010c1098075005a0944104821700be015c833806d04661adc01a8251042601d4021802d00a2031c0038209042e017c02b806d0466200c79b80270c1602e46258f39003e0084032834122c20c3c12c812d21b605fc1da8076803f)))) (q (q (ReplayFast.packedGroup 6 0x2c04e800b056a2152010c00b056a06fc065400b801600840d6802d1e6e002c8db8da5004a00d4064802b04890096012800b005a040408985f3236e1f2c4058025001600b408081130be646dc00f8f2b097e014c03f8377077100b6012802100160024099800b004a002410681130be600b40a9815b076d00b60128233001600840138051007605cc4d480b100ea06fc007827b01aa045c2ac8d2d04d205a42258138804b008400582dd040e0094002817b1b4a039410480c902b900960058021005a052404c819d004a17ca016c00b00420b74103802d032e03840228f2b097d01161068187035500b61198159029241640ce4021801600840168101236e044c74185f303bd00b679b8021004e006c743851f003e002c0228e7d02d61d143d68ea70be617bc32285cb14ba00b45564045801202842f9817704190086005802105ba007c1038045236e47d4902925707224014303873e808b002c16e804f222e01142f785c91f0101160278177004e002c0108f3700363f1c1068044809f008405940459a36007c63c8d9719e6362c0668922806f178c51f40218016008488b82dd097e11847f980448043002c16e8207004204048db8f2b1f01008600f85f3004e3cdc00d800b0072005c7958021014a064c035806680430c4407084be802f17cc001400b9e6e007c013800b00a2005c027911702ee008407f904b01ba0594077925105221cb40588d3f1a8234f45fc8d3906ee00da027c0170016007c0138021006205ec07f905b2096042c06e816501de04d406d9251234e0a4200bc00b00a2007c013811d1a2e005c0108031209605ec2ed8ffd01fe0eb473480cf01ba07940f78e8306a6013c03d84db021e0a4446180790e5a0ddc2d99154809f3a2c05083d480432154005c207059e007c013800b00420764018817721a243f40e1818c8043002c00f80270042015c92b804f00ba445c0dc80ff01b24234036405d809e00140748207059e007c01381510102246408d806100ba065a027c35d000a03a400f802705ea08cc027815d031603ec037805d81f6059c0e2869b053a1c6c39c926d0976047a02bc0210016081c02e805700c605440be818b05fa06f431c817b02bd018e00280ff01ba3d0202bcf3700ba00d401080050016081c1bb83c508f619bc0d881510cde0ecc02b841b0fb601c47b5405d80420014074800b003e0bd4119815d031603ec02e839106c2018c037d117092a041a031c0fb0812059c0e2869b053a1c7438d878f0eca1ce459e83ef24da041c20c815480bb03a41bb847d224a01740c5840902ce071414e871d0f1e2cf420d81068043002c103801f1e6e43a4830802100de01cc031808922e20d8c0954089a22e009c00f819700db061c48c806c80e7081c00f802702a206ac48c80f5023501be00f906121d2002c10380728043007c874800b040e009c79b806f0722022401a841b015617cc0108099022242fc1b9860502ea0f84012d11d08790086005806f003e081c0448027023a065c0c38019817a00840d58019004a34143c58e1281573cdc60c815100c73e5c03180ec8113007c83090e900e708cc075809900c6067c05a406f803e43a40058207023a0ddc037841b00e6023c892811101de06342e5855280e73cdc0268151073a19ba026c0bd004206ac5be8019143a013436a87a717d202aa037c377003e4184874800b040e08cc0758063011e02d4892805da22e0442005c01f004e002c0ec8031026e01bc87e90e9046605341da83bb24ad002e79b801b040e0b3c00f80270112001409780df24ae00042b780ff02f603640058035014a086c02e806b00e60d8c0c34073984a1254455406b80d634646fa83671d3901760bd801f222e163433c815f068224640d7400b81b20eb40bd847d1e6e009c002801b003e08cc0ae81cd07f60db43f491d915b20c7c322911700ba01cc0fc80e3206a002a06fcf37011204bc103801f023a037c0928221082a07340bec197030d049600f82070112001406f812f046605741d683f50399037e09780051e6e0ddc1e280df006a19bc23d81b1082a106c1d9805702f607343ed81351d2d037e002812f0466057420a81cc8113007c83080df011e17cc88b913b2026141c044810e81bf3cdc01380df24ae006c00f80490072038c3f185e50776017403987e9037608cc74840e38bc2183402e40df803e41848748207023a3cdc071839108361fb42f9913b0bde06548b885c920ca0d8c19a812501be0882092c5f3004e3cdc17a82330cba04944b8817c824b007c09240e3804e0ddc20d81cf03a2023c89285f3078a01ec89d8195082a038c0c784d3021d07461e287e2839f0ddc00f90e9040e3cdc07580ed073a08cc5d285f30fc5049607582330441036e11988910d0a0302036c0db024900be036802e8087090402141cd84820e02072c24101c90526120814880c7090403140ad848202b20e5c42f005d071e20f802e838b090411841c384820922095c241025506fe107802e837b09040f641b3848208ea0d6c241046d068e120822a833b090410e419b9efa00ba061c0c3005d0666174802e832f0c34017400f801e00ba09ac135005d0636175802e8317090410041638482058a0c2c241040905f612081fa82f32a3401741758482204a0b8c24103e905b612081f282cf09040f841658482) (ReplayFast.packedGroup 6 0x3c12006c01b1cfa37cc2938c34800f000c0028561000e0034008800f002722340b681be801f1e640018233041600142b08013038206cc88b87b503860c4400740138006158407580e7028e071c0d4867d20b2140c25f401180060034119820b000a158482580eb0022058c0a087b502210046001820b04660034002904b01d6416c2218561001e445c0b2400f816a071472582431c2100360018561008200348e39059010d003600180050ac20104006809d05450036013800700060014105804104663cdc00d8561023a0074000837d001a003c06590e7216e0a941d589f4801f014473e872b0341001e00880070466000c00285610416010400981c70252003c25f841b10c5004e084816d007500460028854800f000c2b08041032200f2002c2150007000c003800500624614568867b022a369488391f51ab1001e00f8003000e0014005c0650201001e00183bd0009000e00280071862007c00380750006001c002898102c2001c00184e30009000e003800500ca260400592490005002e00380051302002c0218011039203c4158800905720252008c005000e01944c080028017001c119800500ca410c07c80d70a82060c00481b5092a28fa003c005001601548839185062e007c013816f1d42001c42b400b800a3cdc005801305ae02640088207002a01f42f94015a0a20b5c16a80150d5a19a430284be802b0b5c16a80028027002c00282d505ae004c8288027002a44ec0ca85f300f602fc356904d034617240d38789097d005679b8049007200dc0d5400b9e6e001400f8013006a414440180c705aa081c00a904d011606940d381a908e6002c0cd4015800a004c16a8803002d004e002801186320b5416b801680172eec00a8007823212fa002c00b00420044003800500ea029c3128629236e03f44bf8c57003e230a002c007002200840058f37000a187c8db80fd23ea04046d2817b18ae0364062801f040e495c1c88013082a1cfc05685110209004e08080050c3e05ec1f691b709aa057409882330c42011a003c00b003200840098007026604240048185126200ca003c01f002601d400580d70046001c4bf89e50022312c1c888c3087e03da011c00b0026189200cc0130016008c008800713ca24144bf801f00ea0e446258629118610fc09f819880270044010800b004a007c01382070026186c003890513ca17c492b83910b92100c093819702f208cc8b6801901e2258c0d540138016009410380210025006645080188027009c91e80450466004c02e804e804b0044010800b0c16007c011861b000e24144f285f107220e542e48403024e081c0e58179083608cc4b1882c80471fb4008c00b0022008c312847d004203f4625802918ae02a2011c01108fa00840058f37000a187c01284d501fa47d40808da502f6039462b80c504b60fb40168fe3003e081c0ae8393025202e411984b9025a008c0ee81e703ee17940c08ba2805b0044002800b08fa187c0bd825b0042040401280e5040e0f140ae8143046605fa012c0110016001430f847d00423cdc00d802709aa03f48fa81011b4a05ec62b825b07da00940008fe3003e081c1c980b9031202944b1806a804b0044002800b08fa187c0bd825b0042040479b801b1f8e182c1c28377040e264c77484150122147404285630262153c05687a307d62a2a008c021004a01d400580a70c4a419c0478011005a24142f885f9003e009c1ad804b0776264c1e2803f029e014c887833309ca02ec4d080f2809705245ba80c300b100b6008800b004a189404780a700422414556801f004e048c02d81730002014c14780828023002c01286251896419c053802100ea004448285f10bf20d6c01681090067125c083402d8466035c07b80c1049a052c0db8bba8023002c01286251896008403a8029003e009c1198011005a053c0198001203e097486e804b015100b6625862500520ddc88080a880230084012800b0c4a029c482801f20d205cc0138c4b0052023c0168097015e10241e28157002100961038027003e008400580250026015c0268905009e064c04989a1078a258c029c1ab1232014a027c20d02a206aa026c057001600940098207004e007c010923d009a013c02ecea101da04241588166809b015c0128207004e007c1bb83c50326013202bc00b004a004c1038027003e008479b80570c2e023c02d805d01261944054405d805a0d2c03b405b86ee0f1420d81e10326134c15b4057803600e402480a5035601a405e404f82a206ac48c8330809b002c0098f3702a206ac05e8121009900961038021001608cc01280450c36185c003808f120a2794229829902f205c4084848d0219011691e80e702120ac424b8167222e041a012c233040e002c01080250c36185c003808f120a17c44f28453053205e40a28171082a027c05440259e6e006c1198207004e007c005802105a23f1c0e88001004a011402790db062209e4054405381e205ca027c02d06610116000801b1af631e404d8cf2805b00041068082804b006c7558b871be2128c29780b68043002c010805b004a189400f83d70866040c55e9140804b0b6c0054021a012002e005809d0042002c012816314420592012c00b056a017c01280311e6e05ec7fe80cb04062d5480390f322761a0c050808d18823f0411980d0804b)) (q (ReplayFast.packedGroup 3 0x3600185610022027400680078012004407280030ac2082c0138f37000e00d400880410262063409484290ada12fc20d8920801b00140018041054500260088003000a158410580130ab60024446913b0559002679b8003000a001c00880270026082c0208051001200ec0068173001e04240588289037e00bc5738d2c8027000c0028561002200f4009801580823c7a008c003000a1584008820b002a42dc0654015800a05ec09d4011800600140038f370ac2082c09e811d00820144825800d001e054488b8011238e059488b80030ac23cdc0178131031a239401580a28023445c7cb816501d9003e786870f0342) (q (ReplayFast.packedGroup 2 0x1c00080051862002a003c001000600142b0800700ca060c00280012086000c2b0820b01a5001e00280150005000600f8003000a158400880090416156c0068001111a130c1564001800600142b0800d238e082c0138f37000e0144020801b1cfa345c6f98e830a4e12f40b580010e820df435f85711cfd) (ReplayFast.packedGroup 0 0x7c0038003000a15842718000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33100 : (runProg 6 (evenMask 217) (s33100,get4 s33100 0) p33100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h56 h82 h84 h86 h88 h90 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z5988,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2025,Z6599,Z2025,Z2025⟩,⟨(R u127 Z3056 127),(R Z7318 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4919,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),Z6095,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2237 u108 108),Z6746,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3252 127),(R Z7505 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),Z5178,(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R Z2502 u108 108),Z6900,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3519,Z7631,Z3519,Z3519⟩⟩,⟨⟨Z709,Z5727,Z709,Z709⟩,⟨(R u100 Z1854 100),Z6447,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,Z7080,Z2753,Z2753⟩,⟨Z3739,Z7765,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z6016,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z2070 102),Z6628,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3119,Z7355,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),Z5001,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z6127,Z1343,Z1343⟩,⟨Z2300,(R Z6800 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R Z7525 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u44 Z580 44),Z5441,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6344,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6952 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3574,Z7653,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z737 15),Z5823,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1899 102),Z6494,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),Z7097,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3794,Z7832,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R Z4835 u56 56),Z139,Z139⟩,⟨Z1129,Z6042,Z1129,Z1129⟩,⟨Z2128,Z6664,Z2128,Z2128⟩,⟨(R u127 Z3165 127),(R Z7409 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z394,Z5047,Z394,Z394⟩,⟨Z1404,Z6159,Z1404,Z1404⟩,⟨(R u42 Z2354 42),Z6825,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3319,(R Z7548 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z5506 u56 56),Z618,Z618⟩,⟨Z1644,(R Z6372 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z6980,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,Z7691,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z757 79),(R Z5854 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1958 102),Z6536,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2921 49),Z7120,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4892,Z194,Z194⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z6068,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6708,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3220,Z7477,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z449 65),Z5127,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6255,Z1452,Z1452⟩,⟨Z2390,Z6865,Z2390,Z2390⟩,⟨Z3395,Z7575,Z3395,Z3395⟩⟩,⟨⟨Z679,Z5657,Z679,Z679⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7024,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3670,Z7720,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z789 79),(R Z5872 u56 56),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1975 102),Z6564,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2978 26),Z7162,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4720,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5994,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2030,Z6604,Z2030,Z2030⟩,⟨(R u127 Z3063 127),Z7332,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4963 u56 56),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1294 26),Z6100,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6772,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3256 127),(R Z7510 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5183,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1519 26),Z6306,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2509 49),Z6929,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,Z7639,Z3536,Z3536⟩⟩,⟨⟨Z716,Z5738,Z716,Z716⟩,⟨(R u100 Z1863 100),Z6454,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7084 u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3759,Z7801,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),Z6021,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2084 42),Z6640,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3123 u108 108),Z7381,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z5010,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z6132,Z1364,Z1364⟩,⟨Z2319,(R Z6805 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3292 127),(R Z7532 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z593,(R Z5451 u56 56),Z593,Z593⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6957 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),Z5827,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z6507,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z7106,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3810,Z7851,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4847,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1153,Z6050,Z1153,Z1153⟩,⟨(R Z2134 u106 106),Z6672,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3195,Z7424,Z3195,Z3195⟩⟩,⟨⟨(R Z403 u88 88),Z5052,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u84 Z1425 84),Z6166,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u42 Z2361 42),Z6829,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3325,(R Z7553 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z634 15),(R Z5605 u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R Z6380 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6989,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3641,Z7698,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z761 15),Z5858,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1963 102),Z6543,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2946 113),Z7126,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4898 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),Z6074,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6713,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3225,(R Z7489 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z459,Z5136,Z459,Z459⟩,⟨Z1483,Z6266,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,Z7584,Z3451,Z3451⟩⟩,⟨⟨Z689,Z5662,Z689,Z689⟩,⟨(R Z1789 u36 36),Z6411,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3690,Z7728,Z3690,Z3690⟩⟩,⟨⟨Z810,Z5956,Z810,Z810⟩,⟨Z1989,Z6570,Z1989,Z1989⟩,⟨Z2992,Z7171,Z2992,Z2992⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),Z5999,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6618,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z3089,Z7342,Z3089,Z3089⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4987,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1301 26),(R Z6114 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2249 44),Z6782,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3260 127),(R Z7514 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5188,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),Z6314,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6943,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,Z7643,Z3547,Z3547⟩⟩,⟨⟨Z721,Z5743,Z721,Z721⟩,⟨(R (R u100 Z1868 100) u108 108),Z6464,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7088 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3763,Z7819,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4802,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),Z6026,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2090 42),Z6646,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3140 63),Z7397,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,Z5032,Z365,Z365⟩,⟨Z1392,Z6140,Z1392,Z1392⟩,⟨Z2343,Z6816,Z2343,Z2343⟩,⟨(R u127 Z3296 127),(R Z7537 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z605,Z5463,Z605,Z605⟩,⟨Z1606,(R Z6358 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6968,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),Z5831,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z6520,Z1923,Z1923⟩,⟨Z2906,Z7110,Z2906,Z2906⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4857,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1174,Z6058,Z1174,Z1174⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6696,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3200,Z7441,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),Z5056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1429 84),(R Z6238 u88 88),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u102 Z2376 102),Z6833,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3353,(R Z7561 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),(R Z5640 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6392 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),Z7002,(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3647,Z7705,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z765 15),(R Z5863 u56 56),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1967 102),Z6548,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2955 113),Z7133,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4903,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z6079,Z1273,Z1273⟩,⟨(R u42 Z2155 42),Z6727,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3229,(R Z7495 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z5144,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1497,Z6282,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6883,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7590,Z3458,Z3458⟩⟩,⟨⟨Z694,Z5698,Z694,Z694⟩,⟨(R u100 Z1799 100),Z6428,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R Z7054 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,Z7732,Z3697,Z3697⟩⟩,⟨⟨Z917,Z5970,Z917,Z917⟩,⟨Z2004,Z6580,Z2004,Z2004⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z7307 u88 88),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z6004,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u100 Z2061 100),Z6623,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3108,Z7349,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z309 15),Z4996,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6122,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6794 u88 88),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3264,(R Z7519 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z5192,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1541 86),Z6328,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),(R Z6948 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3564,Z7648,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z730 15),Z5749,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6486,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7093 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3769,Z7828,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4810 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6031,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2109,Z6652,Z2109,Z2109⟩,⟨(R u127 Z3154 127),(R Z7403 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z375,Z5042,Z375,Z375⟩,⟨(R u26 Z1397 26),Z6148,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R Z7543 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z614 u108 108),Z5499,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1627,(R Z6364 u88 88),Z1627,Z1627⟩,⟨(R u113 Z2624 113),Z6973,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7685,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R Z5835 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1954 102),Z6530,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2910 u88 88),Z7115,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4880 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1180 u88 88),Z6063,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2143 42),Z6702,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3214,Z7468,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),Z5100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,Z6246,Z1439,Z1439⟩,⟨(R u102 Z2383 102),Z6838,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3373,(R Z7565 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z659 79),Z5648,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6399 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),Z7018,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3663,Z7714,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z785 79),(R Z5867 u56 56),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1971 102),Z6559,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2965,Z7152,Z2965,Z2965⟩,Z4044⟩⟩,⟨⟨⟨Z249,Z4915,Z249,Z249⟩,⟨(R (R Z1282 u81 81) u90 90),Z6090,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2203,(R Z6734 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3248 127),(R Z7500 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z5166,(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨Z1503,Z6290,Z1503,Z1503⟩,⟨Z2454,Z6894,Z2454,Z2454⟩,⟨Z3500,Z7616,Z3500,Z3500⟩⟩,⟨⟨Z702,(R Z5705 u56 56),Z702,Z702⟩,⟨(R u100 Z1847 100),Z6440,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3725,Z7752,Z3725,Z3725⟩⟩,⟨⟨(R Z941 u20 20),Z5980,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2015,Z6592,Z2015,Z2015⟩,⟨(R u127 Z3045 127),(R Z7312 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z5990,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2027,Z6600,Z2027,Z2027⟩,⟨(R u127 Z3057 127),(R Z7319 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4920,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),Z6096,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2238 u108 108),Z6747,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7506 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z5179,Z512,Z512⟩,⟨(R u26 Z1512 26),Z6300,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2503 u108 108),Z6920,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3521,Z7632,Z3521,Z3521⟩⟩,⟨⟨Z710,Z5728,Z710,Z710⟩,⟨(R u100 Z1856 100),Z6448,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7081,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3746,Z7780,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,Z4753,Z88,Z88⟩,⟨(R u86 Z1051 86),Z6018,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z2071 102),Z6631,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3120 u108 108),Z7368,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z5006,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,Z6128,Z1349,Z1349⟩,⟨Z2312,(R Z6802 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3271 63),(R Z7527 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z581 44),Z5443,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6346,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6953 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,Z7659,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),Z5824,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),Z6496,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),Z7100,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3795,Z7839,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,Z4836,Z141,Z141⟩,⟨Z1130,Z6044,Z1130,Z1130⟩,⟨(R Z2130 u106 106),Z6668,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7410 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5049,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1406 26),Z6160,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u42 Z2355 42),Z6826,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3320,(R Z7549 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z620 15),(R Z5507 u56 56),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1653 u88 88),(R Z6374 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6981,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,Z7693,Z3633,Z3633⟩⟩,⟨⟨Z758,Z5855,Z758,Z758⟩,⟨(R u102 Z1959 102),Z6538,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),Z7121,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4894,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6070,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6710,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3221,Z7484,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z450 65),Z5132,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6256,Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6866,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3397,Z7577,Z3397,Z3397⟩⟩,⟨⟨Z682,Z5659,Z682,Z682⟩,⟨(R Z1786 u36 36),Z6407,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z7025,Z2700,Z2700⟩,⟨Z3680,Z7721,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z790 79),Z5878,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1976 102),Z6566,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7168,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4724 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5995,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2039,Z6608,Z2039,Z2039⟩,⟨Z3071,Z7333,Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4964,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1295 26),Z6106,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6777,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3257 127),(R Z7511 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5184 u56 56),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1528 86),Z6308,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2510 49),Z6930,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3543,Z7640,Z3543,Z3543⟩⟩,⟨⟨Z718,Z5739,Z718,Z718⟩,⟨(R (R u100 Z1865 100) u108 108),Z6455,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7085 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3760,Z7802,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4765 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),Z6022,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2086 42),Z6642,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3124,Z7382,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z5011,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z6135,Z1388,Z1388⟩,⟨Z2326,Z6806,Z2326,Z2326⟩,⟨(R u127 Z3293 127),(R Z7533 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z594,Z5452,Z594,Z594⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6352 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6958 u88 88),Z2594,Z2594⟩,⟨Z3591,Z7670,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),Z5828,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1907 102),Z6508,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2850 127),Z7107,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4853,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1154,Z6052,Z1154,Z1154⟩,⟨Z2135,Z6691,Z2135,Z2135⟩,⟨Z3196,Z7433,Z3196,Z3196⟩⟩,⟨⟨(R Z404 u88 88),Z5053,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1426,Z6167,Z1426,Z1426⟩,⟨Z2364,Z6830,Z2364,Z2364⟩,⟨Z3326,(R Z7554 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z645 79),Z5606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),(R Z6386 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2669 u20 20) u56 56),Z6990,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3642,Z7701,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z762 15),Z5859,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1964 102),Z6544,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2947 113),Z7127,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4899,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1238 26),Z6075,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6719,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3226,(R Z7490 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u26 Z465 26),Z5137,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1494,Z6272,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6879,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,Z7585,Z3452,Z3452⟩⟩,⟨⟨Z690,Z5683,Z690,Z690⟩,⟨(R u100 Z1796 100),Z6412,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),Z7034,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,Z7729,Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5959,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z6574,Z1990,Z1990⟩,⟨(R (R Z3012 u106 106) u114 114),Z7172,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R Z4544 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z6000,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6619,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u44 Z3091 44),Z7343,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4988 u56 56),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1304 26),(R Z6116 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 Z2252 44),Z6786,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3261 127),(R Z7515 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),Z6318,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6944,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3550,Z7644,Z3550,Z3550⟩⟩,⟨⟨Z722,(R Z5744 u56 56),Z722,Z722⟩,⟨(R (R u100 Z1869 100) u108 108),Z6467,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u102 Z2793 102),(R Z7089 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3764,Z7820,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4807,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6027,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2095,Z6647,Z2095,Z2095⟩,⟨(R u127 Z3151 127),(R Z7399 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R Z5033 u56 56),Z366,Z366⟩,⟨Z1393,Z6143,Z1393,Z1393⟩,⟨Z2344,Z6817,Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R Z7538 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z608,(R Z5485 u56 56),Z608,Z608⟩,⟨Z1617,(R Z6360 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2621 113),Z6970,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,Z7677,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R Z5832 u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1951 102),Z6522,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2907 u88 88),Z7111,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4858,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1176 u88 88),Z6059,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6698,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z3201,Z7442,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),Z5091,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1430,(R Z6240 u88 88),Z1430,Z1430⟩,⟨Z2377,Z6835,Z2377,Z2377⟩,⟨Z3357,(R Z7562 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),Z5641,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6394 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),Z7006,(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3649,Z7709,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z766 15),Z5864,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1968 102),Z6555,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4037 u56 56)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4908,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z6080,Z1274,Z1274⟩,⟨(R u42 Z2156 42),Z6728,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3235 63),(R Z7497 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z5145 u56 56),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1499,Z6284,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6887 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩,⟨⟨Z695,(R Z5699 u56 56),Z695,Z695⟩,⟨(R u100 Z1800 100),Z6434,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),Z7056,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3699,Z7734,Z3699,Z3699⟩⟩,⟨⟨Z935,(R Z5974 u88 88),Z935,Z935⟩,⟨Z2009,Z6587,Z2009,Z2009⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z7308 u88 88),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4747,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z6007,Z1023,Z1023⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6624,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3110,Z7350,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z320 15),Z4998,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1311 26),Z6123,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2261 44),(R Z6795 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3265 63),(R Z7520 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5431,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1542,Z6336,Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R Z6949 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,Z7649,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z731 15),(R Z5750 u56 56),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6488,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R Z7094 u88 88),Z2806,Z2806⟩,⟨Z3773,Z7829,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z6032,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2121,Z6659,Z2121,Z2121⟩,⟨(R u127 Z3162 127),(R Z7404 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z377,Z5043,Z377,Z377⟩,⟨(R u26 Z1398 26),Z6155,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u42 Z2349 42),Z6821,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3316,(R Z7544 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R Z615 u108 108),(R Z5500 u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1629,(R Z6366 u88 88),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6975,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7686,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z753 79),(R Z5836 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1955 102),Z6532,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2911 u88 88),Z7116,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4889,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1190,Z6064,Z1190,Z1190⟩,⟨(R u42 Z2144 42),Z6703,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3215,Z7471,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1440 84),Z6248,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2384,Z6841,Z2384,Z2384⟩,⟨Z3375,(R Z7566 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z5649,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7019,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3665,Z7715,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z786 79),(R Z5869 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1972 102),Z6560,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u42 Z2968 42),Z7154,(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4100⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4916,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6091,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2204,Z6736,Z2204,Z2204⟩,⟨(R u127 Z3249 127),(R Z7501 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z5167,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1504,Z6292,Z1504,Z1504⟩,⟨(R u44 Z2465 44),Z6897,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3501,Z7617,Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z5706 u56 56),Z703,Z703⟩,⟨(R u100 Z1848 100),Z6442,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),(R Z7068 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3727,Z7753,Z3727,Z3727⟩⟩,⟨⟨(R u84 Z948 84),Z5982,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2016,Z6594,Z2016,Z2016⟩,⟨(R u127 Z3049 127),(R Z7313 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4681 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4712 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u81 81),Z5991,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2028,Z6602,Z2028,Z2028⟩,⟨(R u127 Z3061 127),Z7320,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z275,Z4953,Z275,Z275⟩,⟨(R u26 Z1291 26),Z6098,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2240 u108 108),Z6767,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7508 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5180 u56 56),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1513 26),Z6302,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2504,Z6921,Z2504,Z2504⟩,⟨Z3524,Z7633,Z3524,Z3524⟩⟩,⟨⟨Z714,(R Z5729 u56 56),Z714,Z714⟩,⟨(R u100 Z1857 100),Z6450,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z7082 u88 88),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3756,Z7781,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4757,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),Z6019,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2072 102),Z6632,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3121 u108 108),Z7377,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z5008,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1350,Z6130,Z1350,Z1350⟩,⟨Z2313,(R Z6803 u88 88),Z2313,Z2313⟩,⟨(R u63 Z3274 63),(R Z7529 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z585 44),Z5449,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6347,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6955 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,Z7666,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z742 79),(R Z5825 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z6504,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),Z7101,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3799,Z7840,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,Z4837,Z146,Z146⟩,⟨Z1135,(R Z6046 u88 88),Z1135,Z1135⟩,⟨(R Z2131 u106 106),Z6670,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,Z7416,Z3177,Z3177⟩⟩,⟨⟨Z401,Z5050,Z401,Z401⟩,⟨(R u26 Z1407 26),Z6162,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2358,Z6827,Z2358,Z2358⟩,⟨Z3321,(R Z7550 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),Z5508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),(R Z6376 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2645,Z6985,Z2645,Z2645⟩,⟨Z3635,Z7694,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z759 15),Z5856,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1961 102),Z6539,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2940 113),Z7124,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4895 u56 56),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z6071,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6711,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3222,Z7486,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z452 65),Z5134,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6260,Z1471,Z1471⟩,⟨(R Z2397 u106 106),Z6867,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3434,Z7578,Z3434,Z3434⟩⟩,⟨⟨Z685,(R Z5660 u56 56),Z685,Z685⟩,⟨(R Z1787 u36 36),Z6408,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2705 49),Z7031,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3686,Z7722,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z791 79),Z5883,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z6567,Z1977,Z1977⟩,⟨(R u42 (R u26 Z2984 26) 42),Z7169,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),Z5996,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6615,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u44 Z3085 44),Z7336,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u86 Z287 86),Z4980,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1298 26),Z6108,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6779 u88 88),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3258 127),(R Z7512 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5186,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1529,Z6310,Z1529,Z1529⟩,⟨(R u49 Z2514 49),(R Z6932 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3545,Z7641,Z3545,Z3545⟩⟩,⟨⟨Z719,(R Z5740 u56 56),Z719,Z719⟩,⟨(R (R u100 Z1866 100) u108 108),Z6456,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7086 u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3761,Z7813,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4766,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),Z6023,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2087 42),Z6643,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3127 63),Z7386,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z5030,Z349,Z349⟩,⟨Z1389,Z6136,Z1389,Z1389⟩,⟨Z2327,Z6807,Z2327,Z2327⟩,⟨(R u127 Z3294 127),(R Z7535 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z602,(R Z5461 u56 56),Z602,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6959,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7671,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z746 79),(R Z5829 u56 56),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6512,Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z7108,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4855,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1167,Z6054,Z1167,Z1167⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6692,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z3197,Z7437,Z3197,Z3197⟩⟩,⟨⟨(R Z405 u88 88),(R Z5054 u56 56),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1427,Z6168,Z1427,Z1427⟩,⟨(R u42 Z2367 42),Z6831,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3351,(R Z7555 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),Z5628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6388 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),Z6991,(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3644,Z7702,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),(R Z5860 u56 56),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1965 102),Z6546,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2952 113),Z7130,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4901 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1239 26),Z6076,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u42 Z2153 42),Z6720,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3227,(R Z7491 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u26 Z471 26),Z5142,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1495,Z6278,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6880,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩,⟨⟨Z691,Z5694,Z691,Z691⟩,⟨(R u100 Z1797 100),Z6415,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),Z7035,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3694,Z7730,Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5960,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,Z6575,Z2001,Z2001⟩,⟨(R (R Z3013 u90 90) u114 114),Z7300,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z4545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4740,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z6002,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6620,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3099,Z7344,Z3099,Z3099⟩⟩,⟨⟨Z300,Z4989,Z300,Z300⟩,⟨(R u26 Z1307 26),Z6118,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6791,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3262 127),(R Z7516 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5190 u56 56),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,Z6320,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6946 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3551,Z7645,Z3551,Z3551⟩⟩,⟨⟨Z723,(R Z5747 u56 56),Z723,Z723⟩,⟨(R (R u100 Z1870 100) u108 108),Z6472,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u86 Z2794 86),(R Z7091 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3765,Z7821,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4808,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6028,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2096,Z6648,Z2096,Z2096⟩,⟨(R u127 Z3152 127),(R Z7400 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z369,Z5034,Z369,Z369⟩,⟨Z1394,Z6144,Z1394,Z1394⟩,⟨Z2345,Z6818,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z7539 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z612,Z5486,Z612,Z612⟩,⟨Z1620,(R Z6362 u88 88),Z1620,Z1620⟩,⟨(R u113 Z2622 113),Z6971,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,Z7683,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),Z5833,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1952 102),Z6526,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2908 u88 88),Z7112,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4877,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1177 u88 88),Z6060,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2141 42),Z6699,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3209,Z7443,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z426 1),Z5098,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1437 84),Z6242,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2378,Z6836,Z2378,Z2378⟩,⟨Z3359,(R Z7563 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),Z5643,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6396 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z7014,Z2678,Z2678⟩,⟨Z3651,Z7710,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z767 15),Z5865,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1969 102),Z6556,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2958 113),Z7144,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4039 u56 56)⟩⟩,⟨⟨⟨Z244,Z4909,Z244,Z244⟩,⟨Z1277,Z6087,Z1277,Z1277⟩,⟨Z2189,Z6729,Z2189,Z2189⟩,⟨(R u63 Z3239 63),(R Z7498 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z5146,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1500,Z6286,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6889,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,Z7611,Z3465,Z3465⟩⟩,⟨⟨Z696,(R Z5702 u56 56),Z696,Z696⟩,⟨Z1817,Z6436,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z7057,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,Z7741,Z3701,Z3701⟩⟩,⟨⟨(R Z939 u20 20),(R Z5976 u88 88),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2010,Z6588,Z2010,Z2010⟩,⟨(R u63 Z3025 63),(R Z7309 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4637 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4748 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),Z6008,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6626,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3112,Z7351,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),(R Z4999 u56 56),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6124,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6796 u88 88),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3267 63),(R Z7521 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z5432,Z565,Z565⟩,⟨(R u86 Z1546 86),Z6338,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6950 u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3569,Z7650,Z3569,Z3569⟩⟩,⟨⟨(R u15 Z732 15),(R Z5751 u56 56),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z6490,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z7095,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,Z7830,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4812,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z6038,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2122,Z6660,Z2122,Z2122⟩,⟨(R u127 Z3163 127),(R Z7405 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z383,(R Z5044 u56 56),Z383,Z383⟩,⟨Z1400,Z6156,Z1400,Z1400⟩,⟨Z2351,Z6822,Z2351,Z2351⟩,⟨Z3317,(R Z7545 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u108 108),(R Z5503 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1630,(R Z6368 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2633 113),Z6976,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,Z7687,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z754 79),Z5837,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1956 102),Z6534,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩,Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4890,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6066,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u42 Z2145 42),Z6704,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3216,Z7472,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z441 65),(R Z5124 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1443 u90 90),Z6250,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u102 Z2388 102),Z6856,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z5650 u56 56),Z671,Z671⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨(R u84 Z2691 84),Z7020,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3666,Z7716,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z787 79),(R Z5870 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1973 102),Z6562,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u42 (R u26 Z2975 26) 42),Z7157,(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩,Z4108⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4917,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6092,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2230,Z6737,Z2230,Z2230⟩,⟨(R u127 Z3250 127),(R Z7502 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z5168,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R u26 Z1506 26),(R Z6294 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2478,Z6898,Z2478,Z2478⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩,⟨⟨Z704,Z5707,Z704,Z704⟩,⟨(R u100 Z1850 100),Z6444,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2745 113),Z7070,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,Z7755,Z3729,Z3729⟩⟩,⟨⟨(R u84 Z949 84),Z5984,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2022,Z6595,Z2022,Z2022⟩,⟨(R u127 Z3050 127),(R Z7316 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5992,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2029,Z6603,Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z7331,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4962,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1292 26),Z6099,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2241,Z6768,Z2241,Z2241⟩,⟨(R u127 Z3255 127),(R Z7509 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5181,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1516,Z6304,Z1516,Z1516⟩,⟨(R Z2505 u108 108),Z6925,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3525,Z7636,Z3525,Z3525⟩⟩,⟨⟨Z715,Z5730,Z715,Z715⟩,⟨(R u100 Z1860 100),Z6452,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7083 u88 88),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3758,Z7800,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z6020,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,Z6639,Z2083,Z2083⟩,⟨(R Z3122 u108 108),Z7380,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5009 u56 56),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,Z6131,Z1363,Z1363⟩,⟨Z2318,(R Z6804 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3291 127),(R Z7530 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z586,Z5450,Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6348,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6956 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,Z7667,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z743 79),Z5826,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z6506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),Z7103,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3800,Z7842,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4846 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1136,(R Z6048 u88 88),Z1136,Z1136⟩,⟨(R Z2133 u106 106),Z6671,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3194,Z7422,Z3194,Z3194⟩⟩,⟨⟨(R Z402 u88 88),(R Z5051 u56 56),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1410 26),Z6164,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u42 Z2360 42),Z6828,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3324,(R Z7551 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),Z5604,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,(R Z6378 u88 88),Z1655,Z1655⟩,⟨Z2647,Z6988,Z2647,Z2647⟩,⟨Z3639,Z7696,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z760 15),(R Z5857 u56 56),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1962 102),Z6540,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2943 113),Z7125,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4897,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z6072,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6712,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3224,Z7488,Z3224,Z3224⟩⟩,⟨⟨Z455,(R Z5135 u56 56),Z455,Z455⟩,⟨Z1478,Z6262,Z1478,Z1478⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,⟨Z3437,Z7581,Z3437,Z3437⟩⟩,⟨⟨Z688,Z5661,Z688,Z688⟩,⟨(R Z1788 u36 36),Z6410,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z7032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3689,Z7727,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z794 79),Z5954,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,Z6568,Z1978,Z1978⟩,⟨(R u42 (R u26 Z2985 26) 42),Z7170,(R u42 (R u26 Z2985 26) 42),(R u42 (R u26 Z2985 26) 42)⟩,(R Z4360 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),Z5998,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6616,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u44 Z3087 44),Z7341,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u102 Z288 102),Z4985,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1300 26),Z6110,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2248 44),Z6781,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3259 127),(R Z7513 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5187 u56 56),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1530,Z6312,Z1530,Z1530⟩,⟨(R u49 Z2524 49),Z6939,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,Z7642,Z3546,Z3546⟩⟩,⟨⟨Z720,Z5741,Z720,Z720⟩,⟨(R u100 Z1867 100),Z6458,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u102 Z2787 102),(R Z7087 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3762,Z7815,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z6024,Z1063,Z1063⟩,⟨(R u42 Z2089 42),Z6644,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3128 63),Z7395,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z5031,Z353,Z353⟩,⟨Z1390,Z6139,Z1390,Z1390⟩,⟨Z2342,Z6811,Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R Z7536 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z603,Z5462,Z603,Z603⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6356 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6964,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z7672,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),Z5830,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,Z6518,Z1917,Z1917⟩,⟨Z2855,Z7109,Z2855,Z2855⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4856 u56 56),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1171,Z6056,Z1171,Z1171⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6695,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3199,Z7440,Z3199,Z3199⟩⟩,⟨⟨Z406,(R Z5055 u56 56),Z406,Z406⟩,⟨(R u84 Z1428 84),Z6234,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2372 u38 38),Z6832,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3352,(R Z7556 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),Z5639,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6390 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6994,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3645,Z7703,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z764 15),(R Z5861 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1966 102),Z6547,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2953 113),Z7131,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4902 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1245 26),Z6078,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u42 Z2154 42),Z6724,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3228,(R Z7494 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u42 Z472 42),Z5143,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1496,Z6280,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6881,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z7587,Z3456,Z3456⟩⟩,⟨⟨Z692,(R Z5695 u56 56),Z692,Z692⟩,⟨(R u100 Z1798 100),Z6423,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),Z7036,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3696,Z7731,Z3696,Z3696⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5966,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,Z6576,Z2002,Z2002⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z7305,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z6003,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u102 Z2058 102),Z6622,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3101,Z7346,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),Z4991,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6120,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z6793 u88 88),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3263 127),(R Z7518 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5191 u56 56),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1540 86),Z6322,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),(R Z6947 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3563,Z7646,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z726 15),Z5748,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6482,Z1871,Z1871⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7092 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3767,Z7822,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4809,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z6030,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2102,Z6651,Z2102,Z2102⟩,⟨(R u127 Z3153 127),(R Z7401 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z372,Z5035,Z372,Z372⟩,⟨(R u26 Z1395 26),Z6147,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,Z6819,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z7542 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z5496 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1621,(R Z6363 u88 88),Z1621,Z1621⟩,⟨(R u113 Z2623 113),Z6972,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7684,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),Z5834,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1953 102),Z6528,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2909 u88 88),Z7114,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4879,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1179 u88 88),Z6062,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2142 42),Z6700,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3210,Z7446,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z434 65),(R Z5099 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1438 84),Z6244,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u102 Z2382 102),Z6837,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,(R Z7564 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),(R Z5647 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2681 100),Z7016,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3661,Z7712,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z768 15),(R Z5866 u56 56),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1970 102),Z6558,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2961,Z7151,Z2961,Z2961⟩,(R Z4040 u56 56)⟩⟩,⟨⟨⟨Z247,Z4910,Z247,Z247⟩,⟨Z1280,Z6088,Z1280,Z1280⟩,⟨(R u44 Z2191 44),Z6730,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3247 63),(R Z7499 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z486,Z5147,Z486,Z486⟩,⟨(R u26 Z1501 26),Z6288,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6890,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨Z697,Z5704,Z697,Z697⟩,⟨(R u100 Z1845 100),Z6438,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2739 113),Z7066,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7751,Z3703,Z3703⟩⟩,⟨⟨(R Z940 u20 20),Z5978,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2013,Z6590,Z2013,Z2013⟩,⟨(R u63 Z3037 63),(R Z7311 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4749,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z6015,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6627,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z3118 u108 108),Z7352,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),Z5000,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z6126,Z1341,Z1341⟩,⟨Z2295,(R Z6799 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z7524 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z579,(R Z5440 u56 56),Z579,Z579⟩,⟨(R Z1549 u90 90),Z6342,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6951 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),Z5752,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6492,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z7096,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3793,Z7831,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6040,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2125,Z6663,Z2125,Z2125⟩,⟨(R u127 Z3164 127),(R Z7408 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z392,Z5045,Z392,Z392⟩,⟨Z1401,Z6158,Z1401,Z1401⟩,⟨Z2352,Z6823,Z2352,Z2352⟩,⟨Z3318,(R Z7546 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u108 108),Z5505,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1631,(R Z6370 u88 88),Z1631,Z1631⟩,⟨(R u113 Z2634 113),Z6979,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,Z7690,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z755 79),Z5853,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),Z6535,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),Z7118,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4891 u56 56),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z6067,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u42 Z2146 42),Z6707,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3219,Z7473,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z446 65),Z5126,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z6252,Z1447,Z1447⟩,⟨(R u102 Z2389 102),Z6861,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3380,Z7571,Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z5651 u56 56),Z676,Z676⟩,⟨(R (R Z1735 u36 36) u38 38),Z6404,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z7021,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3668,Z7717,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z788 79),Z5871,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1974 102),Z6563,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u42 Z2977 42),Z7159,(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R Z4112 u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z4918 u56 56),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6094,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),Z6744,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7503 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R Z5169 u56 56),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u26 Z1507 26),(R Z6296 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2501 u108 108),Z6899,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3517,Z7629,Z3517,Z3517⟩⟩,⟨⟨Z708,Z5726,Z708,Z708⟩,⟨(R u100 Z1851 100),Z6445,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2750,Z7071,Z2750,Z2750⟩,⟨Z3732,Z7758,Z3732,Z3732⟩⟩,⟨⟨(R u84 Z950 84),Z5986,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2024,Z6596,Z2024,Z2024⟩,⟨(R u127 Z3051 127),(R Z7317 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33100 ok33100)
