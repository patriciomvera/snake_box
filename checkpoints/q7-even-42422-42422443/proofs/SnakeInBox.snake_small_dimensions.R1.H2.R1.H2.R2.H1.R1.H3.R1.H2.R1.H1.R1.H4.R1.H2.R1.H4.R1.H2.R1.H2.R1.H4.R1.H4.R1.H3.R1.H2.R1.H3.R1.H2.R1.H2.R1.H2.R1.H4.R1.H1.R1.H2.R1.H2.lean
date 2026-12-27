import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s13531 : Store4 := (node (node (node (node (node (node (lf 9518673074317735018500) (lf 891787497707831304) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 12953526453) (lf 8389615675) (lf 963877535123947578)) (node (node (lf 5570207763) (lf 945857082320945172) (lf 5570207763) (lf 5570207763)) (lf 7047028745) (lf 3391773) (lf 1116978477548240924)) (node (node (lf 4362346525) (lf 990902981044551736) (lf 4362346525) (lf 4362346525)) (lf 1827031) (lf 3482023) (lf 810743596881182766)) (node (lf 102816619602099) (lf 16040911055) (lf 109962102112296) (lf 105012487602184))) (node (node (node (lf 2483200005) (lf 120955406204936) (lf 2483200005) (lf 2483200005)) (lf 1126004372998078618) (lf 1153060609606975708) (lf 109964249923656)) (node (node (lf 1499287) (lf 828760191729549348) (lf 1499287) (lf 1499287)) (lf 12322920488879339913230) (lf 3506479) (lf 864776896805077020)) (node (lf 1368227) (lf 1892515) (lf 3383707) (lf 7379562419573154644020)) (node (lf 64325524299827) (lf 16577880275) (lf 837765199141748782) (lf 108864469516308))) (node (node (node (lf 79791760605864921497911300) (lf 9003056017858387312648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1581247) (lf 9445859000902036996286) (lf 117660831318102)) (node (node (lf 14698127515) (lf 127558113624100) (lf 14698127515) (lf 14698127515)) (lf 8929206034056095482002) (lf 3522881) (lf 837768490630152232)) (node (lf 1035923583015338118) (lf 7047274567) (lf 89619862126608) (lf 1135006070466150452)) (node (lf 1499191) (lf 1135043461982863540) (lf 1116999921649516590) (lf 945860936248999974))) (node (node (node (lf 5301985295) (lf 1044943972181000204) (lf 5301985295) (lf 5301985295)) (lf 1728707) (lf 3187075) (lf 1116971880478474256)) (node (node (lf 270351) (lf 8560181054193896308774) (lf 270351) (lf 270351)) (lf 12765696389844702937114) (lf 3318163) (lf 105559559241768)) (node (lf 1433647) (lf 136355080093924) (lf 900809546141335580) (lf 105559559405632)) (node (lf 9076653869361651826838) (lf 16577781943) (lf 864791194952532022) (lf 945864786217418822)))) (node (node (node (node (lf 1597575) (lf 1098953083653881864) (lf 1597575) (lf 1597575)) (lf 1116998273120780468) (lf 16980599003) (lf 102265521045562)) (node (node (lf 12013756563) (lf 134148203708436) (lf 12013756563) (lf 12013756563)) (lf 1663051) (lf 3178789) (lf 810733700471226396)) (node (node (lf 6510092321) (lf 1044943972181000252) (lf 6510092321) (lf 6510092321)) (lf 1585337444088922144) (lf 3252619) (lf 1135002771931168814)) (node (lf 6863008549520194945170) (lf 1657395039200723048) (lf 117660831105064) (lf 891817738707189768))) (node (node (node (lf 1105927) (lf 828737102253850632) (lf 1105927) (lf 1105927)) (lf 68723839311931) (lf 115457138689183988937637950) (lf 981897981551394894)) (node (node (lf 14429905047) (lf 891813885987192868) (lf 14429905047) (lf 14429905047)) (lf 16040714439) (lf 3424567) (lf 85768350105628)) (node (lf 10773132748219717271556) (lf 1990851) (lf 734172510832263184) (lf 9150449850652492824628)) (node (lf 33538930286629) (lf 16309182643) (lf 927848737299611694) (lf 105015708942372))) (node (node (node (lf 13490004101) (lf 134148203380748) (lf 13490004101) (lf 13490004101)) (lf 1581121) (lf 8658067521) (lf 13087146080)) (node (node (lf 14698373275) (lf 91263491981350) (lf 14698373275) (lf 14698373275)) (lf 7852433429) (lf 3162439) (lf 98962489376808)) (node (lf 22542605918217) (lf 15638257831) (lf 1116982327450206224) (lf 864791189650931766)) (node (lf 65424633258023) (lf 2023543) (lf 900827139937992756) (lf 6375833642))) (node (node (node (lf 13892706439) (lf 97859890610196) (lf 13892706439) (lf 13892706439)) (lf 1459221260487163908) (lf 3211529) (lf 810727104206766096)) (node (node (lf 1319067) (lf 127550328635434) (lf 1319067) (lf 1319067)) (lf 9224371956933029609626) (lf 3473761) (lf 109958679560232)) (node (lf 11142328850567594819598) (lf 7181262891) (lf 89620667432988) (lf 1135012667535917120)) (node (lf 31339772813353) (lf 113643749955258445950943288) (lf 981884785264377910) (lf 122610312101962)))) (node (node (node (node (lf 7158066364012550996100) (lf 891787497707962376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 67624059232299) (lf 14020102025499227619388) (lf 105564055797824)) (node (node (lf 10182836931262867980292) (lf 134155183489044) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1053962173398212802) (lf 3309861) (lf 9297969746852769595420)) (node (node (lf 1319057) (lf 134155183489084) (lf 1319057) (lf 1319057)) (lf 1892581) (lf 3506553) (lf 819754093865517108)) (node (lf 8929061901273685835922) (lf 202318730371176) (lf 10939662376) (lf 1098983321566609416))) (node (node (node (lf 11208351879) (lf 891787497708158984) (lf 11208351879) (lf 11208351879)) (lf 35738221977629) (lf 2105535) (lf 1117005970372755534)) (node (node (lf 101165808402568) (lf 111055640952868) (lf 101165808402568) (lf 101165808402568)) (lf 1687752) (lf 3359035) (lf 1134992876326617116)) (node (lf 1368103) (lf 7047258149) (lf 810737552788455440) (lf 900818887963639860)) (node (lf 64325524299813) (lf 66528305913909) (lf 963877534318641198) (lf 14765514788))) (node (node (node (lf 2885787659) (lf 14764245004) (lf 2885787659) (lf 2885787659)) (lf 96718788228421268288241696) (lf 8657969249) (lf 138551552344176)) (node (node (lf 10477894764999764770828) (lf 9002812839971183280166) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16577650887) (lf 3359063) (lf 864791188308672552)) (node (lf 57727112241161) (lf 15503777959) (lf 783715955829489692) (lf 963870383332311094)) (node (lf 93696104730989123407855638) (lf 7986798647) (lf 98966986031156) (lf 120959098306610))) (node (node (node (lf 1224996691971784716) (lf 134148203511828) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 127008023109831) (lf 3375377) (lf 864770298930003984)) (node (node (lf 1269903) (lf 1044932977064640562) (lf 1269903) (lf 1269903)) (lf 14832844956) (lf 3162467) (lf 138546787287080)) (node (lf 1581231) (lf 2072811) (lf 95668450738216) (lf 7516979284)) (node (lf 66524279136297) (lf 16712130745) (lf 100066497790006) (lf 74768132964360)))) (node (node (node (node (lf 73733) (lf 747672308961034248) (lf 73733) (lf 73733)) (lf 94905178124558541550600218) (lf 16980599005) (lf 1116998271643877440)) (node (node (lf 3691175943) (lf 91263491948580) (lf 3691175943) (lf 3691175943)) (lf 614413) (lf 3244331) (lf 837755300114546716)) (node (node (lf 303139) (lf 1044956073385853002) (lf 303139) (lf 303139)) (lf 1876131) (lf 3391869) (lf 837768493180338228)) (node (lf 31339638579221) (lf 16577896691) (lf 810743601377476654) (lf 12818087956))) (node (node (node (lf 7305658333200028598407) (lf 990902977823326216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 532543) (lf 2023663) (lf 13087146068)) (node (node (lf 6107389979) (lf 1044943972181000228) (lf 6107389979) (lf 6107389979)) (lf 50033618231379) (lf 3408193) (lf 95663149137960)) (node (lf 100617059360903) (lf 1908965) (lf 837759150552727568) (lf 98963563380788)) (node (lf 12349513906) (lf 139104664576181) (lf 107214061436974) (lf 860285396503117862))) (node (node (node (lf 1946296333) (lf 1044926379994693644) (lf 1946296333) (lf 1946296333)) (lf 17248559289) (lf 17249050817) (lf 810727101253877776)) (node (node (lf 120957017759898) (lf 120957419618342) (lf 120957017759898) (lf 120957017759898)) (lf 2040009) (lf 3539287) (lf 102261024309288)) (node (lf 57728185999369) (lf 66528037642281) (lf 819744752848519196) (lf 9298023806540972556346)) (node (lf 135802102669479) (lf 16712130743) (lf 1116991674574110772) (lf 1044940129259290680))) (node (node (node (lf 1187977) (lf 120957419438100) (lf 1187977) (lf 1187977)) (lf 1646665) (lf 3277077) (lf 864776894657396764)) (node (node (lf 1564823) (lf 120958627577912) (lf 1564823) (lf 1564823)) (lf 778331) (lf 3285391) (lf 136347495694376)) (node (lf 1466419) (lf 7584211023) (lf 102265520603176) (lf 1135043453861691476)) (node (lf 66524816023593) (lf 17249018041) (lf 900822190994817082) (lf 120955405959176))))) (node (node (node (node (node (lf 1597573) (lf 945830694041583624) (lf 1597573) (lf 1597573)) (lf 136902151184565) (lf 8255135803) (lf 981891933633462330)) (node (node (lf 5570453523) (lf 120958627545108) (lf 5570453523) (lf 5570453523)) (lf 1646791) (lf 3490077) (lf 783712102706954268)) (node (node (lf 6509830173) (lf 9002956965054864048184) (lf 6509830173) (lf 6509830173)) (lf 1827023) (lf 3506545) (lf 9150395804158429397038)) (node (lf 133602945179827) (lf 16040714415) (lf 109964249595944) (lf 860285394489851912))) (node (node (node (lf 172037) (lf 1044909887320309768) (lf 172037) (lf 172037)) (lf 137451705688218) (lf 1056891) (lf 1135017070347386952)) (node (node (lf 1761431) (lf 97860561813540) (lf 1761431) (lf 1761431)) (lf 13893198023) (lf 3162419) (lf 864776897878818844)) (node (lf 1466531) (lf 1990891) (lf 3408255) (lf 864790090139303988)) (node (lf 29140480991253) (lf 16577880243) (lf 878304193596047406) (lf 127556167467028))) (node (node (node (lf 9740205152082650513412) (lf 2416082956) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1564859) (lf 8658067577) (lf 119859854442586)) (node (node (lf 12550627475) (lf 134155183489060) (lf 12550627475) (lf 12550627475)) (lf 7852433491) (lf 3547567) (lf 864790088797028392)) (node (lf 1035927981061849222) (lf 7047274535) (lf 107212048171024) (lf 1116991671688364084)) (node (lf 31339772796967) (lf 1117027414004498612) (lf 1135002774548742190) (lf 120959098208294))) (node (node (node (lf 9731956871) (lf 120960372588556) (lf 9731956871) (lf 9731956871)) (lf 696393) (lf 3219847) (lf 1134986279256391696)) (node (node (lf 778273) (lf 9002956955159259398182) (lf 778273) (lf 778273)) (lf 121510733373595) (lf 3375457) (lf 105560632983592)) (node (lf 61026049810447) (lf 128108541542600) (lf 900827138327379996) (lf 105560633147456)) (node (lf 9076653868811560468630) (lf 16577650871) (lf 900827140072210486) (lf 120959568175174)))) (node (node (node (node (lf 1335435) (lf 747672307484622856) (lf 1335435) (lf 1335435)) (lf 1531963) (lf 16980598971) (lf 107214866874426)) (node (node (lf 14161240211) (lf 1044943972181000212) (lf 14161240211) (lf 14161240211)) (lf 6107553867) (lf 3195173) (lf 810733701276532764)) (node (node (lf 1319069) (lf 120959835652156) (lf 1319069) (lf 1319069)) (lf 1585337444088922144) (lf 3375481) (lf 6863008549512073887796)) (node (lf 8929061901273753084066) (lf 202317723713640) (lf 119857706909736) (lf 909832137216704520))) (node (node (node (lf 2617319431) (lf 990893082218528776) (lf 2617319431) (lf 2617319431)) (lf 33539064504349) (lf 2105595) (lf 113262784675918)) (node (node (lf 1515671) (lf 120958627545124) (lf 1515671) (lf 1515671)) (lf 16040714383) (lf 3473719) (lf 85769423847452)) (node (lf 10773348921001831055364) (lf 1990819) (lf 878287698908119056) (lf 9298023803242437673012)) (node (lf 64325524332597) (lf 2007157) (lf 95668451049518) (lf 12818284580))) (node (node (node (lf 13490069641) (lf 91262015537164) (lf 13490069641) (lf 13490069641)) (lf 70922862567457) (lf 8658034801) (lf 136352529055840)) (node (node (lf 8043618171440365453450) (lf 6789203551122010554406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12618104422856248672278) (lf 3391821) (lf 98963563118632)) (node (lf 57727112241189) (lf 16040911047) (lf 1116999919636250640) (lf 9150449851752004452406)) (node (lf 65424633258007) (lf 8121147479) (lf 107214463991860) (lf 108864469516330))) (node (node (node (lf 13892968591) (lf 4026826772) (lf 13892968591) (lf 13892968591)) (lf 47834058006599) (lf 3293449) (lf 810727105280507920)) (node (node (lf 1564833) (lf 1044943972181000234) (lf 1564833) (lf 1564833)) (lf 9224371956382669815962) (lf 3490145) (lf 6443139112)) (node (lf 11745419407) (lf 1958123) (lf 107212853477404) (lf 109957605916744)) (node (lf 66524279136309) (lf 13872528070710259515448) (lf 981891933365026870) (lf 1044946177043005514)))) (node (node (node (node (lf 872488965) (lf 120955406155784) (lf 872488965) (lf 872488965)) (lf 32439015923739) (lf 14020102025499227619388) (lf 107215269396544)) (node (node (lf 10182981059645083369476) (lf 1099005860212703252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1053955576127045770) (lf 3326245) (lf 819740899725983772)) (node (node (lf 1581217) (lf 1044956073117417542) (lf 1581217) (lf 1581217)) (lf 1925349) (lf 3539321) (lf 9150404814656219037748)) (node (lf 1482805) (lf 1990771) (lf 13087146024) (lf 105014500835340))) (node (node (node (lf 11208417415) (lf 120955406352392) (lf 11208417415) (lf 11208417415)) (lf 68723839311925) (lf 2056439) (lf 117660831105108)) (node (node (lf 1269787) (lf 14764441636) (lf 1269787) (lf 1269787)) (lf 1687696) (lf 3506491) (lf 810743593928343592)) (node (lf 30239724216359) (lf 958565) (lf 878300893047848976) (lf 9150485879449511854132)) (node (lf 64325524299797) (lf 68727329169461) (lf 981880387217866798) (lf 127556167467044))) (node (node (node (lf 5033517067) (lf 127550328438796) (lf 5033517067) (lf 5033517067)) (lf 11806492703664705601568) (lf 8657969217) (lf 702640709391581200)) (node (node (lf 10478020867438799962132) (lf 828753594928267302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 9076798001593970114710) (lf 3408215) (lf 100062001020968)) (node (lf 31338833158153) (lf 9076870068535266164902) (lf 878297595318222876) (lf 864793389479493690)) (node (lf 93696104730989123407757334) (lf 7986667575) (lf 107214464090164) (lf 1044940128856637490))) (node (node (node (lf 1224996691971784712) (lf 801731996492808212) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 118211393151111) (lf 3457297) (lf 1134986279256752144)) (node (node (lf 1564827) (lf 1098976173398392882) (lf 1564827) (lf 1564827)) (lf 138553297944732) (lf 3309923) (lf 117654187327528)) (node (lf 1433745) (lf 2072805) (lf 107214061027368) (lf 136347495694420)) (node (lf 35737953542185) (lf 16712114409) (lf 107214598438966) (lf 74769206706184)))) (node (node (node (node (lf 1409392645) (lf 990883186613731336) (lf 1409392645) (lf 1409392645)) (lf 138001260109979) (lf 17249050869) (lf 109962102308936)) (node (node (lf 5838921751) (lf 120957419438116) (lf 5838921751) (lf 5838921751)) (lf 22280749068) (lf 3359023) (lf 9150422815860589019164)) (node (node (lf 319523) (lf 1098999269451268178) (lf 319523) (lf 319523)) (lf 1925351) (lf 3416479) (lf 837768494254080052)) (node (lf 64325255864371) (lf 16846332147) (lf 878300895061114926) (lf 105014500835348))) (node (node (node (lf 1122313) (lf 990907375869902856) (lf 1122313) (lf 1122313)) (lf 516155) (lf 2023615) (lf 138551552344148)) (node (node (lf 10537361555) (lf 120959835652132) (lf 10537361555) (lf 10537361555)) (lf 1089990970954113218) (lf 3440961) (lf 95663954444328)) (node (lf 127005875364007) (lf 16443580645) (lf 107212048072720) (lf 1135006070466052148)) (node (lf 134152768102578) (lf 139104933028021) (lf 95668451278894) (lf 801731999512805414))) (node (node (node (lf 9887580933094851559428) (lf 120958627545100) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1153027620231119008) (lf 17249018049) (lf 837748699420753936)) (node (node (lf 14765236378) (lf 1044926379994873894) (lf 14765236378) (lf 14765236378)) (lf 16644751560) (lf 3359067) (lf 102262098051112)) (node (lf 32438747488267) (lf 62129453998121) (lf 878301993364799516) (lf 102261024522298)) (node (lf 135801968418983) (lf 16577880279) (lf 1116999922052169780) (lf 108864469516348))) (node (node (node (lf 1319057) (lf 1098969576328445972) (lf 1319057) (lf 1319057)) (lf 7047028807) (lf 3293461) (lf 85767544438812)) (node (node (lf 8191210140627507527822) (lf 1044936275599523896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 778327) (lf 3375473) (lf 136347495825448)) (node (lf 32439284441139) (lf 7584210991) (lf 107214866432040) (lf 105012487421960)) (node (lf 12416639157) (lf 16712016057) (lf 900827140340645946) (lf 1044909887320064008))))) (node (node (node (node (node (lf 1138823) (lf 120955406024712) (lf 1138823) (lf 1138823)) (lf 16711622837) (lf 16980599027) (lf 102265520914490)) (node (node (lf 12013723795) (lf 1098979471933243412) (lf 12013723795) (lf 12013723795)) (lf 1908937) (lf 3522845) (lf 6862999529118679597084)) (node (node (lf 4362346513) (lf 1044956072177893432) (lf 4362346513) (lf 4362346513)) (lf 193522637217886) (lf 3539313) (lf 864786791604420654)) (node (lf 133603213615283) (lf 1076488969238724782) (lf 113262784528424) (lf 860288693024784392))) (node (node (node (lf 303109) (lf 6789203534629336137736) (lf 303109) (lf 303109)) (lf 35738222026805) (lf 1056879) (lf 113262784577614)) (node (node (lf 12282159251) (lf 1098976173398310948) (lf 12282159251) (lf 12282159251)) (lf 16040714443) (lf 3227955) (lf 9150449837458353291292)) (node (lf 29139809902597) (lf 1925315) (lf 3473791) (lf 864790090944610356)) (node (lf 64324987412517) (lf 16846315731) (lf 864786796906020910) (lf 105014500835364))) (node (node (node (lf 9740205152083120300036) (lf 4026695692) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1564855) (lf 8658067569) (lf 119859854573658)) (node (node (lf 14698111123) (lf 1099005860212703268) (lf 14698111123) (lf 14698111123)) (lf 5704933397) (lf 3293509) (lf 98961684070440)) (node (lf 8486322024707295297670) (lf 16040927463) (lf 89619862257680) (lf 1135006070466281524)) (node (lf 31339772796951) (lf 1135041812513980596) (lf 819754099167117364) (lf 1044940128051331110))) (node (node (node (lf 13892722831) (lf 1098993765584617484) (lf 13892722831) (lf 13892722831)) (lf 827465) (lf 3293443) (lf 6862999522521609830416)) (node (node (lf 221199) (lf 1044956070969933862) (lf 221199) (lf 221199)) (lf 9224371956933029675210) (lf 3408225) (lf 1116998268757737512)) (node (lf 11142328850567594852390) (lf 136355080093896) (lf 107212853379100) (lf 1116998268757901376)) (node (lf 1515577) (lf 2039929) (lf 927848737836482614) (lf 1044943978019749958)))) (node (node (node (node (lf 1335443) (lf 828737101985251336) (lf 1335443) (lf 1335443)) (lf 33539064487979) (lf 16846119099) (lf 1116994973108994106)) (node (node (lf 14161436819) (lf 120960372588564) (lf 14161436819) (lf 14161436819)) (lf 7181295691) (lf 3227941) (lf 810733702350274588)) (node (node (lf 10805813393) (lf 1044950569250865212) (lf 10805813393) (lf 10805813393)) (lf 1585337444088922144) (lf 3424633) (lf 7084369478396991160372)) (node (lf 8929043885775664726162) (lf 202318730371182) (lf 10939531304) (lf 120959097962504))) (node (node (node (lf 4764803079) (lf 8560117987306438590472) (lf 4764803079) (lf 4764803079)) (lf 68723570860085) (lf 2105591) (lf 113260637323342)) (node (node (lf 1515681) (lf 1044936275599491108) (lf 1515681) (lf 1515681)) (lf 8781650092016033906830) (lf 3506487) (lf 1116978477548601372)) (node (lf 88255274414891845003001860) (lf 8929278100447367282850) (lf 89619861667856) (lf 900818887158333492)) (node (lf 64325255864357) (lf 68727597867093) (lf 107214061338670) (lf 108864469516324))) (node (node (node (lf 900799099506311300) (lf 4026826764) (lf 900799099506311300) (lf 900799099506311300)) (lf 11806208975238779568160) (lf 8658034785) (lf 136350381572208)) (node (node (lf 1286173) (lf 801731997163995174) (lf 1286173) (lf 1286173)) (lf 12618104422856248573974) (lf 3359055) (lf 1116991671687872552)) (node (lf 31338833174537) (lf 16040911015) (lf 89620666974236) (lf 900819986669961270)) (node (lf 93694038668630720082395158) (lf 8121147447) (lf 981883685752750132) (lf 127556167467050))) (node (node (node (lf 1187857) (lf 115454224138260) (lf 1187857) (lf 1187857)) (lf 12027736546106405347334) (lf 3178765) (lf 9150395787665754980368)) (node (node (lf 1826977) (lf 828760191998033970) (lf 1826977) (lf 1826977)) (lf 139103053766813) (lf 3514795) (lf 7516880936)) (node (lf 16040452263) (lf 2056427) (lf 89620667564060) (lf 113256140800078)) (node (lf 35737953558569) (lf 13872528070710259417144) (lf 100066497658934) (lf 127558114336872)))) (node (node (node (node (lf 1409359877) (lf 1044909887320260616) (lf 1409359877) (lf 1409359877)) (lf 67623924949035) (lf 1711438235534573628) (lf 105564055928896)) (node (node (lf 1237015) (lf 801731996492808228) (lf 1237015) (lf 1237015)) (lf 1053962173196812426) (lf 3162407) (lf 7084387479601361141788)) (node (node (lf 12953329809) (lf 9003056051943247773766) (lf 12953329809) (lf 12953329809)) (lf 1990885) (lf 3187075) (lf 7084387492795500675124)) (node (lf 33538930286643) (lf 7852679219) (lf 136350381572136) (lf 108864469516300))) (node (node (node (lf 13355901063) (lf 1044909887320457224) (lf 13355901063) (lf 13355901063)) (lf 68723839311901) (lf 2056431) (lf 119859854393428)) (node (node (lf 3959660571) (lf 127550328635428) (lf 3959660571) (lf 3959660571)) (lf 13826064528) (lf 3350935) (lf 837765192095219752)) (node (lf 25841275035655) (lf 7852564517) (lf 819744752043212816) (lf 9150512901047276126260)) (node (lf 64324987297813) (lf 112434528969722038816768052) (lf 981891932828155950) (lf 134153237332004))) (node (node (node (lf 13624369291) (lf 91263491948556) (lf 13624369291) (lf 13624369291)) (lf 11806492703664705568800) (lf 8657838145) (lf 6641530507245635469328)) (node (node (lf 10478020867438799962124) (lf 8560118003799113007142) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1761481) (lf 3424599) (lf 1116992771199516712)) (node (lf 57728185999397) (lf 1908841) (lf 810737553593761820) (lf 864793390553235514)) (node (lf 101717107957927) (lf 16712130803) (lf 98966986162228) (lf 1098983324385181746))) (node (node (node (lf 1224996691971768328) (lf 91263491948564) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 7896134315035445444742) (lf 3490065) (lf 783712100156768284)) (node (node (lf 1826971) (lf 990902980641898546) (lf 1826971) (lf 1826971)) (lf 16913244316) (lf 3211625) (lf 119853210615848)) (node (lf 1581201) (lf 16913350884) (lf 98966985670696) (lf 138546787385428)) (node (lf 66524816023605) (lf 136905641238713) (lf 1116992774085738550) (lf 747672307484426248)))) (node (node (node (node (lf 2483134469) (lf 8560036922513145774088) (lf 2483134469) (lf 2483134469)) (lf 104466155454618) (lf 17249050845) (lf 109964249792584)) (node (node (lf 1237139) (lf 1044926379994693668) (lf 1237139) (lf 1237139)) (lf 1695823) (lf 3440943) (lf 9297996768450533867548)) (node (node (lf 352291) (lf 9003056058540317540434) (lf 352291) (lf 352291)) (lf 1990887) (lf 3539325) (lf 9150422829054728552500)) (node (lf 33538661834789) (lf 16443662547) (lf 819750800632234030) (lf 105015306240020))) (node (node (node (lf 9740061023700435124228) (lf 9002956938666584981512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 516151) (lf 1958111) (lf 981902379597906006)) (node (node (lf 10537361547) (lf 120960372588580) (lf 10537361547) (lf 10537361547)) (lf 1089988771729391762) (lf 3473729) (lf 1135002771930857512)) (node (lf 819750800901554310) (lf 2007269) (lf 963877532305375248) (lf 98963563479092)) (node (lf 16376045746) (lf 139104664461493) (lf 107214061568046) (lf 860288695038050342))) (node (node (node (lf 3154255887) (lf 115454224334860) (lf 3154255887) (lf 3154255887)) (lf 1630403) (lf 141304157634752) (lf 864770297587630096)) (node (node (lf 14765260957) (lf 1098969576328626214) (lf 14765260957) (lf 14765260957)) (lf 67626072694859) (lf 3391835) (lf 900825483422728232)) (node (lf 58827831894059) (lf 66527500509225) (lf 837759151358033948) (lf 900825484228100160)) (node (lf 7010591510958326464662) (lf 16577880247) (lf 837769597188259894) (lf 127556167467068))) (node (node (node (lf 1204243) (lf 97860561813524) (lf 1204243) (lf 1204243)) (lf 4899528713) (lf 3326229) (lf 85768349745180)) (node (node (lf 1318945) (lf 1098979471933276216) (lf 1318945) (lf 1318945)) (lf 778319) (lf 3441009) (lf 138546787516456)) (node (lf 92487031301390908245950482) (lf 7449731119) (lf 105564055535656) (lf 105012487553032)) (node (lf 12953526455) (lf 9445854497302812360888) (lf 927848738104918074) (lf 74769206771720))))) (node (node (node (node (node (lf 1204359) (lf 1044909887320129544) (lf 1204359) (lf 1204359)) (lf 16711688377) (lf 16980599019) (lf 107214866743354)) (node (node (lf 14161207443) (lf 14764441620) (lf 14161207443) (lf 14161207443)) (lf 1646729) (lf 3490079) (lf 7084360458003596869660)) (node (node (lf 6509830161) (lf 1098999267706437688) (lf 6509830161) (lf 6509830161)) (lf 193520556818464) (lf 3277173) (lf 95663954755630)) (node (lf 133603213631667) (lf 1657395039200723048) (lf 117658683621416) (lf 105012487749640))) (node (node (node (lf 1114245) (lf 990889783683596296) (lf 1114245) (lf 1114245)) (lf 35738222026781) (lf 1007735) (lf 963883583041880142)) (node (node (lf 12282159239) (lf 101159096746020) (lf 12282159239) (lf 12282159239)) (lf 13893197967) (lf 3359031) (lf 9298023790048298139676)) (node (lf 55528894308389) (lf 1925283) (lf 3506559) (lf 864790092018352180)) (node (lf 64324987412501) (lf 16846315699) (lf 878307492130979886) (lf 105015306240036))) (node (node (node (lf 13490004103) (lf 115454224007180) (lf 13490004103) (lf 13490004103)) (lf 1564847) (lf 8658067553) (lf 10939662432)) (node (node (lf 14698111115) (lf 801731996492840998) (lf 14698111115) (lf 14698111115)) (lf 64327135158293) (lf 3342661) (lf 963869282075574312)) (node (lf 31338833174565) (lf 16577798375) (lf 107212048302096) (lf 9298276004821570879540)) (node (lf 65424767508531) (lf 1135043461982748852) (lf 864790095440904244) (lf 1098983323579875366))) (node (node (node (lf 11745222795) (lf 127558113624076) (lf 11745222795) (lf 11745222795)) (lf 827477) (lf 3482023) (lf 810727103401459728)) (node (node (lf 86441664369572614215221262) (lf 97860561813546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 9224371956933029675162) (lf 3440993) (lf 109957605818408)) (node (lf 11142328850567594852366) (lf 136355080077512) (lf 963877533110681628) (lf 1135012667535818816)) (node (lf 35737953558581) (lf 66528306077753) (lf 107214598209590) (lf 1098987173548294214)))) (node (node (node (node (lf 1597587) (lf 74770817515528) (lf 1597587) (lf 1597587)) (lf 33539064422427) (lf 2072701) (lf 900825489529700416)) (node (node (lf 46732801187861) (lf 1044950569250865172) (lf 46732801187861) (lf 46732801187861)) (lf 120410416439435) (lf 3260709) (lf 9150395794262824747036)) (node (node (lf 12953329821) (lf 127558113624124) (lf 12953329821) (lf 12953329821)) (lf 13060808272824844976162) (lf 3449251) (lf 7379517383576880857140)) (node (lf 8929061900174174208146) (lf 1657395039200723048) (lf 13087014952) (lf 1044940126038065160))) (node (node (node (lf 11208302727) (lf 9002839845076273135624) (lf 11208302727) (lf 11208302727)) (lf 68723570860061) (lf 2105583) (lf 113262784806990)) (node (node (lf 1515657) (lf 1098979471933243428) (lf 1515657) (lf 1515657)) (lf 13893181585) (lf 3522871) (lf 1134992876326518812)) (node (lf 10773348927598900822020) (lf 860261) (lf 107212047712272) (lf 7896107282434980642868)) (node (lf 33538661720085) (lf 68727597867061) (lf 963865988708352046) (lf 115461539381284))) (node (node (node (lf 1138699) (lf 111055640756236) (lf 1138699) (lf 1138699)) (lf 11806492703664705601592) (lf 8658034753) (lf 136352529055856)) (node (node (lf 33537050976269) (lf 8560090982201348735014) (lf 33537050976269) (lf 33537050976269)) (lf 14430134471) (lf 3457359) (lf 1135006070465789992)) (node (lf 57728185999399) (lf 16577781927) (lf 107212853018652) (lf 100062001266742)) (node (lf 93696104730989123407855654) (lf 7986896951) (lf 981891933230809140) (lf 891817741525762098))) (node (node (node (lf 10035172900632860393480) (lf 14764245012) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 113812943986823) (lf 3244301) (lf 9297969740255699828752)) (node (node (lf 1269911) (lf 9002839868166017318962) (lf 1269911) (lf 1269911)) (lf 16913244378) (lf 3539297) (lf 136347495596072)) (node (lf 1071961176664227982) (lf 1925323) (lf 107212853608476) (lf 119853210615892)) (node (lf 66524816023607) (lf 16712130793) (lf 107214598307894) (lf 1099005865245966440)))) (node (node (node (node (lf 2483101701) (lf 6789149491433807593480) (lf 2483101701) (lf 2483101701)) (lf 94905178124558541550665754) (lf 16980599029) (lf 107215269527616)) (node (node (lf 3691175955) (lf 828753594659684388) (lf 3691175955) (lf 3691175955)) (lf 8634058124478159274122) (lf 3162411) (lf 837755299040804892)) (node (node (lf 1335331) (lf 990907380299087946) (lf 1335331) (lf 1335331)) (lf 1876163) (lf 3219847) (lf 7379535397975390371892)) (node (lf 31339638579237) (lf 7718199347) (lf 136352529055784) (lf 14967078924))) (node (node (node (lf 13356032135) (lf 9002902895471056437256) (lf 13356032135) (lf 13356032135)) (lf 68723570810909) (lf 2056383) (lf 13087014996)) (node (node (lf 6107144219) (lf 134148203708452) (lf 6107144219) (lf 6107144219)) (lf 1638544) (lf 3375425) (lf 900815587817930792)) (node (lf 88859811084653856798556166) (lf 827429) (lf 878301992559493136) (lf 98962489638964)) (node (lf 134702591025331) (lf 136905641320629) (lf 95668451147822) (lf 105014500868134))) (node (node (node (lf 111061010333835) (lf 120957419438092) (lf 111061010333835) (lf 111061010333835)) (lf 12953526433) (lf 17249050873) (lf 702640712344371216)) (node (node (lf 10738704538) (lf 945847186716327974) (lf 10738704538) (lf 10738704538)) (lf 2040023) (lf 3490135) (lf 102260219002920)) (node (lf 57727112224777) (lf 66528037642313) (lf 878300893853155356) (lf 9150449853951027707962)) (node (lf 135802102669491) (lf 16712130791) (lf 107214464221236) (lf 891817741928415288))) (node (node (node (lf 1187983) (lf 945847186716147732) (lf 1187983) (lf 1187983)) (lf 8486466154191170060422) (lf 3522833) (lf 810733698323644444)) (node (node (lf 1237135) (lf 9003056040948131495986) (lf 1237135) (lf 1237135)) (lf 794719) (lf 3309929) (lf 7516979240)) (node (lf 12886327440) (lf 1957999) (lf 100066497314856) (lf 138546787516500)) (node (lf 66524279119913) (lf 16712114361) (lf 864793393975787578) (lf 891787497707765768)))) (node (node (node (node (lf 106501) (lf 891787497708011528) (lf 106501) (lf 106501)) (lf 137451705688242) (lf 16980549853) (lf 109962102440008)) (node (node (lf 1237127) (lf 4026875940) (lf 1237127) (lf 1237127)) (lf 12322920488879339945998) (lf 3457327) (lf 864776895999770652)) (node (lf 417827) (lf 1892547) (lf 3359103) (lf 9297996781644673400884)) (node (lf 33538661834773) (lf 16443662515) (lf 878301994572759086) (lf 12818284564))) (node (node (node (lf 9740205138888510980100) (lf 1044956068956667912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 516143) (lf 1958079) (lf 117660831187030)) (node (node (lf 12550643867) (lf 1098993765584617508) (lf 12550643867) (lf 12550643867)) (lf 1089990970752647314) (lf 3506497) (lf 819754091852234792)) (node (lf 1035927981531652258) (lf 1892455) (lf 981891930814890000) (lf 1116991671688233012)) (node (lf 16376070325) (lf 1135043461982863588) (lf 1116988376039227438) (lf 105014501015590))) (node (node (node (lf 5301739535) (lf 127550328635404) (lf 5301739535) (lf 5301739535)) (lf 1663171) (lf 3162371) (lf 79171279978512)) (node (node (lf 270359) (lf 990900780813303846) (lf 270359) (lf 270359)) (lf 12765696389844703002650) (lf 3473755) (lf 105558753935400)) (node (lf 10994736881380117200906) (lf 108807751456828358694338600) (lf 864780749122306076) (lf 963875879145603136)) (node (lf 9076653869361651925142) (lf 16577781975) (lf 878304194132918326) (lf 909835989198389318))) (node (node (node (lf 3422724115) (lf 1098976173398310932) (lf 3422724115) (lf 3422724115)) (lf 57729259986953) (lf 3375389) (lf 85769423487004)) (node (node (lf 2214830097) (lf 9002902921859335503928) (lf 2214830097) (lf 2214830097)) (lf 1827035) (lf 3457393) (lf 810743596075876398)) (node (lf 92487031319405306755432466) (lf 16040943823) (lf 107215269134376) (lf 860278797419986952)) (node (lf 16711622839) (lf 8389615707) (lf 107214866645050) (lf 74770817384456))))))
set_option maxRecDepth 524288 in
private def p13531 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11d403848fd91fa247e282838c88ff136c23f4485882a121428e4425805e24ba1c8c44904a50ba606082e887170e44212838a91fb0404421c45304a511d623a84be8a4f12fc275830c8a4b1154129452381aa24c41864505896a1412290c30d0a3f13ac281451b82e61d0c381835b124d146627384d50595117e27c84e48003000422f451586720d82287c92b01a901d603a895c88ef01c41c684770a09142619c834884ab0ffc12a4507811a0ea40c744d38796134a0f0c24503c10d7e13f835e81a3040c0684501802e23f2184c44d061108e611c892285bf0be416f411d80320472276c23f127d1386050893a898708e449a42c782320b1a12ac2f91251074e19a88428253046409441cf847209520b3c23f02cd04de11e81d28237046c09b4169847e05a20e6c23d039d05fe11e81cc82cb08fc0b2412d823204b2097c119025d047e08f817e898308e448f425184720942127c239049d093611c824c85c30be4170429f85fa0a7a25ac4c3098112be26184ae88ef130c23b40e789da039a241c4ed090511d62768474892712d4249400189c2000227fc50109fd133e28084ce893f140424f44d58a1e135227cc51b0a31137628d84dc8997146c26544658a42119226dc52109b5134629084d0899b148426644b18a4212c2253c521094d13ce27c850688df1424237430f8a2a0c3a17dc51505f510a6292842889e3148c21444878a4e10a2232c51f08510c3e278830e88bf13cc18740e7890e039a000c46500010bee22f8000842f08ec10b421984760862165c2fb05950b3617d82cc85430bf4150430585ee0c12183c2f7060d254e084895291c7090c471425b8482096a45ec2431179257e100894092bb041c185490788aa241a029c36900a5240611d89008da30bb4368416f848e05ba156c30305590b9617f82e4852f097c14b429184be0a420f1c24503c50aee13082ba843f090c10f421d848608720a1c121028504fe090813e828b04840a24189824606220c6c12303190b0613082c0827b048409e427784ba09da169c30105a5077e12281de8323048c0c8418b8246062a0c7c123031d09d612e82748527097c149429584be0a5215fc261057d0bae17f82ea85cf0bfc17342e985fe0ba20d6c25f035925560ff8954928f09844a340dd824603720a0c351028112b625684d789da135a254c50f0951256e05f80d690ef01fc011485d90ee21724acc0d701820bba4abc31f001224ba4aac24507b202840ef495385ee115418440478216251443d804700212546113894a857b098415e487785860b2443b494f8202089c05a80d289a7113417d82df0572136c26e85210a36138c269830901be0b2a4a6c44d100a040c27780d3090b130c242494b821221e216fc0b908060ae416f491b822202c2471c40b043d0c3617b830c83bb091405081dc91b3139c286c50f0a19201617b8103061115ee2a7857f0b1e20142bd46d782021b5c3758805844e21e23fcc833100a033c3fc434986920d8223ec891058a246a011c023012611f413442bd87520af243dc0bd01ad217643d82c511c50af604682bc908b2174162884490f30bdc22a83091242094a42bc87910ae033c46c4221848608824a4c0e901de02c24a3c2ff06020aea1a7c34f069a11020bec11f02f9251608580b0917b102c110486f90de0b1445e425b88b2096a27bc26105790d7e1a0802d06be010c27b846b89c211aa0f0c0a103c1250e0908349027d2506120811304b5132602e823d06f61144492838f0937132424d493f80ba05a2111c243044524f6121840b04451ff622183af0825057e197835e823b0a04197826880a70474029815e898b138426242c7810200840da82c70ffa11e623c809288f7138423d493b8246027c0428143063a063223ec4c7096a11f2233c35108cd24e604780d2926f0dec11f805d02cd24d6224825086170bdc228830a8947145425141d1847a0742483c239120d0506090803702da0502499c5210935034617b830b01a224c627284818a361202203c4c9099910162038405065924be090814088cf0484233492d8482096a1fac33b07ea0d82495c0e500e124a605b82e0924f0dec1c7492586f604cc0b4492385ee0424483830b124312fc275c4ed09d5241e08482549203100c05c821681bb0ea4046818c81b7036c07480dc91fb052409580418082145e24584698a2e11a2477c02d008523b60148042915f055c09548a1823200740974843823206c409747fd866a06d40974479891e13e423c474b86060e0c15644c98a4213ea230c4610991125e28a849689eb028c07d44a5868209b2231c46309e9125628a849489331294284849880eb01d4372c4e908e7140423940a5814e029400846d5813e027400846d1881203041734467806e050a129c23904a50f1e1bd845105f2041c18584e908ce13fc1c643c1878e0c541e041eb83d607d40f381f30da907ae0f5874b03d21b920f5c1eb03ee1b423f8c299120106b605e80c10529066e0908009063e05120cac907036222aa095c1190255006e0ca801b033622dc0cb88f2832b1fc40d58195035222920cdc19b035a228a00dc01b0fe31fc40d081b111411fc6457819d11dd006e45388ed034a23f200ac031006603ea009c0150036004c00b8842803700543fe801d0fe1005600a801b00421fca48fc10904a1) (q (ReplayFast.packedGroup 6 0xef401087b30f5a1e9c13d8029058e0b9c3d482d905ae1c84387872d0e5e1cc40e281c70a321e62173c3f7058f12b419e80370f5a1ecc13d83bd0f4e1e6403f8023058a0f0c1ce87ae80530ef43d387b5006e1eb43d9827b058e1e62010c4ad006e008401487e50fce00dc1de87cf0e8e1e243d08281058d00a601483bd0fa61d1c3c7827d0fde1e8c163c2c910ed00a613d80290e8e0b1c1f2835102ae0b9a1a8c025094a04b2173c24504820b6416b87210e1e1cc4397872d12561dea163c24504820822146c2c90ef500a613d8025086210ec1fe80470e8e00a401686c680531e441f3878480430a341d584ad006e0d4401087e500520a043e587e3091e1a12014c037058d0086010827b04fa0b9a010c24504820084173802902aa1d1c4808784804300b438580210fb21fb4247c3f7091d0086010815300850a36256828d0d221e8c385c27d005a0094363c15700851a4601b87a08d0b00dc3eb87db04860914120820d0e2a1c2c38b81ef076b0b6402343938f2a0a643ef42e78e8e1e3a146c7470ef500a613d82cd004a0cf408c843701e60914123812d0912122c2308463076a0f941e083c3083e0c741c98323073a051418782e700520014017826d052a0a343c544ad895a064c1de87a70f32067c3d542fb85f611b402d44ad832612b41a8819d03461e7a1a8c3bd006e1f541a887d30d0a055c3a387828d0b0094095848b08c60ed41f283c1083e1f42256c193077a06940da879c894b122c23183b488f7090c1228247027a001c0c88479863a04fa1dec243048a091c0c58189063a001c0a24351848609143e784ad0fcd0d0601b827b05020b1a19dc037048a091c09e813f0e8e00a4002831b0f121e2c149827b053a1292166c037048a091c19f8341028a00bc3c442c78e8e1e220cbc4550471024e28b812a806f09141238351006e0512048c245048e250a040c79b059a020416487c681031f0c04087a50042024c0cb8193058e122424884a308f602441de833b036e0fdc3df87b9044e047c1c98691077d0ef6040819703261e9401082c7092211ec04880cd077a0bd219dc2cd032e0b143e0868503710b3604082c7032e064c3d2802108f10b1e3d28021032e064c19b812e81271efc3cd824301d603cc12080930f721e4c06b80cf059a1a52049c6850f821e9416387c50662065c0c9879b004204bc24882c501250b1e16383370f490b1e3d2879b0042065c0c9812f09220b1c3e3809306761a4620f87c2812711ec049433b858e1f1c3cd833b058a1f041f9839d077d024e0498081810201fc3e086850f710b1e3d2819703261e6c010812f092211ec16387b900fe0b24049c7a50042065c0c98092858f1e943cd8685058e1f02342c243048a13ce04683a90321135e1b78374895b0e7c0c5448d844e1c7a237c46f0919123e20f83c087a71a1c34282290d210ed613d834102bd065e12182450f4a065c3dc818b01ba0e7c3e0879b058e1f1a0ccc12f076a13cc24741978f4a065c0cc87bf048a090c38582cd841a1eda0ccc7bd03ca1e9447e83e503320fec05782d70f361f143bf80210662055c1af86c707a6026c26b84ad05991ef612081990f7a24d449c87c705921e6a49cc6c503da1c8a49ac19904821ef43d288fd0f360fcc16b87c502aa1b0c36386c50d9224ae1e9809b0a330b1428c895291fb06641228241008e08243de81ef03e21b0a0cbc8fd0f7209141208197034a1ef448087c6833323f43dc81990f8e069c3cd419991fa1ee412282410f3606643de890187ee082247ec243048a062c1cf879b0f8e06d43d24747848a091c017813c8e870dec1c64493892604aa1d1c3a70745105620084148087010c28b812c8e7f032420682e6842f02d420082168a230f840f144d787a6026c09b40d5845e035205dc3cb0176144427584d7061a037c165473581520b4a05dc3cb07d5022e05d80d6810f022c04380fa8e6708040584729817e088a242c09b0909149608485248e3b02fc45e4473816e24e21b3c05908e501d6232807486cb0d94188836680e31b940384713899e13a2381c17b120112161e981d081ab02d4200848501a9117e22f830c8d9b24cc0b2468f81920882336c4dd09c9094e12980d5090612fa2edc49304d1143e05182d2808f1cfc023850f021205d43944503871a140c27583048bb30dec492851b89360e32287c7430a1e1cfa05ec0bb017a0042287c50f0e521144023830d0472138c274893309fe05cc38186cd06f6146c493814f0e6605a415780610e69143e0ba804680eb13ec1c64049817e24f2023c73f0e86114403a850f048e05c4366872905660adc181806b0bb6176411c81e503da1c4c08580a101f602ec4a48049008d143e381873f0e86114433681070d9a24ac4ae43db87b61102240c28b06fa0a7a1d1c3a3088111de1be816688e701741bd8476872308d41c840758cda1a3c39f874300b203fc228895d00ea1394274803b090211cc28789350e5223f411c82270e8e079438e8949127924d607f805912ba13a4239807100ba05c4381492b89d213fc23984e3126601741bd892709da054403948fd846a24aa27ac30109e9148627c84b8898f14841c6447588a623f2072c0e508e9124e24984c688e324cc238493188060a2c17042a180c20a82495c10110f124a620682ea924702840ef447584a6) (ReplayFast.packedGroup 6 0x226a28bc6d51235011600b80450a2e04a2040c081066e00942ed43338666231238bc885058622022bdc57b0b1e04242bf47138336030a0eac1bf03aa06f236bc7130dae2054405814f10191b5e36b8155028e207236bc6d710591c4e3898159029a054c44e47138e26225c0a888ac8e27055c0a488d48e1f0d3449746d78296205a369c2c9058a240a30dc61b10060b0c404461b85920b1441e460f858a22fa2fcc67b0dae1b7a2b0c561106a203c0a588188ac3158445a8151113115860a4815711b50d161a2833906c513d62c6857d04fe164224bc43f08720b6c28784f504c2125c064837f0bf2186c30789510ac10996198834081270a04132827d012622e401ec02b0079143e28782da88c71b8433e82270db10ea636986f908c61bda046c3a90119011600b80448a030abc28040a38162028c16d435786ae0e3a24bc43f087a125a385c2c31119073e22981ce8dcb114c1c646d18526147e28f838a8d8f09f443046a782460dfa1c4c45307111a8e21784390d3b0eec1fe40f7837a030e061819080af03bc07b80570da9148e08380590a45061621a842f077210840c282f08d3708ac11686a68957127c25540d58886035234cc36b06e90afe1b9832c80df01bc1864253889a0f2c129408d811a0afa348c27d105d09be13780388d1f08ac3ab40c3887e10f404280c28d0b0c8419383848a331464393875504561a8a01bc44f006d029e1e583cd0ea1018e03180a70071149e112823104661a72290c231044a1a6a28cc5190d1a089c38d45198462089434c4501863e1402150c357107e09f448941df830222f407781de84d709ac18687130541142e18e83230709130617e8445080613020c2c1850d1d0fae221810307d514061928384898b02fc0c0822087d708dc1d783eb0619130626e84f0895b0d141b0437f87020dfa047c3b1011e016442444a7824609841d4832c8307060c0ef447783de11da213c27d1171057e22683b102bd0fae27384e50a1a13e41f584270ff9117e27b82ea882b117c20a415f82be0c12174c2ed05d1129605481e28913026c165446386ae118a1c3c23507cd0cfe225838684ff0d5c084827e85271144182427f88a20a4a061c08901f5010606480c3057d00b600b833f04fe00b4020402f805e1222037c6e500dd125e04382be892b0fec1b24251811e253201bc251006e0fb2247c83704f6210223cc6f708f21b8a240c80d04fa22a2231c44b08c504de2858513094e12d409b80df04a10f9e4a9892107cd11e622a852707cd094e129830c88ef0f341f64463879a0e1e1c383ed0a1a13f2136c10d01ad03ae18a831103aa03ac0038190807b005c01e407f872e01fa0a2c26d0289008601084ac80470dec01143b7868a0eda038c10700e11186089873280c301842404445817224c2184c2f7061110c611f8924867f005c19f4217845e085a1c8c10107210f9e22a84c0877b11644af42ff85fe1b421a3c345068e110213ac39f036e0f0a01ac03504e90ede1b583390659024e140827d11c100f60a48093007900561a7801502850c0e181806501f50e4e11282270d150dfe1bf832c80e30174038895c85c70154171829486d3043c496435f92721c421a8c1d50411010e0158042868300ac280433f866222ba19dc451098d0c3e19888a081030cdc040425391b20fb2076c0ed01ea0bfc12942e780c211da166c10305270a4c18642c788a22574149c51f071d0a46229824e851b1484209426d873a251a129c0d705e1074e17f8303038f0dbc14840e580b203fc222823501ca094a0cdc40d0192088a0afc8d907d5051604384f6823b1024172411b815a02ac07d411985de030417a40f98216035a075c1d5028502461f1873481030094097407f8106067408f812f0946122201bc4b50a2500be24a811a803302040488018805303e407580b080330064010c32f066e1eca00cc081095a00640108747006e1f943c7827d005a00941228247027a04fc23d800506360cfc3e987cd025e1f74244820d092e1184029826d0fd60a7414940218102006401084ad086210ec01483e500fe0ff419e83bb076e047401b8245048e066c0908351005e00ec08c833f065a0dbc1c9402f806e09141238789005e0514096c31b06e904760aa81570e8e1e1203fc08100fe0f9401b8245048e1d1c09f833f0232055c1fb87908233009408c407f87ca09141238747027e0cfc01b802500fe0466096835109161e24231828102bd00a60408019095a00a4012807f025a124423584c502320a0408e82c911de1a440404119895a006403f8747004a04b424884c5006e1e2413d828d04d101fe012811902ae1d1c23d82cd0f060e543c0807f091211841878369067501fe0e98786805302041a08081003200a4122824702ae04fc3a3879106220c741df841f0f1901f619e83bf06460dd2014c081003212b401b8025025a1244262826900fa1f9c3d0833d058a1f843f1839d005101f604084ad00320094096849108d623bc3a3879100fe1e32011c743093613b200cc7b100420064122824700461ed419e807c80471e6425687b3006e1eb413d82c9048a091c09f831d004501fe19e8245048e01f620f8479077d00a620f83be8047090c122802300fa01fc0c887a680330f9401b87ad0f6608143d487470efa00640ac835e804312b401b82450482))) (q (ReplayFast.packedGroup 6 0xb5415b423b853a169c280857f04760e3417e82f90806121c29e863704aa10a427884ff09ba0d5c16f861d05aa18fa243c40305f214042bf823b071a0c1427584c1090e0dec2d682b709a60b542d844c187960f3428f83c70a6d0bf632185b50a7e0b9e1bd8566853b0a7415940b98a96169c0b980b905270de41be85bc81730bf42bf823b071a02e432186450b6a0a4c27184eb1266104c24381750b02252c10882e68827097413083cb079a104a05cc0b904760e3429e84c08b4f15fc11d838d0c4a18ac317862905ee134c201859f060a0f34275848706f6140c2d4454b84ba098415780650872143a1c6c64b0a9605d42c0895309d213fc22a864f0b4e0e322a5c54b0c96041c32785a70675019612e825f00c916e622688048aa7140c2a9428d851a0e42135c37d04d514f612e826107960f3429e459f84ba09842f280910c4d14de12e82610a6d147e12e82610b3e02442d8449984ba09841e583cd0a3d112610e821f01d210ac49644138c7a02442f5439788161082029c39700a5019603282ac84ab0de41bd862b0a0216e2106c37b0c5d06ce1458254823f0ffc224841281eb03d422040538106083408f849900a502fe05f821c834306cc0d045c192ae0f6a2d3c37b06f218c428085c0899f03c4267459787a61602256c25f04c212b22c0c6170c26140c2d3837b06990e3e1ad838e8a0705cc281447188e206722adc55b01ad05460a881570e3d14f62f780910c7d14de29b80910a7915fe2bf864b08a2193a2bfc44b089a19222b3c1070675156e05f81908a4f043c12d451f8ab602442b3411d84be098408e4503856614061c1825d04be01ac15644f581b61592267c25d04be0ddc1bc82ad0c49017e12e825f00ba017c26744ed80d61d2a26fc5e7012218ca267c6250e9616b2246c3a5057506ce11a830083430c04293848c833f067c0d8819c833f067c43881a110d1067e0cf81b311490db620e8419088100960fe81dc803f009400f884e86d70dac1b6844084d30cdc13444938d561d8c3b883870eed09a6012849304d1019e123806700aa03ea253c2370eb112960f8870c88ff0f8c2524035854600d2238c1a5036206d443e419d833a068c0d788f2833b22240ce887e888b0b2448843db87b2129a1b3c0ff06cd0f4e22d84f4805b055c016430187a6149c34d869485c30c041ed429f862a0dd205cc28b080602e422282e109be0384267829e85c30c3433682e088df0a0c156411588b60454496416586f604cc2378164880f147c4ae40d9880e0182060c0c105da0362237c4ab03990ce60fc890680e704cc02e837b09da11c403942c786f60b1a199c6d30e2d05f6041817c865f0dbc14a431b865e0cca097c01d025e11bc02d431386720dd418d831306c10c96190831906c1074e192831706e902f605e80d6825704ac0e987e882570a643cb402f805e04aa239c47308fe0b7a063c10d01b1031606380c489eb081c4a043bf86320cac1df40c5818a0042005c00b065912b620482ea884f0324494417d872e05f21ebc3d70502109a1ebc81504f620421eac3a30315066619a819887430e941d0844087370e6c1cc84408473114c11c436987ae0f5419642bf86e20afa101c45b04060da2253c1ff03c1126e1ac844b00ba249c24d84308017002c14a44978d2223fa23cc12102dd0416082875088c70d6447d443f86f60e3424d816886af112c1ab443d814202c2217c379049d0ede10083688753044c12d424f88a6247c12742cd88a20b321c0c11904da0bd2174c40905d10dfe11f85d8867f190432282b90c7109fe0a58184808b01e40224185923a0b1444940c385860b24061814b111d060e061860f10e1030e16182c910d9024e1ac833e808b05cc022843f086a10f4217836b0126030c1578501070a142c34283b7069e1b5a061c09306e605cc022834505621b5c4ab81828127044406181fb04fe0dcc10284ad06d601140ba806d08721dec15880770702061421a842f0872108406d83b90a1e125c130809306fe20fc3fc835b0ad9030e0fd827f06e6081425680450186107c0e740c3822205cc157850b03f601dc0de871312b6030a1a6c4510a0509fe0b981b6839f1c9c2ed8157029223920c1c3830872048438781b706fe00cc0c141b7869a04fa022c04502ea0ddc1b58373039e0d1435181b705620e040df83b9065a160427a8594839f011415781bf077204441b5843f086a10f4217843902e601dc1c2834f03c2073c06181b8839f252411141458e66073a022c205008a0ac41c0877b06e60dac0f28175087207ec0a280db030b107c0de84a70a1d05161bb81b7028a238c0c286a6836f160c2cb85930afe09fc2c7414586ee1b74231872d075103de0c088e2808b05cc157807700f6142c022895b01b6107c0fd80f6808b09e40ba819300da10fc1bb8479083e06dc47182d5028a17e443780450ff219f43aa867e88f307ec389446388f2118c19d81970dc51b7636e81970dcd1dee15482b086970d2c15483848eaf0d6436847558e5a0cea3a8c73310851cb608481030cf111e639684788e8f1fdc13d87fa8e6b0a0413e89148e671414372472f853222c2389c435085e10840de871305e11cb6396833b0cf91cb619d84750dc11c9e40d8813029620fa38fc8530292216236ac7f502961fea0a8c85302a2212a2edc8c102a2) (q (ReplayFast.packedGroup 6 0x16da03fc1230129013604d80710b4a170c0598551020208d405d8599017212fc25b8483096202dc2d9804d0b42085c06c81a700fd02de03885a5020202e425c84f9097e120c25d84a9017e08d409080b707fe047c3fe80d30b7e069c1ed82d70b3a12142d740d980e2253c2d240b38136048c059809583ca025405fc0710b4a04840fa81e70b7e0f6c2ce40b38b8616ec05d859900e2169405985a104520a4405985a1080201c42d2822908a612e427c8411076616aa05dc09b024606f204dc0710b4a026c2e180bb046a08a42a880b30b4102ee2dd809b0176170c1d580710b4a114c05f85510166168420084110a3a12d414880d1824607940dc40bf8136170c1d580710b4a03442d980bf023d034603885a50b76026c2e183ab08a601342d08401051902fe28e84b5072102ee1958319078902e603885a50466048c09084c303ca079c0ee859c8167048c05f409b813601c40bb409b8b76026c18c8121064215c403c856107e60d8204dc3ab00e21694229812311c616841128599077616fc0dc81e503f616742b883cd06b20fa428984b5120e16da047c123013501c6091812100e200942ce407187a601c42b885bf011e07c42dd832508c501c610085990b7601c42d085bf02f615c4047812306b2026e19288f0811f023c03885a10656048c18c809b016616642dd857107a607f42df83250b3a0d640bd83c311ed02ce100809b80e21684091809b0b3206ec1de85c3045e154410183be813701c42d0822b045a154429385c2811f048c1d5808f003602560dd8598811f023c1008598811f0f4c2d583b10b7d01c60918071043a03a410f842b040224b2038c123017e154419583190b32238c10e821f0b8603a42158237125a01c41e2807f8246067445b40718b320ebc10385be809b0324026406f8246238a032c731032e1c82030c1a50331017e117872a809b048c2068220807700ec11982310d5d00ee39d82350d11007e375867b0dbe0e1c378400f84fa09ec41a4009840e149a001c0030c6e018400f40038012065c0388003001e17040374003809a00240848453049201c40bb800300ca0ddc263400380e20134001800902120c2c27484ff08a6017c01d838e80e3000c13c8070809b003c0018279009a0f6c4ab80718a0205cc15a406f8012164c0f685f280bf0024007895707b6013422a810905ae000c2b9858904d61612026c0090b1e07b42f7404986f6036437240098b2e003a001c049001e00240018061009a160c30e8597001e07940f981ed0b92178c4aa80a1030225142fd89510ac50126030804903ca003c2c185e3022207b42c0845b1259012602f800f07b2079418b831f00c2160c30e895503e604242e481810bf60d8c02488790452188a030c2d9001d017e0f2800f022a1602024c4570d3900de14088ea803f098c30e400f80de003c130825f006e182c213801f00920cfa00fc00f003e1904037804984c60b54310401f801e19242bf801f00de00dc305838d0796012418280bb09ce079426a82cb012a098c4a282870c4101261e5826104be109c32283ad076219442eb840b0e3a13140bc85f301360b7c26c84d1095e138c0e88953061207942c080fd04b5007e0078649001e098412f80370c16109c322856f016e01bc1c6844d100a0bc427184cd0a0616f4030862f0a96151c02f8059058a0342007c1d3001e00dc03882f10092181c1a6837b06f2007a038c25d04be098421384ad0c0e03c41a6837706f20ab42fe401f8bfa14042d1400f83a6003c00f807f00bd007e18b840b11c624f4074808f0b020474037838d082602cc210842d003e01c2059c11d062e102c471893d01d2023c2c0838d0652097c1e1827501ee17ac0f787f110b501fe18b800f0816238c49e80e9011e1604024806f071a0ae403f408f88b2096c13a842080ff0974130807f04aa18fc2b58091020217bc0f7814480ff065c1a681ef0475007e321819703ca07bc0ef85ea801f047401b860300de00dc194800f04ba098402f82b9003e1804048819080bf097c13089170532218a00fc06f071a112c01b825f0572023c11e83cd00be23d448588bb003e099c03f405f85f20b7414585fd0a02017c2d140718b9e01c4321408f84ba098430080910bbd01c60fa815e80df01bc31d80370bfe0124037863b006e17fc2b28637020618e419d84cf127901be01b85ff071a110c207826104be109c31a83ff05f20a7431b82ef09ea16e427184db0366189428085ad047e11941bd863880bf0dec03a403b852608342d4403783a60e3401d805f00de05d42c08101044e07e44a5853d0c920d6401b406f807602e413082ff041605d42bd405f8172098417f838d0ad6153c226830509d213fc2b78359124e154a01dc0b904c20bfc1c6803b0ad61594295844d020e0c3427784b50932017c2ab815f03ee153a02fc3bd0b020ce42a7403b80be1604113803b071a01bc2a183e703f214ba037c26100b2211202fc03b017212b4059838d06520c5c1de83c300be150c299822b04a1017e28183bd00b2023c2e9859b00e2175a01dc0b9095a03c407780b3071a18dc29d805f089a040c291805900de089c115803b0b0211842e542fd88960d9a14ec38d04ba098414e42df8572122214ec3cb079a137a11dc37906f6167c280851e817302e41c6823b0c72192432284d30c82) (ReplayFast.packedGroup 6 0x235c05f817c811f00240418073004a01342f085f108a610fc070809681070024005800101061cbc4264083809a04d4037800901a6002c1748073004a01b402e8001019a0cac091800d022e04840a3814b012a11fc04982c1064a023c48688e910be020c0ad801d05f5025602685e10be20dec04a409382420f6a039c05d009a024c0ad800900da000403780cd024604840398133119a226442a817b066e04ba039c1c1004a0004026857d0b220dec12781e700e5024e012800900ba000403780d3009a08fc09181211192239c3e481330392070c2be85910522002c1bd8453096e0ba423284030b1500960ba80098012034c03780ef0a4e0174000804d024604842c882010baa009404985f0804b0094077400981de0094069806f01de149c0048577040e00040908325015e1582004c06f01a603bc22c809901360edc02680d300de02cc2ba849b0012011a059c05d00020134091812102f61c0c46684b3026613ac4ae858c813701bc06980ef021e0304293805d0002013409181210b16080409980bb0b99026602e806f01a603bc2938001009a048c090852d040200942988535012704cc05d4075879601d202ec12301a6238c049853900020134304837b020a01742fb40938246034c47186050246034c47181750bee252c000c0010246034c47181750136024c04b86090c2a08942ea80d1032e191a04bc175009a0dec04b80990165025e026837b024604840a281e503e6025a059c14506761842005c00301a601bc1958319064e0c840d6800b05da031a049c04d000205d4059861506f6026c04c80e10246048405a845106fe178405083db03c618641e48092816b00040ba861081670134084864706f6092c070809b01a6048c471804d06fe038402686e509f624cc0b3824b0212038c11f8123024218142f682110142078c1e480748137000406981750246238c02685910af215f41bd82250aea03440a281090b190266091812103ca07742f081e90372171a04bc1dd00e7079409181b901650006077800100bb013409180d311c614e43048579004a177424d83d30c190006069806f01de11641db80ef00e600042c8805d004a17c202ec04d024604840bd8133112a06bc439400181de034c037852700e6013409181210642000429680250a6a05ec0998895036223441fa80b5119d0006026806f01a603bc08780c100e6000401285e9078e17b2000c04d00ba034c037852703ca05ec04d80b90002162c1e3858c800305ec026823f0246045c090813308621eec4638895093a12840ae815b041e049c09284a901ce073404c809707a20f3c00040b9809a0174069806f0a4e079406f80b9026610c4255817e81730f4c2ca409b879a02e404d804d05f2126c2c540b9809a100c10881650b15026e1e6844b009a0dec11f846509f61d0a039c04d0a6217540778575004a171424d83d3008d01be09180d311c601bc039809b0c0a04542b4409b813601cc037812301a6238c304856d0456054205ac35907a61522039c0730172184204dc11f01ee0132039c06f0246034c471809b023e115405a80730ad902d6026822701ee1822039c04d06f6131a037c0e9020201bc039894b0bc101ce09180d311c617742ac80b502ea14d40a785f080df040408f812301a6238c026812100de252c2fb81750a7218242bc8073026613240ab889880df040408f82f700de013411f812302420364466821302f604741bd837d02c605a41248525097e039c0e288d3009a058409085d50c5a08142c88177064a193415788db06ba187a0b4c0d30c2a05461de85d4823b048c09080d9119a01bc10a8213009a040408f82f7047e05440bc8169023a128424f80e7039610a20bcc101023e013402e8179067615120bcc175017105464a5810081b304040a8894b01b10546026813302ea15342c8852d016a053e2288522823f042408381030abe05d4294411d88aa1134228861507a61932080c0e90bda15a4080804d02422154099858c82030134323805906f615040ba84750c2103a6026802501d218442b4864706f611d2074c025129602e602680e90abd02de08180f680df02dc026806f0b1a16440ba81010a5901be05b812301a6238c05c86050ad201bc08ac22b077a1742037c12100de232205cc0b70246034c471804d02ea02e4304853902030dec228851b126d02e6069804d024604841e983bd004a0c9405c8101026605ec46341018bea04042f8835911d104062ac822b0b8902de02680b70abe1844074c10301ee185205bc0e90202089c2a682250aaa15b4026837b0ad204240a281ed016e1562080c0e9009a0484464889f129615a42c680b50202051c0a5824d096e12f425884ff0432191c211892681ef0dec19d40e98246034c47186050246034c47180e90ab903be026816102ed03a609180d311c617dc02686090af20dec081830b059a065c271814f0d99036602681330af9034e18c832706e902fe0d18874817705ec46640b98a6201342ea80b9008d00960918121004902e624d85c480df16340268123024204cc01285ec809b01340b9804d00de0aca05bc1fb024604840ee40b38aea07b42e2409b8ad2089c302409587121414148407f82a21b543f9407183c60822037c06b070611e2026c1230136013403785a100e206f42cc407180fe01c42d2822507ce)))) (q (q (ReplayFast.packedGroup 6 0x19e07a81970da20d643b2401f803e073c0cb83550e0a1d8c0cc869e803f1d3c35487070266215a004c0a503ca008c00f814303f606f404980db015602b40a68177048e049c098846702d603240348421085a0b4c06f8067065e066c00481970ce21d8c3b2875f020e0d6412940098ec21dcc0a287710e9e0d64004404980921d8207ac1970ec502063b081450ee210bc3b6401f829a02940c98023015e07940fd80db003e124c07a83130102073c23382a0810305f404088c0829b081405240df82ee062c15940a5804602bc0f280a502d200cc1a8814302b2073a052c023015e07941fc83fb015a07fc06d81690066037c2108435086e102c05240df803e00cc0e78021036605b40b5808501bd01263b887070ede01243b6412782de0aca011c201004501be04980d2804705d40b8812703fa008c1e980ff04b2095c057800101b6034c0a683730842032c219843500de102424682d5059e0d941a9414d862606e2093c3d302e209640ba8257015e07f41208127029a00ca0dcc12d027e073a011c7110e6e1bfc36287390cce04cc228802282b30a1424a412783ca036c01980930366034c0ac87f9038206e411b8127116606d40a488dc83831bbc37583eb0de106e63ba86730e121de43bb8359058d06ce09f803100d202f207fc6cb0d92196417386b281ab19ac34687450e3603fc06a41b1811a066c283410f86b20e2c27e850d021d063628580be80c310cc21c843b00c10226044818c831705bc23384ec81b3091c15980d909d9024e04984f281b30dbc15380d881bb090401980dd029b10840a683a70315037606e800105e210640cd808f014a0a9417541598d5a1aac34986830cae126c33d40cb827e02f420580058262006409f813d006202f400280070195054e0a98159118106be3608677044e1b0a0c2c18505920b0c44740ef8e6a123a076c0ef01d906b616882cf05e2102402d82ea834f19e402c865c834b039c0f040d580b203520d1c65f0ca6198c00e865a8343007435e40c7818e0aea0cfc6f90dc207d4364414b810a063209dc0e70276078207dc6c90de61bac33e86d90dea03ec0a5416f870601ac0b7414f829e06e20cec19b0e520bc20ccc37b0599064617a895901b505163548761044e1d6a01dc03b028a1c8a061c0c3030505fe0bf876a830302fc08f417f832e1d72061c0c310b905f607a849306b2007a061c0c304fd00ce0cf803282f7106c20b810482871b7c0cb86ea810b02140a141798d86065c364411786b61b42044c089010a045c0c541698e6e1ce411c8722825b0c44096407586e601d20b3c45708410416122810482cb011434c416386e2039c02280cc80870c74021415d8cfe1bf437b801d0db5056e191829e82a322ec14c8850816b06bc05a40838002020a0a7c39f0135053622c839680d30e9c03440bd826202f20a5c22b08e5051e0a3814b046608d4345412f825e1a1c0fb86a482971c9411b86a0828f1ac43b482310e8105163b382370d3d036606c80b88287022405c4137826e050c392822b0ea5050e1c982310e3104de35083930d2d04d6347804680bf017c38a400d801a129a075c0eb0379018603080ba803b08bc00e412f83e607e4023412b825604bc45a8153106904be0aa8159101d04ae47d88a702ae20a2093c7ff10ea05244354125803204940a681470ef9049600c878502921ea205ec01901790486459883302ae243a034c21b01120642008c24500d2004405c808903c5036604780d8823f156c0de411d905624140ab88aa81eb03d43b2411b87be0d4a08bc243017103460f580d080ab0154047829681a3034402381f9094902fe06280bf037904560738922821f112c1f64109818e13da018c0310279041607380ba82071d1c14086c6820302f40a140fb820603fc32f40d381a60b2423e406185c20f7c03040f58d5a1dcc1c3877881df0b141648864810f021c27b40ed90920b0c42340e981d2201c13e888a81d30a0413d880081cf0f841ee806081c71e1c14087dc806f038c01b881e81c709ec13e882280eb01d41fe400f801e038a067c131003202fc0ed80cf00c1038e48482811061038620d80c481bf02fc0c640cb8812032a06cc0550529024e0cd808c806711c4049886a806300cc01880b881a71c2c44840d183d61afc02381ef0d85029605283d480cf029403340cf814a0daa066c0a506d90326052811a818f02941d040c5814a0e6a00ac0a5002903060528346817f02941d14087814a021a05ec0a5069d02ee05284408173029407d40b5819e04ba059c31d062a0d8a021c31506c1005e00b814900850296076812a8137066c0c840998192103439f82bd0441025e08580959292035a049c8b7034e228a004c44f001207bc1e681368007000c15f408f80060312041c003017901d6001836880e7000c28b40578006015a037c003080901a600180a48023000c008406180060cb202ec39500c1016e07980f4803b040c00e404d84920682012c337063500762238414801b089434d400b80d209ba004c44f08ed0006012800900ba01bc069804d047e048c090807300160ba4000857d0b2215dc2c5837b08a611fc04982f90806161c03a85948003034c037800900160ba4039806d00ba0004066804d0656048c006812101062324466889910aa056c00e805b08da128c047847f0582) (q (ReplayFast.packedGroup 6 0x3541ac8406800f006c0c78287000e24bc36b400d800a0ea4001400b800a06fa004c009034605741738020800700140df8003001a0bd4005400d800a06fc001831305ea0a1c006811d02f10036006812f02a61fe2006c0250cb1000e1b98005037e05dc001801b056606c41c1806b02de0d242708287129202c449e80fd037e00441448017025604dc28c830b09d213fc1c583590a42003200bc0170666050a001c177000a06fc000804700060a1c4a48285127a04ac09b87570a31000e1b9837102f21b2436180d11296000c08a8187035d005e0cf872d060e1394265829b034e005c4a581f5035d000e1b883730276000a019c1ab0352230a005c00b005500be0ca88f8805b02140c4402b910e22cc0da8910804b1b3c33b86c301ca1b2a00ec6690cde195400e8664804705c407f40218d6a00240d08674803f011c380868b0e7a0bf433440178d020164330400b8076002c01180d2802311bc159400d826a1a92005c00b06020134006400b809a017c18040098cfa197c37b86bb05fa1be2002c00907ee002419e800b07860e741cc83c106e2001413c8001056e05cc0ba820902f60d2c287400b8012001413c8010800b002419e800b07860e741cc83c10836105c1b882750002001428782b70156014c0ba8070800b002419e800b0786010c1ce82750782238c20d841706e20054057800103ca005c120825702ea05c407082b306ee0a9417282d503fa036c002801f0042073c0244021839e03ec1a686fb014e057a00fc1cf01fd005e1cc833d041205ec05081e302da05dc157850a802b107c03e400b8012002c008c15905b608040fd80ad00fa0cf4000841f0772106c00781650562036c0018173019609c408d400b840200240fd828302b20cf413a80af015a02ac16a800b02e601f4007c001082e0ee420d8019017a000a005c02703260cf4000817700da0abc03b807d02ca0dc420f83b90836036c00180cb00720d4c21d8087017201540a8801f00820cc40164009801600240b982b68013002c010800f00120e040bb400f801612540088015001202bc1b88017001e008420e8419092a079410483f10696033402d824301c603e409b8519032e0d341bd82630e09005e004841d015a002c24a8011002a02bc0f28017004305d415b401782ee05fc032806d006606c401280210365002e0088015001605c416c820880170b640578011002a009c055820904b205d412b800902b20a0c1598191002e21ec07c808305da0cbc078800b036e0ab200bc4190566009c0558209048200040f280cb05e2002c06e808f008e03fc064807f055602ec1e4810f0d1a01643354011802e05cc00882b6804b186c0c1885d004a00f200bc011092a005400480af03ca0adc0ba807b002e07fc16d401785620adc12280a907c60c0c08c8371019a0d2c04881b1001e00cc0324011802205cc0b880af000202b405580270506006409c80d8802307fc00b81fd02ee05640048015015a02ac16a802f00da02bc01381fd04f2079401b81690066075c000828300ee00ac031887b002100de42e81850c3609940c1402f848a00040d8851103c610b421c83dd0212000c04582f4802f091400481d903fa05dc1c082af06e2106420e80cd017a0e1200ac201002e0054004803f056d005e00a8495002e002405781e500020bd40a182f1056e05fc20e802f033605cc03d80cb0ac205140cb81170ec500560048037002a05dc141801905660bbc276819b01d6135a00ac03700120dc420c841d03f602b40bb824701be00641718014806f002401b803f821a022c000838104da1074022802f01e6060201bc017001208140f2802a805f09141b9816280570abc0a182f10336019c0404017840a005a00cc12702ed005e004801705ea07ec085808b02b6047a00bc017092a0024057800106e60dc420e8019004e004c0de803705da0b6c04681fb021602ac07c80610c36060c42e818501860b4c045811f010603cc0158025068609cc0c68161005d00de00b8009083a1254057803f001e0ac416d82a9054606b2007c10301de00dc1eb800f01d20adc19a805100da02d200cc009083a10640008131017a006400181d5017e05b409f405388ce0504082401780de014c13c8193015e004c0de81fb021603e4049808b023e117407980690c3603b4021801680df0564004841d0832014c13c8193015e07ec08582d501ae004c0de82bd01e6186c00b80ec80a709e400482f5007f064c00480af06e60dc420c841d007e05dc12381fb002606f4049861b01da005c0608514802f060c0c2802502ae0c3c00b849110ba11ac4768100807f064c000806d02e6011408280ad002606f406580930c362174015803f08d2122c0c18149025101261348150805b0d0401688de808320ec41388331042014c41c40238336023402040098012034c03781b1008200cc06d8023015e079404d80490a3206bc0cb80a48083087c10e83a50081029613186d10e420d641da40498092051a037c1fb00de06f204dc445110d0126055837306e201241fc816705ae10d421b8409018d01260248093037a0822024c00103f6039c0d8803311c6078c36481370a12048200fc86705322462004c023015e0794052814d028602b40fd80db037a024c0048173003e119c23d81b3027e04f4216831d000e143c04d82af0092) (ReplayFast.packedGroup 4 0x102400483ef024a115c1a280ba801b001403c8111087a05cc0ba8023001e001400982d700ee01e4088801d001a02cc1f98029010e034a006c0050019004e37386b70dd21cb407b400f80f20014088843d00320004088800500f205cc0ba807700460ac416b891b129200a4018800f05e20bd4204891b013a252401386d700e602cc147845e801f00a44a4803100520b5c1f28013004e1b5c00780b307e6021c0df80d301120084240801f00ba125a004c41f001100660b982630031008e03c80050222028a00ec01d02fd00861af81f303d21d2200fc8cb0292209200ec74d03da1d7200dc94900610066375867b0dda02dc35c4017837e00b40dd801b002d004600880b0801b003408e401781a205e2008c02700ad003e04f803504ee0c8402b400b91f222ac482888310b60cc405a4007834a001c08a4003800a0b64005800300fa0ea4007400d82a620fc0aa88128017002c19e82d907860f041d4841b02ee091c062816d0031002e16c800280130dc420e8074800f048c0674003800a000c143809680070034002800b000605c400380090046066c179802f006600aa003c00d02b604b4002800b000605c4089892d085a10ac00381130482112411180f11292052c21281e0800f0034189815b025a0014005800302e2001c023801f003a))) (q (ReplayFast.packedGroup 2 0xb64036891b087a009c0088073013a071c0278099001600340a780d0800f0024025811102e60abc1428001000a0bc417a8409001e1b5c1b9841d06e202f40658385000d003e03b800905e20bd4204804b022200140ba82d9002a0674006c43d002d0026002807902e605d4011800f0002004c00682f105ea) (q (ReplayFast.packedGroup 1 0x40888094800300240258001000a00a2000c009050a0014025811102e6000436b843d00350006004804b022201dc00382af050a00140ba800105aa) (ReplayFast.packedGroup 0 0x100060ada000c079000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13531 : (runProg 6 (evenMask 217) (s13531,get4 s13531 0) p13531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h34 h38 h46 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s13531 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z6739 u74 74),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R u76 Z1432 76),(R u63 Z3128 63),Z4492⟩,⟨⟨(R u1 Z415 1),(R Z7112 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u34 Z1834 34),Z3452,(R Z5071 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z7663 u46 46),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3830,(R Z5427 u112 112)⟩,⟨Z1262,(R u127 Z2849 127),(R Z4214 u84 84),(R Z5970 u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6789 u46 46) u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1496 u94 94),(R Z3226 u94 94),(R Z4580 u120 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7215 u82 82),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z2002 u40 40),Z3542,(R Z5144 u112 112)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2533 113),Z3881,Z5532⟩,⟨Z1295,(R u113 Z2952 113),Z4322,(R Z6134 u74 74)⟩⟩,⟨⟨⟨Z164,Z6882,Z164,Z164⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3263 127),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z648 79),(R (R Z7287 u46 46) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2135,Z3619,(R Z5223 u84 84)⟩,⟨(R Z966 u84 84),(R u49 Z2597 49),(R Z4034 u112 112),(R Z5583 u112 112)⟩,⟨Z1341,(R Z3014 u106 106),Z4364,Z6270⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7006 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u113 (R u65 Z1705 65) 113),Z3318,(R Z4782 u84 84)⟩,⟨⟨(R u15 Z728 15),Z7367,(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2319 u46 46),Z3756,(R (R Z5264 u84 84) u112 112)⟩,⟨Z1129,(R (R Z2695 u84 84) u120 120),Z4150,(R (R Z5734 u106 106) u112 112)⟩,⟨Z1392,(R u127 Z3062 127),Z4426,Z6578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6747 u74 74),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1442 u84 84),(R u127 Z3153 127),(R Z4502 u120 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z7127 u74 74) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1871,Z3488,(R Z5108 u106 106)⟩,⟨⟨(R u15 Z768 15),(R Z7702 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,(R (R Z2477 u44 44) u46 46),Z3854,(R Z5493 u106 106)⟩,⟨Z1282,(R (R Z2881 u24 24) u54 54),(R Z4232 u84 84),Z5994⟩⟩,⟨⟨⟨Z88,(R Z6818 u94 94),Z88,Z88⟩,Z1504,(R u63 Z3247 63),Z4632⟩,⟨⟨(R u79 Z557 79),(R Z7229 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u104 Z2009 104),Z3575,(R (R Z5174 u106 106) u112 112)⟩,⟨(R Z885 u22 22),(R u113 Z2537 113),Z3978,Z5540⟩,⟨Z1299,(R u113 Z2958 113),Z4340,(R Z6186 u82 82)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z6900 u70 70) u74 74),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1606,(R u63 Z3268 63),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u79 Z660 79),(R (R Z7296 u85 85) u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u34 Z2156 34),Z3642,(R (R Z5231 u84 84) u112 112)⟩,⟨Z973,(R u113 Z2624 113),Z4042,(R Z5601 u106 106)⟩,⟨Z1356,Z3018,Z4384,(R (R Z6307 u85 85) u94 94)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z7040 u74 74) u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u34 (R Z1736 u33 33) 34),Z3352,(R Z4822 u112 112)⟩,⟨⟨(R u79 Z742 79),(R (R Z7441 u85 85) u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2345,Z3761,(R (R Z5274 u84 84) u120 120)⟩,⟨(R Z1154 u24 24),(R u49 Z2719 49),(R Z4174 u112 112),(R Z5749 u112 112)⟩,⟨Z1396,Z3093,Z4450,(R Z6616 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6755 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1456,(R Z3199 u54 54),(R Z4538 u112 112)⟩,⟨⟨(R Z480 u12 12),(R (R Z7169 u46 46) u74 74),(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1918 u102 102),Z3495,Z5114⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z7729 u46 46) u94 94),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,(R u113 Z2525 113),Z3863,(R Z5514 u106 106)⟩,⟨Z1287,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z4242 u84 84) u120 120),Z6026⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6830 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1512,(R u127 Z3252 127),Z4644⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z7240 u82 82) u94 94),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),Z3589,(R Z5189 u112 112)⟩,⟨Z917,(R u49 Z2545 49),Z3994,(R Z5547 u112 112)⟩,⟨Z1306,Z2981,Z4348,(R (R Z6218 u46 46) u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6913 u46 46) u70 70) u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1629,(R u63 Z3272 63),(R Z4728 u120 120)⟩,⟨⟨(R Z693 u46 46),Z7331,(R Z693 u46 46),(R Z693 u46 46)⟩,(R u108 Z2223 108),Z3716,(R Z5236 u84 84)⟩,⟨Z980,(R u113 Z2636 113),Z4130,(R Z5640 u120 120)⟩,⟨Z1364,(R u63 Z3036 63),(R Z4406 u112 112),(R Z6434 u46 46)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7052 u74 74) u82 82),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1808,Z3392,(R Z4852 u106 106)⟩,⟨⟨(R u79 Z748 79),(R Z7585 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R (R Z2396 u102 102) u106 106) u112 112),Z3765,(R (R Z5297 u84 84) u106 106)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R u118 (R u86 Z2788 86) 118),(R Z4194 u84 84),(R (R (R Z5847 u106 106) u112 112) u120 120)⟩,⟨Z1403,(R u108 Z3107 108),(R Z4458 u120 120),(R (R Z6713 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6768 u94 94),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,Z1471,(R u118 Z3211 118),Z4546⟩,⟨⟨(R u15 Z529 15),(R (R Z7177 u82 82) u94 94),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u38 (R u34 Z1931 34) 38),Z3521,(R Z5135 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7812 u46 46),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u113 Z2529 113),Z3874,(R Z5528 u112 112)⟩,⟨Z1291,(R u113 Z2940 113),Z4314,(R (R Z6102 u74 74) u82 82)⟩⟩,⟨⟨⟨Z139,(R Z6859 u46 46),Z139,Z139⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z3257 127),(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u15 Z634 15),(R Z7262 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2084,Z3615,(R (R Z5215 u84 84) u106 106)⟩,⟨Z960,(R u118 (R u113 Z2568 113) 118),Z4002,(R (R Z5569 u106 106) u120 120)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z2998,(R Z4356 u112 112),Z6242⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z6929 u70 70),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u88 Z1650 88),(R u127 Z3294 127),(R Z4770 u84 84)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z7349 u46 46) u94 94),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u108 (R u76 Z2288 76) 108),Z3724,(R (R Z5254 u84 84) u112 112)⟩,⟨Z990,Z2665,Z4138,Z5662⟩,⟨Z1376,(R u127 Z3051 127),Z4414,Z6482⟩⟩,⟨⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z7064 u46 46) u74 74),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,Z1818,Z3417,(R Z5062 u84 84)⟩,⟨⟨(R u79 Z752 79),(R (R Z7639 u46 46) u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3823,(R (R Z5308 u84 84) u112 112)⟩,⟨Z1235,(R u63 Z2814 63),(R Z4206 u84 84),(R Z5852 u106 106)⟩,⟨Z1412,(R u108 Z3116 108),Z4474,(R (R Z6727 u46 46) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6742 u74 74),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1433,(R u63 Z3140 63),Z4496⟩,⟨⟨(R u1 Z426 1),(R (R Z7114 u46 46) u74 74),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u108 (R u104 Z1849 104) 108),Z3456,(R Z5095 u106 106)⟩,⟨⟨(R u15 Z762 15),Z7677,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3831,Z5429⟩,⟨Z1265,(R u127 Z2852 127),(R Z4216 u84 84),Z5978⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6790 u85 85),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R (R Z1497 u85 85) u94 94),(R u63 Z3232 63),Z4588⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z7216 u82 82) u94 94),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u104 Z2004 104),Z3553,(R Z5145 u120 120)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2534 113),Z3882,(R Z5535 u106 106)⟩,⟨Z1296,(R u113 Z2953 113),Z4324,(R Z6158 u74 74)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z6884 u70 70) u74 74) u82 82),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u127 (R u79 Z1595 79) 127),(R u63 Z3265 63),(R Z4696 u112 112)⟩,⟨⟨(R u79 Z656 79),(R (R Z7289 u46 46) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u34 Z2144 34),Z3620,(R Z5224 u84 84)⟩,⟨(R Z967 u84 84),(R u49 Z2598 49),(R Z4036 u112 112),(R Z5584 u120 120)⟩,⟨Z1343,(R Z3015 u106 106),Z4366,(R Z6278 u46 46)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z7023 u46 46) u70 70),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u38 (R u34 Z1723 34) 38),Z3320,(R Z4783 u84 84)⟩,⟨⟨(R u15 Z730 15),Z7387,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2330,Z3758,(R (R Z5265 u84 84) u120 120)⟩,⟨Z1145,(R (R Z2696 u84 84) u120 120),Z4152,(R (R Z5735 u106 106) u120 120)⟩,⟨Z1393,(R u127 Z3063 127),Z4432,(R Z6586 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6748 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1447,(R u127 Z3154 127),(R Z4504 u120 120)⟩,⟨⟨(R u65 Z450 65),(R Z7142 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u38 Z1873 38),Z3489,(R Z5111 u112 112)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z7708 u46 46) u94 94),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R (R Z2478 u40 40) u46 46),Z3858,Z5509⟩,⟨Z1283,(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z4234 u84 84),Z5998⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6825 u46 46),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1506,(R u127 Z3248 127),(R Z4636 u112 112)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z7234 u46 46) u82 82),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u104 Z2013 104),Z3577,(R (R Z5175 u106 106) u120 120)⟩,⟨(R Z887 u22 22),(R u113 Z2538 113),Z3980,Z5541⟩,⟨Z1301,Z2965,(R Z4342 u106 106),(R (R Z6190 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z6901 u70 70) u82 82),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1622,(R u63 Z3269 63),(R Z4716 u112 112)⟩,⟨⟨Z669,Z7320,Z669,Z669⟩,(R Z2212 u44 44),Z3672,(R (R Z5232 u84 84) u120 120)⟩,⟨Z974,(R u113 Z2632 113),Z4044,Z5606⟩,⟨Z1357,(R u63 Z3024 63),(R Z4396 u106 106),(R Z6314 u85 85)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1770,Z3357,(R Z4823 u120 120)⟩,⟨⟨(R u79 Z745 79),(R Z7458 u85 85),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2347,Z3762,(R (R (R Z5294 u84 84) u106 106) u112 112)⟩,⟨(R u88 Z1161 88),(R u118 (R u113 Z2727 113) 118),(R Z4176 u112 112),(R (R Z5770 u106 106) u112 112)⟩,⟨Z1398,(R Z3094 u44 44),Z4452,Z6618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6760 u46 46) u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1464,(R Z3200 u46 46),(R Z4540 u112 112)⟩,⟨⟨(R Z483 u12 12),(R Z7171 u74 74),(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1920 u102 102),Z3496,(R Z5120 u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7791 u46 46),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,(R u113 Z2526 113),Z3864,Z5519⟩,⟨Z1288,Z2912,(R (R Z4244 u84 84) u120 120),(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6835 u46 46) u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1513,(R u127 Z3253 127),(R Z4652 u106 106)⟩,⟨⟨Z618,(R (R (R Z7244 u46 46) u82 82) u94 94),Z618,Z618⟩,(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z3595,(R Z5208 u84 84)⟩,⟨Z922,(R u49 (R u34 Z2549 34) 49),Z3996,Z5549⟩,⟨Z1307,Z2984,Z4350,(R Z6222 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6914 u70 70) u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1630 u24 24),(R u63 Z3273 63),(R Z4751 u84 84)⟩,⟨⟨(R Z694 u46 46),(R Z7332 u94 94),(R Z694 u46 46),(R Z694 u46 46)⟩,Z2241,Z3718,(R (R Z5243 u84 84) u112 112)⟩,⟨Z984,Z2645,Z4132,(R Z5659 u112 112)⟩,⟨Z1366,(R u63 Z3037 63),(R Z4408 u112 112),Z6438⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z7055 u74 74),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1809,Z3395,(R Z4888 u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z7587 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2398 u102 102) u112 112),Z3773,(R (R Z5299 u84 84) u112 112)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R u118 (R u86 Z2797 86) 118),(R Z4196 u84 84),(R (R Z5848 u106 106) u112 112)⟩,⟨Z1405,(R u108 Z3111 108),(R Z4460 u120 120),(R (R Z6714 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6775 u46 46),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1492,(R u118 Z3214 118),(R Z4574 u112 112)⟩,⟨⟨(R u15 Z531 15),(R (R Z7184 u46 46) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z3536,Z5136⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7839 u46 46),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2530 113),Z3875,(R Z5529 u120 120)⟩,⟨Z1292,(R u113 Z2943 113),Z4316,(R Z6106 u74 74)⟩⟩,⟨⟨⟨Z141,(R Z6870 u46 46),Z141,Z141⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3259 127),(R Z4672 u106 106)⟩,⟨⟨(R u79 Z645 79),(R (R Z7268 u46 46) u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2130 u106 106),Z3616,(R (R Z5218 u84 84) u112 112)⟩,⟨Z961,(R u113 Z2569 113),(R Z4024 u106 106),(R Z5571 u106 106)⟩,⟨(R (R Z1336 u82 82) u94 94),Z3004,(R Z4358 u120 120),Z6243⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z6978 u46 46) u70 70),(R Z268 u22 22),(R Z268 u22 22)⟩,(R Z1655 u94 94),(R u127 Z3297 127),(R Z4772 u84 84)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z7350 u94 94),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,(R (R u108 (R Z2289 u106 106) 108) u112 112),Z3733,(R (R Z5255 u84 84) u120 120)⟩,⟨Z1037,Z2666,Z4140,(R (R Z5689 u106 106) u112 112)⟩,⟨Z1382,(R u127 Z3056 127),Z4416,(R Z6498 u94 94)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),(R Z7067 u74 74),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u34 Z1821 34),Z3418,(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z7640 u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3826,(R (R Z5310 u84 84) u120 120)⟩,⟨Z1236,(R u63 Z2815 63),(R Z4208 u84 84),(R Z5958 u74 74)⟩,⟨(R u76 Z1423 76),(R u108 Z3117 108),Z4476,(R Z6728 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6744 u46 46) u74 74),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u76 Z1436 76),(R u127 Z3151 127),(R Z4498 u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z7117 u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u108 (R u104 Z1861 104) 108),Z3458,Z5103⟩,⟨⟨(R u15 Z766 15),(R Z7682 u46 46),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R (R Z2475 u40 40) u44 44) u46 46),Z3832,(R Z5457 u106 106)⟩,⟨Z1268,(R Z2855 u120 120),(R Z4224 u84 84),Z5982⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z6806,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,Z1501,(R u63 Z3234 63),(R Z4624 u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z7226 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u104 Z2006 104),Z3557,Z5146⟩,⟨Z878,(R u113 Z2535 113),Z3884,(R Z5538 u112 112)⟩,⟨Z1297,(R u113 Z2955 113),Z4326,(R Z6170 u82 82)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R Z6890 u70 70) u74 74) u94 94),(R Z167 u12 12),(R Z167 u12 12)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3266 63),(R Z4700 u120 120)⟩,⟨⟨(R u79 Z657 79),(R Z7291 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u34 Z2145 34),Z3639,(R (R Z5228 u84 84) u106 106)⟩,⟨Z969,(R u113 Z2621 113),(R Z4038 u120 120),(R Z5585 u120 120)⟩,⟨Z1344,(R Z3016 u106 106),Z4370,Z6282⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z7026 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u38 (R u34 Z1724 34) 38),Z3325,Z4814⟩,⟨⟨(R u15 Z732 15),(R Z7392 u46 46),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2342,Z3759,(R Z5266 u84 84)⟩,⟨(R Z1151 u24 24),(R (R Z2698 u84 84) u120 120),(R Z4164 u106 106),(R Z5736 u106 106)⟩,⟨Z1394,Z3071,Z4440,Z6590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6752 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1452,(R u127 Z3166 127),Z4506⟩,⟨⟨(R u65 Z452 65),(R (R Z7159 u46 46) u74 74),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u38 Z1874 38),Z3491,(R Z5112 u120 120)⟩,⟨⟨(R u79 Z786 79),(R Z7720 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2479 u40 40) u44 44),Z3860,Z5510⟩,⟨Z1285,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R Z4238 u84 84) u112 112),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6826,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1507,(R u127 Z3249 127),(R Z4638 u120 120)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z7235 u82 82),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z2029,Z3578,(R Z5176 u106 106)⟩,⟨Z888,(R u113 Z2540 113),(R Z3982 u84 84),(R Z5544 u106 106)⟩,⟨Z1303,Z2977,(R Z4344 u106 106),(R Z6198 u82 82)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1627 u24 24),(R u63 Z3270 63),(R Z4722 u120 120)⟩,⟨⟨Z671,(R Z7321 u94 94),Z671,Z671⟩,(R Z2214 u44 44),Z3680,(R Z5233 u84 84)⟩,⟨Z978,(R u113 Z2633 113),(R Z4122 u84 84),(R Z5610 u106 106)⟩,⟨Z1362,(R u63 Z3025 63),Z4402,(R Z6338 u85 85)⟩⟩,⟨⟨⟨Z353,(R (R Z7047 u74 74) u82 82),Z353,Z353⟩,(R Z1788 u33 33),Z3372,Z4824⟩,⟨⟨(R u79 Z746 79),(R Z7567 u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2384,Z3763,(R (R (R Z5295 u84 84) u106 106) u120 120)⟩,⟨(R u88 Z1162 88),(R u118 (R u113 Z2731 113) 118),(R Z4178 u120 120),(R (R Z5819 u106 106) u112 112)⟩,⟨Z1399,(R Z3096 u44 44),(R Z4454 u112 112),(R Z6690 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6761 u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1465,(R (R Z3201 u46 46) u54 54),(R Z4542 u120 120)⟩,⟨⟨Z512,(R Z7175 u82 82),Z512,Z512⟩,(R Z1922 u102 102),Z3498,Z5127⟩,⟨⟨(R u79 Z792 79),Z7795,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u113 Z2527 113),Z3866,Z5521⟩,⟨Z1289,(R u49 Z2921 49),(R Z4246 u84 84),(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6836 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1516,(R u127 Z3254 127),(R Z4656 u106 106)⟩,⟨⟨(R u15 Z621 15),(R (R Z7245 u82 82) u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R (R u104 Z2081 104) u112 112) u120 120),Z3613,(R Z5210 u84 84)⟩,⟨Z923,(R u49 Z2550 49),Z3998,Z5564⟩,⟨Z1308,Z2989,Z4352,(R Z6230 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6921 u70 70) u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1631 u24 24),(R u63 Z3274 63),Z4754⟩,⟨⟨(R Z695 u46 46),Z7340,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u108 (R u76 Z2277 76) 108),Z3719,(R Z5245 u84 84)⟩,⟨Z985,Z2647,Z4134,(R Z5660 u120 120)⟩,⟨Z1369,(R u127 Z3045 127),(R Z4410 u120 120),Z6446⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7057 u74 74) u94 94),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1813,Z3397,(R Z5058 u84 84)⟩,⟨⟨(R u79 Z750 79),(R Z7608 u46 46),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R (R Z2400 u102 102) u106 106) u112 112),Z3794,(R (R Z5303 u84 84) u112 112)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z4198 u84 84),(R (R Z5849 u106 106) u112 112)⟩,⟨Z1407,Z3112,Z4462,(R Z6715 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6776,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1494 u85 85) u94 94),(R u118 Z3217 118),(R Z4576 u112 112)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7185 u82 82),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1977,Z3539,Z5137⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7841,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2531 113),Z3879,Z5530⟩,⟨Z1293,(R u113 Z2946 113),Z4318,(R Z6118 u74 74)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6873,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3260 127),Z4676⟩,⟨⟨(R u79 Z646 79),(R (R Z7279 u46 46) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2133 u106 106),Z3617,(R Z5221 u84 84)⟩,⟨(R Z964 u84 84),(R u118 (R u113 Z2572 113) 118),Z4028,(R (R Z5581 u112 112) u120 120)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z3009,(R Z4360 u120 120),Z6246⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6986 u70 70) u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z3316 u112 112) u120 120),(R Z4773 u84 84)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z7352 u94 94),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,Z2312,Z3735,(R Z5258 u84 84)⟩,⟨Z1038,Z2667,Z4142,(R Z5710 u106 106)⟩,⟨Z1388,(R u127 Z3057 127),Z4422,(R Z6522 u94 94)⟩⟩,⟨⟨⟨Z406,(R (R Z7096 u74 74) u94 94),Z406,Z406⟩,(R u34 Z1822 34),Z3420,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨Z758,(R Z7642 u94 94),Z758,Z758⟩,(R u63 (R u15 Z2421 15) 63),Z3828,(R (R Z5311 u84 84) u120 120)⟩,⟨Z1259,(R u63 Z2826 63),(R Z4210 u84 84),(R Z5962 u82 82)⟩,⟨(R u76 Z1426 76),Z3119,Z4484,(R (R Z6731 u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6745 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u76 Z1439 76),(R u127 Z3152 127),(R Z4500 u112 112)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7124 u46 46) u74 74) u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u108 (R u104 Z1862 104) 108),Z3465,Z5104⟩,⟨⟨(R u15 Z767 15),(R Z7684 u46 46),(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R (R Z2476 u40 40) u44 44) u46 46),Z3847,(R (R Z5490 u106 106) u112 112)⟩,⟨Z1274,(R (R Z2880 u40 40) u54 54),(R Z4230 u84 84),(R Z5986 u94 94)⟩⟩,⟨⟨⟨(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),(R Z6814 u46 46),(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98)⟩,Z1503,(R u63 Z3237 63),Z4628⟩,⟨⟨(R u79 Z555 79),(R (R Z7227 u82 82) u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u104 Z2007 104),Z3572,Z5147⟩,⟨Z879,(R u113 Z2536 113),Z3885,(R Z5539 u120 120)⟩,⟨Z1298,(R u113 Z2956 113),Z4328,(R Z6182 u82 82)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z6895 u70 70) u74 74),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3267 63),(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R u79 Z659 79),(R Z7294 u85 85),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2146,Z3641,(R Z5229 u84 84)⟩,⟨Z972,(R u113 Z2622 113),(R Z4040 u120 120),Z5586⟩,⟨Z1345,(R Z3017 u106 106),Z4378,Z6290⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z7031 u46 46) u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u38 (R u34 Z1729 34) 38),Z3335,(R Z4819 u106 106)⟩,⟨⟨(R u15 Z741 15),(R (R Z7412 u85 85) u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2344,Z3760,(R (R Z5273 u84 84) u112 112)⟩,⟨(R Z1153 u24 24),(R (R Z2699 u84 84) u120 120),Z4168,(R Z5737 u106 106)⟩,⟨Z1395,Z3086,(R Z4444 u106 106),Z6598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6753 u82 82) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1455,Z3177,Z4514⟩,⟨⟨Z478,(R Z7160 u74 74),Z478,Z478⟩,Z1912,Z3493,Z5113⟩,⟨⟨(R u79 Z787 79),(R (R Z7727 u46 46) u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u49 (R Z2524 u33 33) 49),Z3861,Z5511⟩,⟨Z1286,(R (R Z2884 u24 24) u40 40),(R (R Z4240 u84 84) u112 112),Z6018⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6828,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1510,(R u127 Z3250 127),(R Z4640 u120 120)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z7237 u82 82),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u104 Z2063 104),Z3579,(R Z5177 u106 106)⟩,⟨(R Z889 u22 22),(R u49 (R u34 Z2544 34) 49),(R Z3984 u84 84),Z5545⟩,⟨Z1305,Z2978,Z4346,(R Z6210 u82 82)⟩⟩,⟨⟨⟨Z194,(R (R Z6909 u70 70) u82 82),Z194,Z194⟩,(R Z1628 u24 24),(R u63 Z3271 63),(R Z4724 u120 120)⟩,⟨⟨Z688,Z7329,Z688,Z688⟩,(R u108 Z2217 108),Z3684,(R Z5234 u84 84)⟩,⟨Z979,(R u113 Z2635 113),(R Z4124 u84 84),(R (R Z5634 u106 106) u112 112)⟩,⟨Z1363,(R u63 Z3031 63),Z4404,Z6414⟩⟩,⟨⟨⟨(R Z375 u40 40),(R (R (R Z7049 u46 46) u74 74) u82 82),(R Z375 u40 40),(R Z375 u40 40)⟩,Z1798,Z3375,Z4825⟩,⟨⟨(R u79 Z747 79),Z7577,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),Z3764,(R (R Z5296 u84 84) u106 106)⟩,⟨(R Z1181 u85 85),(R u118 (R u113 Z2732 113) 118),(R Z4180 u120 120),(R (R Z5843 u106 106) u112 112)⟩,⟨Z1401,(R u108 Z3105 108),(R Z4456 u112 112),Z6706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6767,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1470,(R u118 Z3208 118),(R Z4544 u120 120)⟩,⟨⟨(R u15 Z524 15),(R Z7176 u82 82),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1923,Z3517,(R Z5134 u112 112)⟩,⟨⟨Z811,(R Z7804 u46 46),Z811,Z811⟩,(R u113 Z2528 113),Z3868,Z5522⟩,⟨Z1290,(R u49 Z2932 49),(R Z4248 u84 84),(R (R Z6088 u46 46) u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6855,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1519,(R u127 Z3256 127),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z7247 u82 82) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),Z3614,(R Z5212 u84 84)⟩,⟨Z940,(R u49 (R u34 Z2551 34) 49),Z4000,(R (R Z5568 u106 106) u112 112)⟩,⟨Z1318,Z2995,(R Z4354 u112 112),(R Z6234 u85 85)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z6928 u46 46) u70 70),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R u88 Z1649 88),(R u127 Z3291 127),(R Z4761 u106 106)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z7347 u94 94),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,(R u108 (R u76 Z2278 76) 108),Z3722,(R (R Z5251 u84 84) u106 106)⟩,⟨Z986,Z2664,Z4136,Z5661⟩,⟨Z1371,(R u127 Z3049 127),(R Z4412 u120 120),Z6458⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R Z7062 u74 74),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z1815,Z3399,(R Z5059 u84 84)⟩,⟨⟨(R u79 Z751 79),Z7631,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3799,(R (R (R Z5307 u84 84) u112 112) u120 120)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z2806,(R Z4202 u84 84),(R (R Z5851 u106 106) u120 120)⟩,⟨Z1409,(R u108 Z3113 108),Z4470,(R Z6722 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6784 u85 85),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R (R Z1495 u85 85) u94 94),(R u118 Z3220 118),(R Z4578 u120 120)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z2001 u40 40),Z3540,(R Z5141 u106 106)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2532 113),Z3880,Z5531⟩,⟨Z1294,(R u113 Z2947 113),Z4320,(R (R Z6126 u74 74) u94 94)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6878 u46 46),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3261 127),(R Z4680 u112 112)⟩,⟨⟨(R u79 Z647 79),(R Z7282 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2134 u106 106),Z3618,(R Z5222 u84 84)⟩,⟨(R Z965 u84 84),Z2594,Z4032,(R Z5582 u112 112)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z3012 u106 106),Z4362,(R Z6250 u94 94)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6989 u70 70) u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u113 (R u65 Z1704 65) 113),Z3317,(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u15 Z727 15),(R Z7366 u46 46),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2318 u46 46),Z3738,(R (R Z5261 u84 84) u106 106)⟩,⟨(R Z1048 u22 22),Z2671,Z4146,(R Z5732 u106 106)⟩,⟨Z1390,(R u127 Z3061 127),Z4424,Z6570⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z7106 u74 74),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1828,Z3451,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u15 Z760 15),Z7659,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3829,(R Z5424 u106 106)⟩,⟨Z1260,(R u127 Z2846 127),(R Z4212 u84 84),Z5966⟩,⟨(R u76 Z1430 76),(R u63 Z3127 63),(R Z4488 u106 106),(R (R Z6737 u74 74) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13531 ok13531)
