import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 9002983993249698086980) (lf 90117)) (node (lf 3825508361) (lf 819740897712652316) (lf 3825508361) (lf 3825508361)) (node (lf 64327135158341) (lf 1004393985495842824) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 8560181039900245147660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476770955) (lf 981879287706239020) (lf 11476770955) (lf 11476770955)) (node (lf 3557187621) (lf 9297969755648862617644) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 765703198936973348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 8389091357) (lf 1117024657037197358) (lf 8389091357) (lf 8389091357)) (node (lf 16443547845) (lf 1099005867393450088) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1062977062656868388) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 9297861653864642740240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 7748515291257270468616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244363) (lf 972875381952938034) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 878307490117713936) (lf 9003056051943247773766) (lf 1335435)) (node (lf 8633913990596238000266) (lf 9297969746852769595420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 1062954524547579912) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 891794094777729044) (lf 16577880279) (lf 16577880279))) (node (node (lf 11610988683) (lf 5637521443) (lf 11610988683) (lf 11610988683)) (node (lf 134702322573461) (lf 9298023798844391161900) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 1062972119552196658) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 945849385739436068) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 9297996781644673400884) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 8560090982201348735014) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 810727102596153360) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 981890277923520576) (lf 15906463941) (lf 15906463941)) (node (lf 13577380161132323242088) (lf 8117540244724680163336) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 891820483057057848) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 9003056064037875679324) (lf 10000343173)) (node (lf 15906218125) (lf 864776895999770652) (lf 15906218125) (lf 15906218125)) (node (lf 9076798002144061571222) (lf 1004393986301149204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 9002812830075578630164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706443) (lf 107214463991860) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 8855419034664868462636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1004421477313478724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 115454224302116) (lf 2023615) (lf 2023615))) (node (node (lf 14563942537) (lf 117653516222531) (lf 14563942537) (lf 14563942537)) (node (lf 1663171) (lf 9150512901047276126260) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 6272640657369000624136) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 9002893904764476096550) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 864770298930003984) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 1135024762163740744) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 945832893064970252) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 1044946171204288568) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 1116978477548601372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626072694859) (lf 122607492284452) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187981) (lf 1080971125167358006) (lf 1187981) (lf 1187981)) (node (lf 138001260109979) (lf 100061195714606) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1062958370958917668) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 1135026965952036954) (lf 12550627467) (lf 12550627467)) (node (lf 963883583311200390) (lf 864791189650931766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016824881924623630630956) (lf 7748434226463977652232) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506497) (lf 7305793452179133595690) (lf 3506497) (lf 3506497))) (node (node (lf 3557138469) (lf 9298239956233342550032) (lf 3557138469) (lf 3557138469)) (node (lf 50033618214931) (lf 1135039055815114836) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 7969759128750899150860) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506545) (lf 1099008059235991608) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286739) (lf 117660831105059) (lf 8707908145663846449220) (lf 286739)) (node (lf 1333122666856742920) (lf 85767544487964) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 64327672078421) (lf 105012487716872) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135041812513980596) (lf 8560262104693537964044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624369291) (lf 1116987276527599660) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 9150404810258172526636) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 1062972118746890278) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 909818389160312868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981059645553156114) (lf 1135014320964337722) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362444829) (lf 819754093865517108) (lf 4362444829) (lf 4362444829)) (node (lf 7047274535) (lf 6272523563778688778248) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 7231889380094826070054) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 8043555114444149587984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 1135009369000837178) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 8707745983091911983112) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 1098976173398360114) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 981874338628845584) (lf 8707836095766389784658) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8855256896282189807644) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617969311018801217558) (lf 122604942032908) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577650871) (lf 1044916484390027284) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611021453) (lf 119859854393390) (lf 11611021453) (lf 11611021453)) (node (lf 134152566751380) (lf 981879282807144492) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827031) (lf 122609103093816) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 1062942977795899428) (lf 974959) (lf 974959))) (node (node (lf 1761431) (lf 131954482479176) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 747672307484622856) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 909818389160460326) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 9150395787665754980368) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 9298140903429819285568) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200706664) (lf 8707908112678497615880) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3473755) (lf 990899676335603768) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 107212853280796) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401685) (lf 1004410478975811604) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283625) (lf 945837291111645204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035172900632860393480) (lf 1135006070465789987) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 9298276000423524368428) (lf 4362543159) (lf 4362543159)) (node (lf 1876163) (lf 1062972120760156228) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 129749620293668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757323341960) (lf 131954482479188) (lf 118757323341960) (lf 118757323341960)) (node (lf 11953868501719538221060) (lf 1080962874132299828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 8117315064743311228936) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 9002956955159259398182) (lf 3227955) (lf 3227955))) (node (node (lf 10805813393) (lf 9298023783451228373008) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 1135039055815114824) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 1062926485121433612) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 1044950569250865208) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 878300894926897196) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 9150666010240467468316) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191309338) (lf 122608834625572) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8255135803) (lf 9002920916466635718676) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 105558753935406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 1004423677276291154) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 972892974139195428) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 1116992771199664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314358828) (lf 9002812823478508863496) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195205) (lf 8560181056392919564330) (lf 3195205) (lf 3195205))) (node (node (lf 127005875298439) (lf 6715389547731715719196) (lf 127005875298439) (lf 127005875298439)) (node (lf 1089990970954113218) (lf 9298276023513268551766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 882782497342423052) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309941) (lf 8707755023276515573828) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 774708755769425936) (lf 8117513257211776352326) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 6862999529118679597084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610133) (lf 891817738707189768) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 9003001976861882023948) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957921293) (lf 98966985670702) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852204085) (lf 9297996777246626889772) (lf 7852204085) (lf 7852204085)) (node (lf 68725718605853) (lf 1004418177033715754) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 1044926379994693668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312403) (lf 105564055699520) (lf 10537312403) (lf 10537312403)) (node (lf 8389042221) (lf 7084387492795500675124) (lf 8389042221) (lf 8389042221)) (node (lf 15638257863) (lf 8117197971152999383048) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 8560054953404329705510) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489035404) (lf 810727101253926928) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15772377291) (lf 927847081589669952) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 8117459179931387346952) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 7969939293626715226162) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 1135014318145765392) (lf 8707908153360427843666) (lf 4630585349)) (node (lf 59926403964941) (lf 837755298235498524) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 1004410478438940684) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 7231871355800711905300) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11611119757) (lf 138551552344110) (lf 11611119757) (lf 11611119757)) (node (lf 65424633258023) (lf 8855364991469339918380) (lf 65424633258023) (lf 65424633258023)) (node (lf 193520221224992) (lf 122610311200824) (lf 193520221224992) (lf 193520221224992)) (node (lf 2105583) (lf 945853783786012708) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 113262784577614) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922720) (lf 9298023803242437673012) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803303) (lf 882780298319003656) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 1044926379994841126) (lf 3260709) (lf 3260709))) (node (node (lf 1237135) (lf 819734301850910736) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 1117005965339246664) (lf 1941725) (lf 1941725)) (node (lf 1974511) (lf 666609714423037964) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 909835981346619448) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 107212853379100) (lf 4764917767) (lf 4764917767)) (node (lf 16174817425) (lf 981870486714122268) (lf 16174817425) (lf 16174817425)) (node (lf 5973385289) (lf 1004421474092253204) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 1062930883168108564) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1224996691971784712) (lf 837769597188259894) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 98960878764078) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 1004421477447696454) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 972885277557686308) (lf 1056893) (lf 1056893))) (node (node (lf 6107144219) (lf 138551552344148) (lf 6107144219) (lf 6107144219)) (node (lf 125357547602052) (lf 9150548929844295155764) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 765686707202113544) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 8560280133385698639910) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 1134986279256653840) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 7231871351402665394188) (lf 16577880275) (lf 16577880275)) (node (lf 3309933) (lf 1044953867785797688) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9731907717) (lf 864785697394393132) (lf 9731907717) (lf 9731907717)) (node (lf 8929061901273753084066) (lf 6715425585324827770924) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 122610311200804) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 10403094675) (lf 10403094675)) (node (lf 4362559533) (lf 113255335444526) (lf 4362559533) (lf 4362559533)) (node (lf 7852564549) (lf 1004423677678944344) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1098993765584617508) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 6715317483540607893520) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964745) (lf 1080963973643927606) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 945830694041878536) (lf 15906726061) (lf 15906726061)) (node (lf 3342661) (lf 8117540263416377835562) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 7600833263271384809500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 122605479125012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 990868890009927692) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3449251) (lf 7969939303522319876164) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 878301992559493136) (lf 9002983994349209714758) (lf 1204359)) (node (lf 129205167022219) (lf 7896017197248293535772) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135043605) (lf 990896930509520904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 765693303332306964) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997285959254020) (lf 105564055535662) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3557072917) (lf 7896071249239915102252) (lf 3557072917) (lf 3557072917)) (node (lf 68725718556701) (lf 1004410480989077554) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 93462246801444) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147925125) (lf 981891934036115520) (lf 12147925125) (lf 12147925125)) (node (lf 11658900732827557789724) (lf 7896044232040197341236) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16577781959) (lf 666607514057605128) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 7453286337776762372134) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 79170474721296) (lf 221207) (lf 221207)) (node (lf 1810635) (lf 1116998268757803072) (lf 1810635) (lf 1810635)) (node (lf 16040911055) (lf 8560199052099731406856) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 8560262125584258891826) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 107212853067804) (lf 9003002018643323879512) (lf 2483200005)) (node (lf 7315234829) (lf 9150422815860589019164) (lf 7315234829) (lf 7315234829)) (node (lf 135804116164759) (lf 1044957718492545036) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943320) (lf 765693304271880212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 878304193998700596) (lf 5301739535) (lf 5301739535)) (node (lf 855784546461073558) (lf 1116987273641623596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 876645) (lf 134155384815672) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1098976173398310948) (lf 2056431) (lf 2056431))) (node (node (lf 14563860617) (lf 1117005970372755534) (lf 14563860617) (lf 14563860617)) (node (lf 614467) (lf 1080962874132201524) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 990866690986508296) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 7748515307749944885286) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 837748700360425488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832672909) (lf 131948912214088) (lf 14832672909) (lf 14832672909)) (node (lf 1974509) (lf 801717702841630732) (lf 1974509) (lf 1974509)) (node (lf 3490145) (lf 1062958370958917688) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 1080953531236483100) (lf 11208302727) (lf 11208302727)) (node (lf 131954281644176) (lf 7896134290838605381660) (lf 131954281644176) (lf 131954281644176)) (node (lf 16644776150) (lf 1099000914557960212) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315186392) (lf 7748515297854340235284) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187983) (lf 107214598111286) (lf 1187983) (lf 1187983)) (node (lf 3959840811) (lf 1135006070465789998) (lf 3959840811) (lf 3959840811)) (node (lf 1925283) (lf 1099000917913403462) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 1098986069003108388) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 8707628889501600137224) (lf 15772246187) (lf 15772246187)) (node (lf 3326269) (lf 882798990016839722) (lf 3326269) (lf 3326269))) (node (node (lf 417827) (lf 1116971880478834704) (lf 417827) (lf 417827)) (node (lf 16107815056) (lf 1135024762163740756) (lf 16107815056) (lf 16107815056)) (node (lf 16309182643) (lf 8707610877302113878028) (lf 16309182643) (lf 16309182643)) (node (lf 3408241) (lf 1062970465587003448) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033271307) (lf 927836092177694764) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 810742496564248620) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 134155384815652) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 9002983966861419020308) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 963877535123947578) (lf 14161207443) (lf 14161207443)) (node (lf 3959857181) (lf 131948912214062) (lf 3959857181) (lf 3959857181)) (node (lf 16443580645) (lf 1044957723861254236) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 1098997064119549988) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 702640712344371216) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 864793388674187322) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 1062924286098341896) (lf 16175177901) (lf 16175177901)) (node (lf 3424585) (lf 8707908131370195288106) (lf 3424585) (lf 3424585))) (node (node (lf 7046750245) (lf 8855211860285916020764) (lf 7046750245) (lf 7046750245)) (node (lf 48933972369429) (lf 1004384089891045384) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028069) (lf 7969876222341210996748) (lf 139104933028069) (lf 139104933028069)) (node (lf 3219847) (lf 9002956971651933814852) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8560280149878373056580) (lf 155653)) (node (lf 7046897701) (lf 864776894657445916) (lf 7046897701) (lf 7046897701)) (node (lf 46734814781461) (lf 860280996443275272) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 8707754992490189996044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476787339) (lf 981891932693938220) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 7084369473998944649260) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566573) (lf 801731996492808228) (lf 8389566573) (lf 8389566573))) (node (node (lf 46732801187861) (lf 1116994973108994106) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362510381) (lf 7084369478396991160372) (lf 4362510381) (lf 4362510381)) (node (lf 1099008067021611204) (lf 1099008066416705644) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 1099005860212703268) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 6641602564839673528336) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979639883) (lf 102260219117626) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 990889780730855474) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 107212047974416) (lf 8560280153176907939914) (lf 1597579)) (node (lf 1053944578863022218) (lf 6863008536317934354460) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587159) (lf 1062972116733624328) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 945837291111481364) (lf 16577880247) (lf 16577880247))) (node (node (lf 95117487743109) (lf 5637693486) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148162708) (lf 927836086473392172) (lf 12148162708) (lf 12148162708)) (node (lf 16980353181) (lf 1099000916571226162) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 972870983906312228) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 1135014321366990912) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 864790089333997620) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 7748299118475156291592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 8707664934791293583398) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 810727103401459728) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 1080969471202066496) (lf 13624713357) (lf 13624713357)) (node (lf 1657386792662171752) (lf 8560262102494514708488) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490135) (lf 909834881834975288) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 878304192388087836) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 129753983303820) (lf 7896071240443822080028) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061472918) (lf 1004396185324437524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554793) (lf 882786895388934164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706439) (lf 963877534721294388) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 9298140892434703007788) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 990899676335603775) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 118753161838628) (lf 1958111) (lf 1958111))) (node (node (lf 87970997764232) (lf 117660831105108) (lf 87970997764232) (lf 87970997764232)) (node (lf 1728707) (lf 9298086853637220974644) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 747672308692598792) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 8560181054193896308774) (lf 3506479) (lf 3506479))) (node (node (lf 270353) (lf 7896071233846752313360) (lf 270353) (lf 270353)) (node (lf 1504262753983479822) (lf 1117012562409111624) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679251) (lf 972854491231846412) (lf 7852679251) (lf 7852679251)) (node (lf 3260771) (lf 1062960569982206008) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 1134992876326518812) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033349713947) (lf 12818251812) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332411) (lf 8117459186528457113620) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805715081) (lf 1116999922186387510) (lf 10805715081) (lf 10805715081)) (node (lf 138001260044443) (lf 927843783054671918) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1062972121162809418) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1098987168514752548) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 9150449851752004452406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429734148749317144620) (lf 7969795155348894924808) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522881) (lf 8117450191423830261802) (lf 3522881) (lf 3522881))) (node (node (lf 88255274414894044026257412) (lf 9298275985030361579536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 63228026183699) (lf 1135043453861691476) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 8117333081340843999244) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539313) (lf 7969885260326791331908) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119859854393379) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 1333122668064702472) (lf 1080949679992455196) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 51133264076821) (lf 122604673761288) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982748852) (lf 8707836057283482812428) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13624500363) (lf 1116999921515298860) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 7084387488397454164012) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 1099000915765919782) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245805) (lf 945847186716147748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981059645083369476) (lf 107215269199936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140525) (lf 7896026217641687826484) (lf 8389140525) (lf 8389140525)) (node (lf 6912794663) (lf 630578718380752904) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084564) (lf 8855211853688846254096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14698537163) (lf 1080966172667183162) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 9002893888271801679880) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 9002893911361545863218) (lf 3440975) (lf 3440975)))) (node (node (node (lf 872488965) (lf 981891930814890000) (lf 9002984000946279481426) (lf 872488965)) (node (lf 59926403964965) (lf 9150404801462079504412) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419557713788950) (lf 860280996711710732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 1062930883167944724) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 131954482479150) (lf 95118293049477) (lf 95118293049477)) (node (lf 16376045716) (lf 1080958476085690412) (lf 16376045716) (lf 16376045716)) (node (lf 1827023) (lf 122609640030264) (lf 1827023) (lf 1827023)) (node (lf 14093889000144529899582) (lf 97860293378084) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 136352529055816) (lf 12282159251) (lf 12282159251)) (node (lf 4362543137) (lf 8043645206227906461748) (lf 4362543137) (lf 4362543137)) (node (lf 7584161865) (lf 765686706262540296) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 945847186716295206) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 9297969740255699828752) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 9150666030031676768320) (lf 1810629) (lf 1810629)) (node (lf 132507192107241) (lf 9003056017858387312648) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539291) (lf 1044942872669356088) (lf 3539291) (lf 3539291)))) (node (node (node (lf 882786900221427845) (lf 927831143905607708) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12953428113) (lf 9298023790048298139676) (lf 12953428113) (lf 12953428113)) (node (lf 5973401673) (lf 1004411578487455764) (lf 5973401673) (lf 5973401673)) (node (lf 141303956283609) (lf 972858889278521364) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035172900632860393480) (lf 1135006073083625524) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 819754091852234798) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 134148203675684) (lf 2105473) (lf 2105473))) (node (node (lf 118757994446984) (lf 136347495596067) (lf 118757994446984) (lf 118757994446984)) (node (lf 11953940559313576148996) (lf 1116991671688134708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 8560262118987189125158) (lf 3277107) (lf 3277107))) (node (node (lf 12953329821) (lf 981863889644355600) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 1135043453861691464) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1098955282677268492) (lf 16846332147) (lf 16846332147)) (node (lf 3178861) (lf 1062964968028782648) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4899086345) (lf 878301994438541356) (lf 4899086345) (lf 4899086345)) (node (lf 133603213631667) (lf 9298275991627431346204) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388194831515674) (lf 122609103093796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980599027) (lf 7969939277134040809492) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 878307492936286266) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 5637734446) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 1044957723190165586) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 990907372917112868) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830101) (lf 6346382602065745772560) (lf 2214830101) (lf 2214830101)) (node (lf 57729259987013) (lf 1135007169977581622) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 882780298319167496) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 8707755008982864412714) (lf 3227973) (lf 3227973))) (node (node (lf 100066766635142) (lf 6862963500321660567580) (lf 100066766635142) (lf 100066766635142)) (node (lf 981902380672499858) (lf 9150666044325327929434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 891789696731381772) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3252619) (lf 9002902928456405270596) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 878296495001272336) (lf 8117540278809540624454) (lf 1335429)) (node (lf 102815948431499) (lf 7084360458003596869660) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 909832137216704520) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 107214597963822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 864785691287486508) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369941) (lf 1062954526829281322) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 1062940778772611108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12147925139) (lf 107215269298240) (lf 12147925139) (lf 12147925139)) (node (lf 8389042205) (lf 837768491569725492) (lf 8389042205) (lf 8389042205)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 8707628905994274553894) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 819734300642885648) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 105558754000960) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 8560181037701221892104) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 8117513246216660074546) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 774708756574732316) (lf 9003056058540317540434) (lf 1409392645)) (node (lf 3020201997) (lf 7896044218846057807900) (lf 3020201997) (lf 3020201997)) (node (lf 119311441748119) (lf 1004411577950584844) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 7748380189865518874644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6346382602072256233604) (lf 819754099167117364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104730989123407757334) (lf 9150512896649229615148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337443753328672) (lf 127556167467064) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105567) (lf 972875381952888868) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 963883583041880142) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 98961684234292) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 891787497707962376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 1062940778772758566) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 9150404794865009737744) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 1135020364117164104) (lf 1810573) (lf 1810573)) (node (lf 16175177961) (lf 7231790286609372577804) (lf 16175177961) (lf 16175177961)) (node (lf 3408225) (lf 972886377069330488) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 12886311056) (lf 1080949679992668188) (lf 12886311056) (lf 12886311056)) (node (lf 8120901717) (lf 1004423673115541524) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315284712) (lf 1098959680723943444) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224996691971768328) (lf 878304194132918326) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639541) (lf 98961684070446) (lf 8120639541) (lf 8120639541)) (node (lf 1892515) (lf 1004423676470984774) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 990899676335603748) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 9150566944242804670516) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 8707854085975643488294) (lf 3178813) (lf 3178813))) (node (node (lf 303139) (lf 963849490866536464) (lf 303139) (lf 303139)) (node (lf 1974479) (lf 981902372551442516) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 7453232280287582666764) (lf 16577880243) (lf 16577880243)) (node (lf 3342701) (lf 1062968266563715128) (lf 3342701) (lf 3342701)))) (node (node (node (lf 79174032212100) (lf 878307491996762156) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 6862999537914772619308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 127556167467044) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 8117540251321749930004) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 12013707411) (lf 12013707411)) (node (lf 4362559517) (lf 963883575726948398) (lf 4362559517) (lf 4362559517)) (node (lf 7852564517) (lf 1044957723592818776) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 990910671452045348) (lf 3252619) (lf 3252619))) (node (node (lf 6241361941) (lf 6862891436130552741904) (lf 6241361941) (lf 6241361941)) (node (lf 57729259986953) (lf 1116992771199762486) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 972852292208754696) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 8560262121186212380714) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981061849222) (lf 774704903452196892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076883) (lf 14965792804) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187076642734132) (lf 1044912086343680012) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3506553) (lf 8117513256112264724548) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 837759150552727568) (lf 8560280150977884684358) (lf 1335431)) (node (lf 837764100167843978) (lf 8043591149838238384156) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400632852) (lf 1004423672310235144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 801722100888141844) (lf 16712130791) (lf 16712130791))) (node (node (lf 95117487743115) (lf 107215269134382) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852171301) (lf 8043645201829859950636) (lf 7852171301) (lf 7852171301)) (node (lf 12839492372788973043740) (lf 1004413779524010034) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606910172) (lf 882798990016725028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 8043618184630142189620) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 6567707497755597504520) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 7748434242956652068902) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 1116971880478523408) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 1135012667535720512) (lf 1941707) (lf 1941707)) (node (lf 1080995317913796814) (lf 8117513223126915891208) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3424597) (lf 8560280139982768406578) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 8707908156658962727000) (lf 4630683653)) (node (lf 11611234445) (lf 9297996768450533867548) (lf 11611234445) (lf 11611234445)) (node (lf 135804116066455) (lf 1062954524816015372) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 8707628896098669903892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 864790095440904244) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161190) (lf 1135001672419541036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942181) (lf 1004411581708681284) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 107756703383588) (lf 2056415) (lf 2056415))) (node (node (lf 10805747849) (lf 1135020366734786638) (lf 10805747849) (lf 10805747849)) (node (lf 680003) (lf 1116991671688036404) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 1044909887320260616) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244331) (lf 8117450189224807006246) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 9297996761853464100880) (lf 2214830097) (lf 2214830097)) (node (lf 1062970471896088716) (lf 136347495596104) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17248952553) (lf 76969572335628) (lf 17248952553) (lf 17248952553)) (node (lf 3514795) (lf 1098987168514752568) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 16107700368) (lf 963856087936303132) (lf 16107700368) (lf 16107700368)) (node (lf 1794139) (lf 105014500835364) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968664) (lf 7969876226739257507860) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 9731940489) (lf 927848737836482614) (lf 9731940489) (lf 9731940489)) (node (lf 8254873643) (lf 864791188308672558) (lf 8254873643) (lf 8254873643)) (node (lf 1990851) (lf 1004418179181199434) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 972886377069330468) (lf 1056881) (lf 1056881))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 9298276004821570879540) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 9002776794681489833992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 909820588183715882) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 9150566924451595370512) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1117012562409111636) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 765688906225369100) (lf 2007157) (lf 2007157)) (node (lf 3441009) (lf 1098999263142838328) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5033517067) (lf 107213927120940) (lf 5033517067) (lf 5033517067)) (node (lf 3825639475) (lf 8043591158634331406380) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029675210) (lf 105014500982822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 8560280123490093989908) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 981886984287633466) (lf 12013756563) (lf 12013756563)) (node (lf 8389091381) (lf 136347495596078) (lf 8389091381) (lf 8389091381)) (node (lf 15638241477) (lf 1062972122370768988) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 1044956066809085988) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 8043483056850111528976) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 7896071256936496496698) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 1098953083654176776) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457353) (lf 882803388063350834) (lf 3457353) (lf 3457353))) (node (node (lf 3825524745) (lf 9150359765465805717532) (lf 3825524745) (lf 3825524745)) (node (lf 51132995625029) (lf 105012487553032) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 8560172032700990390284) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375485) (lf 8117540277710028996676) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8707854102468317904964) (lf 155655)) (node (lf 7046733833) (lf 85766739181596) (lf 7046733833) (lf 7046733833)) (node (lf 64327135158293) (lf 860285394489851912) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 9002902897670079692812) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 7852171315) (lf 819749695013699628) (lf 7852171315) (lf 7852171315)) (node (lf 1810525) (lf 1044940128051331110) (lf 1810525) (lf 1810525)) (node (lf 8389566557) (lf 91263223513124) (lf 8389566557) (lf 8389566557))) (node (node (lf 10182836931262867980292) (lf 1116999922454822970) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362510365) (lf 819754093060210740) (lf 4362510365) (lf 4362510365)) (node (lf 1892455) (lf 630578717038575624) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1099008059235991588) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 7084324422609508073488) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081278475) (lf 1080966172667084858) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 8117450172732132589576) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 1044932977064607794) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 107212048072720) (lf 8117540285406610391122) (lf 1335443)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 65426915254295) (lf 1099000913752653832) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 972858889278357524) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 13086916654) (lf 95118293082253) (lf 95118293082253)) (node (lf 16376045746) (lf 94563637723180) (lf 16376045746) (lf 16376045746)) (node (lf 138553297944732) (lf 122608700391480) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 990885382684229668) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 13086916680) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 7600923348458071916596) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 8559955857719852957704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 9002812839971183280166) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 8043591143241168617488) (lf 1564833) (lf 1564833)) (node (lf 15906611403) (lf 1116998268757901376) (lf 15906611403) (lf 15906611403)) (node (lf 1657395039200723052) (lf 8560280116893024223240) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359067) (lf 945863679390810168) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 8043645193033766928412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 1004400583371014164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 891794094777892884) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 927820697673220230) (lf 981891933230809140) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825655861) (lf 9150666019036560490540) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 120952453529636) (lf 1958079) (lf 1958079))) (node (node (lf 972865490509791368) (lf 119857706909780) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1613893) (lf 963869282075836468) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 7231871349203642138632) (lf 7449960523) (lf 7449960523)) (node (lf 3522863) (lf 8707773021182350671910) (lf 3522863) (lf 3522863))) (node (node (lf 532513) (lf 8043645186436697161744) (lf 532513) (lf 532513)) (node (lf 1504262753983447054) (lf 1135026961187029064) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 990868890009763852) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 972892974139195448) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 94568939110444) (lf 13356032135) (lf 13356032135)) (node (lf 100617462112403) (lf 8043744272225569259548) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765561280206010400794) (lf 14965735460) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8255266907) (lf 8560181044298291658772) (lf 8255266907) (lf 8255266907))) (node (node (lf 1187977) (lf 1135007172595253302) (lf 1187977) (lf 1187977)) (node (lf 855786745484361882) (lf 102260219002926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 972888576092618788) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 1135039058432458864) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 100061195862070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314407980) (lf 8117369107938839773192) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3547567) (lf 8560172049193664806954) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 774704900902060060) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 9150566962934502342742) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306045013) (lf 8560054939110678544396) (lf 66528306045013) (lf 66528306045013)) (node (lf 3178869) (lf 8117459212916736180292) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 9003074065242245660740) (lf 1106053)) (node (lf 1400875) (lf 1116978477548290076) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 882810539452432392) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1135001675037114412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639461) (lf 837764093523214380) (lf 3825639461) (lf 3825639461)) (node (lf 68725718605909) (lf 122606955462698) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 972868784883023908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371454885892) (lf 927847087293972544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8389140509) (lf 8855256909476329340980) (lf 8389140509) (lf 8389140509)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 7748398214159633039398) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489084556) (lf 9150359758868735950864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15772278987) (lf 1135009369000935482) (lf 15772278987) (lf 15772278987)) (node (lf 7449960495) (lf 7453376393276635529224) (lf 7449960495) (lf 7449960495)) (node (lf 3457359) (lf 8560181060790966075442) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409359877) (lf 1116999919636250640) (lf 8560280157574954451026) (lf 1409359877)) (node (lf 3020251149) (lf 7084387479601361141788) (lf 3020251149) (lf 3020251149)) (node (lf 12618104419557713690646) (lf 1004400582834143244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440393833) (lf 1098959680723779604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246853) (lf 136352529055790) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 6241853473) (lf 118760074313784) (lf 6241853473) (lf 6241853473)) (node (lf 2105595) (lf 882803388063301668) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 138549404860488) (lf 14429642899) (lf 14429642899)) (node (lf 8657575993) (lf 8855301945472603127860) (lf 8657575993) (lf 8657575993)) (node (lf 8121032777) (lf 801715503818375176) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 972868784883171366) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 6863008529720864587792) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 9298276011418640646208) (lf 1941701) (lf 1941701)) (node (lf 16175194349) (lf 9003074032256896827400) (lf 16175194349) (lf 16175194349)) (node (lf 3244381) (lf 1062957271447273528) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 927848736091652124) (lf 1105927) (lf 1105927)) (node (lf 16174817453) (lf 85767544700956) (lf 16174817453) (lf 16174817453)) (node (lf 8120901719) (lf 1004413777510744084) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 990873288056438804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1224988445433233416) (lf 1135006070465912884) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639543) (lf 837768490630152238) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 891820483057057828) (lf 8658067577) (lf 8658067577))) (node (node (lf 118757994430600) (lf 136352529055828) (lf 118757994430600) (lf 118757994430600)) (node (lf 97926681115941660810297348) (lf 1135006070466052148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 8707836071577133973542) (lf 3309875) (lf 3309875))) (node (node (lf 1319057) (lf 1080943082922901520) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 963883575726997582) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 6272640659568023879692) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 1098993765584617528) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205138888510980100) (lf 837764099630121004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213598867) (lf 810742494416715820) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 122609640030244) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8560235087493820203028) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 102265520717882) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 136347495497774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1062972121699680338) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1044950569250865188) (lf 3162371) (lf 3162371))) (node (node (lf 6241394717) (lf 702640709794234384) (lf 6241394717) (lf 6241394717)) (node (lf 40136939708425) (lf 9150512902146787754038) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 891787497708126216) (lf 16980484331) (lf 16980484331)) (node (lf 3260741) (lf 8117477213021594533930) (lf 3260741) (lf 3260741))) (node (node (lf 126456052375714) (lf 7084324429206577840156) (lf 126456052375714) (lf 126456052375714)) (node (lf 1089988771729391762) (lf 9298276025712291807322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 945832893065134092) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3375481) (lf 8117477227315245695044) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 107212047761424) (lf 8560262136579375169606) (lf 1597573)) (node (lf 129205167038635) (lf 810733699665920028) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 1004413776705437704) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 9003056020057410568204) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887580933094851559428) (lf 102265520603182) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 7600923344060025405484) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820701) (lf 1062972119015325738) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 1098969576328445988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312389) (lf 963877535526600768) (lf 10537312389) (lf 10537312389)) (node (lf 8388976669) (lf 7600896326860307644468) (lf 8388976669) (lf 8388976669)) (node (lf 16040911047) (lf 8707493781512778776584) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 801731996895559718) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 864770297587679248) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 963875879145504832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 8707754990291166740488) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 8560235103986494619698) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 8560280160873489334360) (lf 2483134469)) (node (lf 7315234853) (lf 8043618171436002656284) (lf 7315234853) (lf 7315234853)) (node (lf 135804250415303) (lf 1004418175020449804) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 8560036929110215540756) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1171471) (lf 878301994975412276) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 981879282807242796) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637176864) (lf 127558314950712) (lf 193522637176864) (lf 193522637176864)) (node (lf 2105535) (lf 990889780730806308) (lf 2105535) (lf 2105535))) (node (node (lf 10134659209) (lf 981897981551394894) (lf 10134659209) (lf 10134659209)) (node (lf 565315) (lf 963869282075738164) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 945830694041714696) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 1098969576328593446) (lf 3326245) (lf 3326245))) (node (node (lf 1826967) (lf 9297978747454954586128) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 117653516222536) (lf 1941645) (lf 1941645)) (node (lf 16175177961) (lf 747674506507878412) (lf 16175177961) (lf 16175177961)) (node (lf 3440993) (lf 990900775847247928) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 981874339434151964) (lf 9597689991) (lf 9597689991)) (node (lf 16107700396) (lf 1116978477548503068) (lf 16107700396) (lf 16107700396)) (node (lf 8120901705) (lf 1044957719029415956) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 7305793440084505690132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956877) (lf 864791194952532022) (lf 9731956877) (lf 9731956877)) (node (lf 8120705081) (lf 1080962874132037678) (lf 8120705081) (lf 8120705081)) (node (lf 1990891) (lf 1044957722384859206) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 1044942872669356068) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 9298140896832749518900) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 7305676339897124077576) (lf 16846250187) (lf 16846250187)) (node (lf 3244349) (lf 8707908129171172032550) (lf 3244349) (lf 3244349))) (node (node (lf 319523) (lf 981863889644453904) (lf 319523) (lf 319523)) (node (lf 1695889) (lf 1080981565829988436) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 8117315066942334484492) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 1098997064119550008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 94568939323436) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 7084360466799689891884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 127558314950692) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 8560262109091584475156) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 107214866645050) (lf 14161191059) (lf 14161191059)) (node (lf 8389140539) (lf 981897974504865838) (lf 8389140539) (lf 8389140539)) (node (lf 6778560549) (lf 1062972122102333528) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 1044953867785797668) (lf 3260675) (lf 3260675))) (node (node (lf 6241361933) (lf 7084252365015470014480) (lf 6241361933) (lf 6241361933)) (node (lf 57730333745221) (lf 864793387868880954) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980517101) (lf 990866690986672136) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 8707854088174666743850) (lf 3211591) (lf 3211591))) (node (node (lf 3825524773) (lf 7895981168451274506268) (lf 3825524773) (lf 3825524773)) (node (lf 48933972369477) (lf 860264503768612872) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 1062926485121597452) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539321) (lf 8560235113882099269700) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 878304191582781456) (lf 9003002008747719229510) (lf 1597575)) (node (lf 1053944578930204834) (lf 8855247889082935050268) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974726248130400518164) (lf 1044940126038065160) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 81367618846740) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049483) (lf 13086818350) (lf 95118293049483) (lf 95118293049483)) (node (lf 7852171285) (lf 8855301941074556616748) (lf 7852171285) (lf 7852171285)) (node (lf 16980353243) (lf 1004423675128807474) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 891806189405683748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 8855274923874838855732) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 666607515399782408) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 7969795171841569341478) (lf 3326229) (lf 3326229))) (node (node (lf 10551816850932691550222) (lf 6862999522521609830416) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663117) (lf 9150512907644345892928) (lf 1663117) (lf 1663117)) (node (lf 1974385) (lf 8560235080896750436360) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 9003001997752602951730) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 819744752848519196) (lf 9003056061838852423768) (lf 4630814725)) (node (lf 15906218155) (lf 864776895194464284) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571270) (lf 1099000914021089292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 7231925398996240449556) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956875) (lf 878307492533633076) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161174) (lf 8855401020266358947884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876647) (lf 1004413780731969604) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 108856349229092) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 1135020368882270286) (lf 14563942549) (lf 14563942549)) (node (lf 1614019) (lf 1135006070465953844) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 1062924286098178056) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309867) (lf 8560172046994641551398) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 864770298124697616) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 138546787287112) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 882782497342259212) (lf 1974505) (lf 1974505)) (node (lf 3539297) (lf 972888576092618808) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 1116982328255512604) (lf 11208351879) (lf 11208351879)) (node (lf 131954281644176) (lf 981870486714220572) (lf 131954281644176) (lf 131954281644176)) (node (lf 51133398278219) (lf 122606686879780) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 8560172037099036901396) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 107214598209590) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 100060390408238) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 1004421477716131914) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 990900775847247908) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1117012567442522202) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 864791188845625398) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 801715504221143048) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 972870983906426922) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 9298140877041540218896) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1135026961187029076) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 7231889365801174908940) (lf 68727597867123) (lf 68727597867123)) (node (lf 3457393) (lf 1062977062656868408) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597722763) (lf 963864889196724268) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 8855247897879028072492) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 122606687027238) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 9003001981259928535060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 981891933633462330) (lf 14161240211) (lf 14161240211)) (node (lf 3959791645) (lf 138546787287086) (lf 3959791645) (lf 3959791645)) (node (lf 16443613413) (lf 1099000919389798492) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 1062970465587003428) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 8855139796094808195088) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532535098123534344) (lf 8855301948771138011194) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676909) (lf 7305793433487435923464) (lf 15906676909) (lf 15906676909)) (node (lf 3162443) (lf 909824986230226994) (lf 3162443) (lf 3162443))) (node (node (lf 7046897703) (lf 9297933718055750565916) (lf 7046897703) (lf 7046897703)) (node (lf 64327672045651) (lf 122604673597448) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205941) (lf 8707745985290935238668) (lf 136905641205941) (lf 136905641205941)) (node (lf 3391869) (lf 8560262135479863541828) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 9003002007648207601732) (lf 155659)) (node (lf 7046897673) (lf 927827290380156956) (lf 7046897673) (lf 7046897673)) (node (lf 51133264076869) (lf 74771019005960) (lf 51133264076869) (lf 51133264076869)) (node (lf 1117027414004498612) (lf 8117540246923703418892) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476885643) (lf 1080971124496269356) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 8855256905078282829868) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869909) (lf 1044957720237375526) (lf 6241869909) (lf 6241869909)) (node (lf 8389501021) (lf 882796790993436708) (lf 8389501021) (lf 8389501021))) (node (node (lf 10182981046450943836164) (lf 1135009371618508858) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389140533) (lf 7600878312461798129716) (lf 8389140533) (lf 8389140533)) (node (lf 7047274567) (lf 6124949611188743929864) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 6567806593440074252326) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 774698305577123856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 1116994970222919738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 8560172030501967134728) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 1062947375842525234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 963877532305375248) (lf 8560262143176444936274) (lf 1597587)) (node (lf 3020251173) (lf 819740898920677404) (lf 3020251173) (lf 3020251173)) (node (lf 12618104419557713788998) (lf 1004384090159480844) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781943) (lf 990873288056274964) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 117660831105070) (lf 10537279629) (lf 10537279629)) (node (lf 134152566751380) (lf 963864884029227052) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827035) (lf 122608834625592) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 1044928579017981988) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 117660831105096) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 864790090139303988) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 9002677715489687502856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 882796790993584166) (lf 3473695) (lf 3473695))) (node (node (lf 1826977) (lf 8855247882485865283600) (lf 1826977) (lf 1826977)) (node (lf 14832722061) (lf 1135012667535818816) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 9003001974662858768392) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391835) (lf 972885277557686328) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 8855301932278463594524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 122605479067668) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 909808493555810324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 1080962877555081268) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 9298239971626505338924) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 1044957722250641476) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 127550328602660) (lf 1827007) (lf 1827007))) (node (node (lf 118757994446996) (lf 119859854393428) (lf 118757994446996) (lf 118757994446996)) (node (lf 11953940565910847266882) (lf 981883680853753908) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7181262891) (lf 7969741112153366380552) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8560235097389424853030) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 9150449830861283524624) (lf 1319069) (lf 1319069)) (node (lf 13893198023) (lf 1117024657037197384) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1044912086343516172) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 990907372917112888) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7305658333200028598407) (lf 810742501865848876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945179827) (lf 9298140883638609985564) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696388745191374874) (lf 122608700391460) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8255266875) (lf 9002902902068126203924) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 105557948629038) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1004421478253002834) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 1098989367538040868) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 1135039060579942512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1080963973643829302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 8560090965708674318344) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 8707746001783609655338) (lf 3178821) (lf 3178821))) (node (node (lf 3691372583) (lf 6641602571436743295004) (lf 3691372583) (lf 3691372583)) (node (lf 102158438020455122562727954) (lf 9298140915524447191126) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 8707628891700623392780) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277173) (lf 8560181070686570725444) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 7969939304621831503942) (lf 1138821)) (node (lf 32438747504683) (lf 6715425576528734748700) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 1004410478170505224) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 8707854071681992327180) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 3825639445) (lf 8855274919476792344620) (lf 3825639445) (lf 3825639445)) (node (lf 51133398294557) (lf 1004410480452206634) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 990883183660941348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981059645553156100) (lf 927848738507571264) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557138461) (lf 9150404814656219037748) (lf 3557138461) (lf 3557138461)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 8117333095634495160358) (lf 3440913) (lf 3440913))) (node (node (lf 990878240020267148) (lf 9297933711458680799248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893197963) (lf 9298276008120105762874) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 7969885227341442498568) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 9002902918560800620594) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 9003002015344788996178) (lf 2483101701)) (node (lf 7315234859) (lf 837755297430192156) (lf 7315234859) (lf 7315234859)) (node (lf 119311441748167) (lf 122604942196748) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 747678905762365460) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11610988677) (lf 138549404860462) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796967) (lf 1135001672419442732) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637176920) (lf 122610042732600) (lf 193522637176920) (lf 193522637176920)) (node (lf 2105591) (lf 891810587452260388) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 138551552344136) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 9150449850652492824628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820872) (lf 74770549080072) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 990883183661088806) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 7084369458605781860368) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 113255335444552) (lf 1613965) (lf 1613965)) (node (lf 16175194345) (lf 666609713080860684) (lf 16175194345) (lf 16175194345)) (node (lf 3318163) (lf 1098986069003108408) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 89620667334684) (lf 4764803079) (lf 4764803079)) (node (lf 16174653585) (lf 963856087936204828) (lf 16174653585) (lf 16174653585)) (node (lf 66526426882121) (lf 1004418175557320724) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 1044916484390191124) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1224996691971784716) (lf 1135014320561684532) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543157) (lf 864790088797028398) (lf 4362543157) (lf 4362543157)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 945863679390810148) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 138549404860500) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 8855401024664405458996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 9002758780282980319240) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 9002983976757023670310) (lf 3359031) (lf 3359031))) (node (node (lf 1581217) (lf 1116971880478736400) (lf 1581217) (lf 1581217)) (node (lf 13893165199) (lf 1117005965339295822) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 747674507715854348) (lf 16443662515) (lf 16443662515)) (node (lf 3260781) (lf 990910671452045368) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9731907719) (lf 878304193461829676) (lf 9731907719) (lf 9731907719)) (node (lf 6863008549520194945170) (lf 864785690750468140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 122610042732580) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8707809040083765051412) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 107214866546746) (lf 10134659219) (lf 10134659219)) (node (lf 4362559541) (lf 138546787188782) (lf 4362559541) (lf 4362559541)) (node (lf 7315693605) (lf 1099000918718709842) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1062964968028782628) (lf 3187075) (lf 3187075))) (node (node (lf 1946329101) (lf 6641530507245635469328) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745223) (lf 981884780365381686) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 909801896486043656) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 8707809052178392956970) (lf 3293509) (lf 3293509))) (node (node (lf 126455045701766) (lf 774704902646890524) (lf 126455045701766) (lf 126455045701766)) (node (lf 1089990970752647314) (lf 9298276037806919712880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 972854491232010252) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3424633) (lf 9002920942854914785348) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 810737552788455440) (lf 8707836089169320017990) (lf 1138823)) (node (lf 129204227498123) (lf 810733700471226396) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045589) (lf 1004418174752014344) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 747678904554389524) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 107214866432046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864341) (lf 864785692092792876) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 122607492333618) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975724) (lf 801734195516096548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147990677) (lf 981890282822516800) (lf 12147990677) (lf 12147990677)) (node (lf 11658900736126495326236) (lf 837768492375031860) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16040911015) (lf 9002641686692668473352) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 7231925408891845099558) (lf 3178773) (lf 3178773))) (node (node (lf 516129) (lf 79169669414928) (lf 516129) (lf 516129)) (node (lf 1663173) (lf 1080969471201968192) (lf 1663173) (lf 1663173)) (node (lf 16040943823) (lf 9002902895471056437256) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 8117540267814424346674) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 89620667023388) (lf 8707854113463434182744) (lf 4630618117)) (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 1004421473555382284) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 9002758786880050085908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 837768497676632116) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 1080958476085788716) (lf 135801968418983) (lf 135801968418983)) (node (lf 193522637144096) (lf 129757338239032) (lf 193522637144096) (lf 193522637144096)) (node (lf 2056439) (lf 1044932977064558628) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 1080977173353726030) (lf 14563860629) (lf 14563860629)) (node (lf 581699) (lf 981883680853655604) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 972852292208590856) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424553) (lf 7305793449980110340134) (lf 3424553) (lf 3424553))) (node (node (lf 1826959) (lf 7084387473004291375120) (lf 1826959) (lf 1826959)) (node (lf 15906611397) (lf 119852807913544) (lf 15906611397) (lf 15906611397)) (node (lf 17248952557) (lf 765688905285795852) (lf 17248952557) (lf 17248952557)) (node (lf 3473761) (lf 1044943972181000248) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 981891931620196380) (lf 10134560903) (lf 10134560903)) (node (lf 16107536528) (lf 1134992876326420508) (lf 16107536528) (lf 16107536528)) (node (lf 16711885015) (lf 1062972117538930708) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 7453367392674450538516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9731956873) (lf 878307492667850806) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 1116991671687872558) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1062972120894373958) (lf 1925315) (lf 1925315)) (node (lf 1056889) (lf 1062957271447273508) (lf 1056889) (lf 1056889))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 9150666023434607001652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 8560054936911655288840) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 9003056034351061729318) (lf 3277117) (lf 3277117))) (node (node (lf 352291) (lf 1080943082922999824) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 1117010363385823316) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 8560036924712169029644) (lf 16846315699) (lf 16846315699)) (node (lf 3375473) (lf 1044956066809086008) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2885787659) (lf 107213927022636) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 810742495758942252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 129757338239012) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 8707836061681529323540) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 963872585778118714) (lf 12013723795) (lf 12013723795)) (node (lf 3959857197) (lf 1117005965339246638) (lf 3959857197) (lf 3959857197)) (node (lf 15906709733) (lf 1099000919121363032) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 1062968266563715108) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 702640711539064848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 7600923351756606799930) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091565) (lf 1044909887320424456) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293511) (lf 9003001993354556440618) (lf 3293511) (lf 3293511))) (node (node (lf 2617548809) (lf 8043555121041219354652) (lf 2617548809) (lf 2617548809)) (node (lf 64327403610195) (lf 1004379691844468744) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641320629) (lf 7305793435686459179020) (lf 136905641320629) (lf 136905641320629)) (node (lf 3187075) (lf 8707809066472044118084) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 8707908146763358076998) (lf 1204363)) (node (lf 1053936882281627786) (lf 9150395794262824747036) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1761367) (lf 1044957718224109576) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 882786895388770324) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 113262784528430) (lf 10537246859) (lf 10537246859)) (node (lf 64324987297813) (lf 9150449846254446313516) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853149) (lf 1044957721042681906) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204256988) (lf 909820588183601188) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838659603) (lf 1116999922857476160) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 9150422829054728552500) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8117369124431514189862) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 7084360451406527102992) (lf 1319067) (lf 1319067)) (node (lf 14832722117) (lf 9298086860234290741312) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 9002956938666584981512) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408215) (lf 9003056040948131495986) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 878301993364799516) (lf 8707908158857985982556) (lf 9463472261)) (node (lf 130303739125901) (lf 7600923335263932383260) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191327264458147414166) (lf 122605478903828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 7305712375291212873748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956871) (lf 107214463893556) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220062870) (lf 9150548925446248644652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 1004418178778546244) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 111055640920100) (lf 2023647) (lf 2023647))) (node (node (lf 14563844233) (lf 117658683621460) (lf 14563844233) (lf 14563844233)) (node (lf 1630403) (lf 8855364995867386429492) (lf 1630403) (lf 1630403)) (node (lf 136355549880548) (lf 1098953083654012936) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359023) (lf 8707745999584586399782) (lf 3359023) (lf 3359023))) (node (node (lf 270365) (lf 7600923328666862616592) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 1117010363385823304) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105585) (lf 891789696731217932) (lf 2105585) (lf 2105585)) (node (lf 3162467) (lf 990902974870536248) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 1116999920441557020) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 1080949679992766492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 122606955348004) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 8707745989688981749780) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 981891933365026870) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 927841584031383598) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1004423676739420234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056833) (lf 1044943972181000228) (lf 1056833) (lf 1056833))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575865442498) (lf 7600923349557583544374) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930605) (lf 7305712368694143107080) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1062942977796014122) (lf 3473729) (lf 3473729))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 63228026200147) (lf 1117024657037197396) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 7305676342096147333132) (lf 66528306159701) (lf 66528306159701)) (node (lf 3482023) (lf 1099005860212703288) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403029131) (lf 963877534184423468) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 9150395803058917769260) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675162) (lf 1004410480183771174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 1080966176089964602) (lf 14161436819) (lf 14161436819)) (node (lf 8389091373) (lf 1117012562409111598) (lf 8389091373) (lf 8389091373)) (node (lf 15906676933) (lf 1062977070374420584) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1098999263142838308) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 9150287701274697891856) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098123517960) (lf 9150449853951027707962) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16980484269) (lf 7453367386077380771848) (lf 16980484269) (lf 16980484269)) (node (lf 3195211) (lf 945853783786061874) (lf 3195211) (lf 3195211))) (node (node (lf 7046750217) (lf 810733698323693596) (lf 7046750217) (lf 7046750217)) (node (lf 51132995624981) (lf 860278797419986952) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461493) (lf 7969885229540465754124) (lf 139104664461493) (lf 139104664461493)) (node (lf 3416479) (lf 8707836088069808390212) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p27780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44761a1911ca1ff077487f508f83be423a84ac327212945963148b5083df14740f747258e4a06728b1c03b06994586086915fa1d20d328aec4cf0c051cde3f887368f471eec3d147518fe21d423f4c7e90bdd456e0ac8186a2b317bc71bc34d0fd31dbc3f44e319c6238da8abc05d2195455628d85130ca53ce62b5857309bd0d9e032851d06cd0d3619a834c9cd7134400e90ca9cb70c9c30f81270579396636f84b28d6b058435a4e339c660fdc208840d1cb138ce71984050802396a719ce6b08323fc21f6c34307d938c67188e3308323ce2718c405080238c28a9c419080a3fd28a8c163017a06e28a7c6d7229a0f743d287a7100a1ffc3d8879f21c6064c21547218eca1c828a6c1530cd2452e1ee8466a29307340a151478ce20b9a1a8c04306a145162548458a287144c29d51418b26164426f513f864e049c15c513d8dae438c31c913b8f6a1fbe3f887eea27306fc24a84b2a26f144c29b51358b5e0952817ce6120020fe47fc4e7d9cfa401c201902ea2671abc35b8694a2630cd401d810b21d20d321f6c5d907d944be0ab809d030d3d0637185770d2d38de71b8f4908063d02896cc5919de100c66543ed81fe0fb2232c15107ba1192174c32505d144ae0cf81a9028544a60d381b50285449e88c9125838e06a40c5512381ea0fba890d11b03e1447e0b082ea83e301640f8511d894e12a41f4511b8a36145c364425f83b2097a88cc1c70285445e1a180f507d9445633882e8a227444c71183fb1c4d444e20a84031dd542a637190a886631b94198511186860fb2887c1cd0295443609382bea2170cfc2888362a213076c28981eca0ef0c8c0e783308e7f41dc39f5107816e0922882c1c909464402175c32505d5440e192867105d544060ac818ca1ff15640458220a1f743ec87e4349866a0d2287ec1d700ee084280ad0151ffa0dcc7f1473984621ce280ac37906da40521e4c3c9072943ee83a8702a1f31adc3568658a1ef04a422050f5806e43ba879c19f03520512878c1d700f60842877c4ed069d1ce62768543066a075c03b803704221ce41a7476f8f5e1dba876c19f0352052a841d08302151c6e3d7871aa1d716ec2d786c8a1d31dc438ec75b0e39439e6cd8da708023612872c4cd099e19f282cc51d20b1438e22984b2a1c31b9434d50df8b160c8405b82468fb31ff43ff87d8a1bb1b6c25a507189d641c286dd0750e591d1e3fb8746a01b403410081fb1d0d403679381f71d7505360a684f309de40320a6ced709d63b620a4c1490342053286cc0ff07e11bfe018834b00da1bfc3b450b9863642e286bc031069507be0ed806503dd1d7618d86db217643043ae90d5900a1cfa38fc4b502ee1ecc3ff871ea1a7073c868c129029542de30990b6a19f1b6c2c483c50b4e41dc3c450cd8cda19ac26f50cb83b607ba82cc1db20b143261918330a18f19bc250869aa18b054423450c38b16169a860c58b03ce092285fc1c5217212d485ec7610f731eec3dc50bb863e0b2485cc1c5065d42de18f81e70b1609240cd82b2a16b01140778028a167049c0e7814aa15316443645091894e0c9433d86c8a11f176407f82728323172426f861b0c0d063e0c7819f03211fe626090a90acd1f36285805306b11bfe3fc86fe8de7037403944e189c2423c7e88ec309ee3f4c27c8fd509f63e9c01e86f303a61be614d823503c51bce39986f90ede1cbc37987cd211e3f4427d8fa7066a3b0c01e84f91faa13dc7e984e10d0608d41a78567212215047de50b19d860a6c7ea465b8ce21b2232bc65b0d5e195a857d09b0e5d424620c84130802392c7e78fc501ea4242856c6810acd42ae3778766a12313242638401212142a63e587f70f7d429e0e98035046e078a852c5410ac5428e3418564a143071c0a35099a1323cb284fc34b0ace42763b5909b8fd61f3284cc1f91d85425e14d86830be1423e76184cb098607e41028f2d1ae601640f74739a11e1ce237bc6f70fce17c284ac62902660af2849c0e500e542467e2846d07dd1df63be908f8fee1d9a846c017001e01ca845c13b026a06e2844c5d70cf609d2843c4f3053e078a842c10d21071cc438cc7d50e31420604c877d0fee1c0a83fc6430c921b222b4c6470c9e1b222b2c5690972159283ec5410acd03c6040821e81df03c407781b8a0f713ec27f8f008d3f08bc752469d8d3a1ab434f505583be0a8482a5079824e050a3bbc7af0eed41a68348738a0ef20143eb47738fee1df2377c6ef0ee541d63fb8738a0e709e408d477f803e046a3bac7750efd1f2609481b88f2b1bdc3ca46f18de21f22838c6830acd1d2e37b874a8eeb1bc43ba506f867a0d42836c56720d71df4834c7f70f95419e2de85388f0b03cc08d47498df21e1239dc7490fd61cea832c0f50235418e06990618f6e1c463ef8710825b04b40988028a0bf04bc0958028a0bb04940918028a0b702dc068505980ca07c2305c0830445181630584c70c092d8e16782d3058a2d8a4e9c9d9089a274a82bd05707e6101c7d250579f4e0fec7e2505581e6173c1395053834206a40c65051838e049c0a5504f8d661ac419f834107a141360d181ab0319412e7ed829b1d89412620983fb1f99363e1b5837906ea363a35ac6b50d5a084c1755047a08e0a4413d828d1d71411e823828505363aaa823cecb05023e22822c0450235) (ReplayFast.packedGroup 6 0x435425b90c1088e42cc587473782b6063238ac7110e4d1c3e3eb85a48cd714ac03587148abf0564881420995ae26a42af83d3168202e459d820914fe16e42df81c3143e19ac39b86d116b6128c34d8671163e1c3c8c3473783864602387c70d041e43548df466b81721ec43db90d50e2246fc11680ce841326a42af8ad7016e093459781c307a6461c59d8b410e1e1c34388806b0b1e1cdc86a87890ebe1eec1e290b907ca07d40fe8355161e4594104455fa1c6157c85b8b5b04ba287c0e586e50cd60ed48638b4a8cd712140c6815b1695157e53f8b5704ba26a48b487b70faa1ec43d281c3143e46ec2ae855f16b61b9425190c70d361a745a9865d0cd619c458f815308d20e048ee808f237147761dd91db8a02181a8ddc5a30a562cea86fc58b016e1ec43db90d50e221f5486f91bb019d438e871825aa3b31abc35b869aa3af159c8eac70b0fa5438e56b90e316b62d5c36d89a90386287c0e586e5236245a424291d3816215fc880818d0d36055c8e8c66d239f088c12150e3943e02c487151cd838e4402871cb5713522b5c12d86db0386072c87191cba36245a28e4c6710d35471e2ba869aa38b188436451c38b1e0f0a8e0c5d30d9146fe2c78210a37b072c88051bb846216928dbc7610f7212da8dac037013146be2ab8222a1c7121424490e3031945e60808146a2e702dc0674a1f943e26a40dd91b716b645e42df85b9230e2cec8d787110f6e45cc258517996ae26a48bc86db037646d425a51b9a0c601ac59d51b783761b448d987b70e22461c5ab91b5a3622b5a8d9c4970da212d28d8c7b70faa1c443d890d5016e162c86187bb03fe03428d7c48509161a6c3378b52a35b140483747c989521f223bdc77b0f6d46ae08a8111005146a63d0842c96972d4c2438b4aa2eb45d42d251a78aba0eea8d2c7350ee1468e83084b6a3434354386519f8362050a8ced05f057d466e05d83c4814719ec241409b8146026c0145199824e0af2105c06b21510826104820b03ca0b244028b0ea32f144c8cac0592195464e28990caa323056c240518f80d603428c6c51d06c9462e2778237214e42bc2b3517fa2fe0f0a8c4c38b0d47059433d84808b531af422145a38b521a8c2d15187967601ac06880b907a62d028b6c3d522da2cea8c2c20f0421460e3898760a30345cc25b517f87020eea8bec4f90a7545ee3ea85a6a2f312545a551778b120d541e25175a2b212da8b9c451169545c602b8072a2df054432f914aa2db2d0429585890b4d45ae25a91598f721f828a8c58f0491453e28981f08e2b034438a85a6a27b197c23351218362052a886d169220f418406850ef8f861ec2871c15b16a5015e02a8057037114de27b8536a1af04040a15063a0c645a23f1c19d0d551c5638a87e2a17f13c48ac50bb89ee44da85bc493169542b632f90c4a15302e4068509f81fe176413a5097801a006408d43c986820f22843c335213d40be308914e900f114c89e4805864e4432401c1db22411c7e0df871e8dff0cd437f47ff859a42da3fece33205d1fde36b90e28fe313cc84b47eb89d642b23f3c31b217d1f7e25391508fbb19b485447bb8642441a3d7c33521dd1e3e19a90d68ecb00e484343e58dbe42ea197c03f0de503c60ee80f0848f0c6c19742118642091a0ebc1d704210d660e0905a866f0cdc1ac42b3863e0aca124c321049109161908244870f0ce41c341e383a6078a130c1d904c10d2e19a834a868f0cd41a3434f866a0d3a19dc33b07c90d5e19b83568e471d9439147638eca1d8a3a2c7650e891c563b28714833b1eec0ce475b8f761e3a389c7bb0e25002e3ad800a8eb31d6c3ac47358eb61cd2385c75b0e151c063ad87008e131ebc38447978f5e1e5a3eac7df0fb91e363ef878c8ef71f7c3bd47418fbe1d023cdc7f10f351e863f887a08ef31fc43bc47c78ffe1ff23d3c7ff0f4d1e663ff87988f8720143e146fb900a1bea3d2c8050f491e76402879c8f1320143c4474f900a1d3a3e2c7d50fcd1d5e3ea87568f5b1fac3d647818fd61e023aac7eb0ea91c163f587048f7f1fdc3df46ed8fee1bb23c8c7f70f211aae40386aa8f87200c35544c18f8613023e0c7c109811efe3df84c08e571f1c26047298f8a13020cec72903391c9e393819c8e471cac0ce46fb8e460672005c6fb00151bd637a800a8ddb1bb400546f983a613ac37c438986720e221f3c33b07cd39660e28e58a28f0c948a34351867a0d42198c323066107c60ed81f0a1ef12a487b5115864a4452882c0a72209448e1a19122a2d3070c86e50b98dbe42e2878c54721e143662ec90d8a14f13bc853508983be42223e6c3370f99459e27d906e87a312ac1e8421b83ba086a10fc1dd043d08760ee821c88f7129c23d439586820e5215dc32705750afe19382be85830c9c16043e986860fa2176c32505d90b9e19282e685cb0c9417241ed83b607b20f9c1db03e508860ee82208c170774305426f83be09ba139c1df04e50fc61a183f087d70d0c1f541eb83b607aa1b2c33f06c911162548444888712a422144418952110215cc32705710af619382bc84ef077c13b427183be09c213ac1df04e9088e0ee822286c70cfc1b1435f867e0d7a1b0c33f06c10fbe1a183ee887b12a421e443f895210fa241c4a7090511fe253847e88fb129c23e4481894e12021b3c33f06cd)) (q (ReplayFast.packedGroup 6 0x45642d35297846631d28bdd17b0ebd4a569498c34a5134a2461c52938952129c94652918b9a4472947c76f06954a3607a83eaa5134a24617528b86864362944c20318514a1e02d8360a50b298c941c48914b94a0633d816505d549fe2a08c1389da304a8c6c06523191fde24985e10fee44ec31d527d8dce196232dc6e30cb52ffe03c8bfe8ecb08dc3b24d598452356268dcd1b05120a2c68c4d1b9a360a7c696527b897e0f9a939c23324e5421684290a6a4f31c740835277853608cc0f152758cde11ea939c29902de42140f15271843e49be26690caa4db01e404b526b82b6120a934c1c7030d499e03c8541070d49962a1823121f9498e338869682171c740855083a106429a930c129087d497e35b86af0bfe1a5a8f8c62923e1436e03b822903ae436c92ec03d03c541b603c854120da0e1a3aac1e306321d543975255806a00bc686523984260584172426181da0a04130923903c51c3e150870ea48700f427a834ea4731d1c396523781da171c1f352318d2613f4304522f81d20412916c00704c1303660681e2a3d7150c2b34cb38e661c6c08247f58ec61fd2649c7c50f9d30ee36c863b0fea1d8c1234a91861a2a42615c4c5184313543004c1d83ea32ca60cc4cf098e14ea609c34f213a158a608c403069d3036399876f069d3016191825a8fd7150c3f54bff88ba0e225facbf5183a49545ff82052406490c6024c03a15e158a5facc03075e2ffc9018c211822303492a8c1d09d208145fa92610e5e426c39987090e5a1dcc60183ab072e30446069255183a13a460c8c1320fa15048f54c219856495460e8bff240608146104c2b875a300a608cc0324aa2ffc112922d182230ac1148237075a324a615cbff044a48b492a8c2b04560eb461d4c11875e300e5ff8c03182249749178bff044a48b492a8229246d304692a8c1d040a303492a8c1d09d249846069255183a13a45ff92310e661dbc608923917fd300e5ff8c0324ba48e2601cc03181a495460e84e924be498614081e2a4bf495460e84e917fe48c4399876f182330441a54c0397fe480c5ff8225245a495492e8c0304560ed4610525da4aa081460e4c0d97fe480c92a802f006a00f460683af17e948be9018bf4983b2ffc901922f24aa30741008cb28e770b6439d525ba3aa41f292cc1ed098607ac92bc00d20dd49569178c7317fe480c5fd820718c5494e2e69110a4a31a1c915524f8c9a052a926c4d50445492e3268534a45b0c94193821d245a086a924c2ab054a0c94193924781e609da5b9c2c916e5491627e86930c01490e192832703d6006413b84cf03d94906138826f099e48fe00c81f298230dac1bc8c10a47b0204111523b80ee025a91cd203181930469018c10a46f480c6015235864a48ce2ac808b044548be9178bfe8bdf139414585c50bdd48c61939058a45f0c9c884522d899a005c0f9522b89de078c857907ca3d701e48f58098a4531ccc3848098a44f016c1b2407b80f6151c1c4522580f20262911c2f3061a2e32910c5b50a7917be31884110bdd487e2e68600a43b0c045bc521b81fe176413b52198092459a90bd09b0ac1485638280968e77000400181d70e760982909c7d70b4d2c861798b20a423475404c520f80ee0262382c7050e5d06160c29044a41b284c50882f51441482e1b98507009e0cda904c42f222d481e28883648677171c076833a990b14041a84c7b85922c9a62dc4fb06a12ffe63d8c5b040608046428bff06460394902c5bd04b5480e193920180b207aa8ffc31d0cc21f0a8c0c1a3035646028fed1fd16460bd458951fd85f60c1c5ba51c18bae47028fdc5270b45470e05d91c28787070c05c83c3096d11fe05381c9031905560b2867b08fd02f605e80bf005101c60ab815500e201bc01451f98da2122425a51f78dbe47d250fc1c3143d47d60e184b6a3e71cd43954265a0be00a413282bca16b02040ee90b497d32fa4561848b13f92fa6244849713ed2f965f28be9089a2f0c2448bca97d3293c24b8bc097cb11542258be509122fa28f8c133088947be308863a81f303f407c81b8a3db14ac1be51eb89220e228f4c32502b206e28f3c15905d5479613c916d208d478e2a7821ea3c3056488a470f8b9e181a29fc7c30e1d14f629e84c30a7d477e36781c30926472a8eed061019d46ee01f80b2a37346e40af826ea373423c8dc8270a36706fc8d951b98bae11fa8d4c6b721120af21e1c3c30f1b1e343db5187816244028c1c2b90c4609d28c0c0b1030d45b6079826ea2cb04cc22150e38252110a867c343068211f285bc15903151e2e8d4878a96b701a40684b57808a02ca5a9c15108cd1da638587708de31bc43b44b518082015c0144b4b817608348df4b418a320d9259dc127028d2cbe26284d50c0d08261098208963f13e43034b0f838e063256bc7a70f6529fe8c190b8943f02e406749a9a34a0d323a5c129088908261348028832f08241eb81968deb1d2c37a475d8e7e1692124c15502ae00a20cbcb570eba06540cb820907aa2d042c48b3b0db62b5c295916d219e1f5c1aa90d516a243041248129143e2c3a3aec20907aa2d043ae80bb15ad1d765ab820913522cbc1ea8b410b122cec36d8ad70eba14ac8b68b0f219e1f5c1aa90d516a209240998a1f8c52079415f49a98412039436d8ad722da0c843f087d70f72) (ReplayFast.packedGroup 6 0x336c67780790a82151c6768c91012a031c2dc823d04ad0256209803709ce0d3c3b8870b02ea02523a4c3850e92337c60a820518d5337e09f893e8e930f8c49f83850e9231e4102813f18491d2625f83e3001624fc39483fb006e0e14273834f0eda1f143a4813f19be17ae34285ea99bf18cc1028c0a99a702e40e18783a34603423a4c93f027e0f8c005872907f60e1422e84a717fa0de45db4729870a32f46658cd30c663292004c45d06722ffc3c187490f2a1ca400483e699a7332c9498cbf07fa117435986bf0ca631d249fc00b07c60e1435986bf0ca224fc65e8ccb198218c42048c7508ba32769498cbe98eb129c5ed493f8d7e0f8c359865100160e1463a893f193718cc3188cae98eb0e1467b86bf0d66194449f8bd38c6e32e25e6c45d089a2f4a49fc93f19ca33dc2039293094e33bc4a5c45d17b524fe35d86b3094e104c5ed84890d322f8a395c0f304e9002e1f1800a87c303941ec400b801600d4638400b99fa4a4c67485c3070a24fc2728cdf00f20ce435984a90d7e129c5e68cfb0a82320c3288cf107ee18c45eb8bdb12960f84210872b18ea002a641c6b30d7e194c8a24bcd979a0eb46624bcda34e4a4c67485c3127e139466f80790672129c200834f0ece1dc438587350f7e2f346388c8304662ad2641c4a7044a15fc04c8cc706262f725e6d29319d20ce425484ab25620e0c5e6493f895212ac284850719060d9c66943e3870a4a446708c1f1a0233a466283e307ea33c409f893f183531d69578cd2927f081463843e3811e0e146708c1f1936340466283bb006e139c9488ce900f2069c0d784a7069e1d9c3c883e3246e32741508b4718e2063463a830f14b90f8e8d384fd070a139c9488ce9067212a425592b112862f3449f8383256603b41f18c9d0f7e173c15085050c1215b426f52b3870a12a437692af19a60dac5da52b187c21bb49578cd30842013c678813f18354abe02684a909560d828d3c1d318e1340664d80791a02469c1fd8c672557080c65251a7a52232fc8d384e7006e101c24a809919ce1c2c3b8834b06f24a7609f8c169a03326c03c92911a02117465f84e7006e0d3c3b8870b234e4a5e0ba8098a34f08cc63650818a9e1602680c4a7011e069c0d78175031a297267cd1590b49326e9488cdb19be32f4273803707f60d3c3b3879119f2338c27e9081246e326c2e782a10c1205d4680508199be4a4466d83fb19c6337c04781a7035e12242458d01031a298a680c08f034e06bc2bf818d18d608cc4f94cf9811e469a679c20518d93386948808f034e06bc2538c53189a0624627845d19c229741fd8c4919d732148944ce182ea314a663c4e9006a078a64fc45d246d321e2e780f3054209d263ac0350ee21c2c1018ca900f202640ba8cb098ab13d492e4c398e461ef4258450b80a6142c1ab4707a27618fa1c2cc75190e331c1c28cf9187233ac1fd92ab19c21c1c2768541007a1ebc3b5909b0d0e08d42b34c39870a33e43838c87198e12a4253834321b2327c9498c550076105407487af0ee21c740b98106870b1c1c9558ce1190e331c2a08385094e0ecc61c8079006e33cc25281691a024a7462a929319d60f7411c9081071134062538cf3094a05a46438cc7076630e401b92ab19c201e438387af19ff1dc43858239013133ce1d98c390cfe321c66380372556338403c870709da15042ae83850d761acc34b82392522159c67587cb0fa21dcc3b7838907ba1eba643c3ab196a33ac6438d010e0e15749558ce10d761acc2538cf90d2a0ff422e8cd58d022f7265ac4a9094e0fac88e8011098e41ba643c50106a244a460fc50116df01248374719895212ac94347078e0e30e41da8cfe8e0f33fc9558ce1036a12a435f84a709561c1c1d88cf9075a331c9488ceb08ba1c641fd8c5519e604fc65a8c1f237e0db466a8367190e0afc82a8b6f055e327a8dfc4a7176d33ce253838519e6112c5db4719811e069c0d784a7020205c40c4845d07fe2972383ccff0e0e0ec467c47079a024aac670807919fe4ac494b91bf18aa05c404c87070e324aba958c037075a331a8dfc3ad237e4aac670845d1a02331c20983850d6612a435f84a7176e112c679865308b14abe0198171082e0a7408747eb84621faa085c10b0ee14aae955839d18714ab62538a6309162f72955d2a9073633fc0478c75046e090c1cc8cff011e1aec35981a7035e33e434d818d0d0e05d44fe52a9894e12ac953c08b0ab20e52952c5cf04e94a8e33f84a4a53f005c05951bfa52633aa5eac4a9094e4a2a52dc6bb0d661a6a4a0c0bb237d0e161c2894119f21aec3598be717b2296c532c3b50d35296e2548cf9090e129c24a8a65034e06bc0c649418756331c1c2929d18aa4a4c67583f519e632d409f8c1f040231d21c2c941070a331c1d58941894e12a45e986bb0d66069c0d78cf917ce122c5ec8a5b1282338422e8ceb223a4a4c2e68189076a1a524a0ccf90952129c5e9848b14b6069c0d7839d03190e161c2839919c10e1624284a709522f4c2558bcd12820e1494f8bd50b120ec41d98cff187243d401b87710e164a6c36d8095254306fc94c84b4a53f16741d883b319fe30e401b823924fd2f9e25484a70912124c5e94bd98952129c5ec848717cd43a68748106a53b10642018d01252233aa8bdd17b048d4a6e36d91692533))) (q (q (ReplayFast.packedGroup 6 0x18bc04a8403040632aa04ac62f012a4aaa156c0950952129c1568c7f1996101465f83eb223a006426790ca855b18bc01c84e9012a04041b384a9094e10641b5912d19160d0c86c83eb223a328c0738019099e17041438a5904be0ab40f94a59a51e1d32317c0950c5e319c20c8c788c5f18bc9488c6c8c5f02542018c66812b0254263911d0a020eac31740958756040404a8ceb0c5f18bc67e840519d118be20b83ff19dd025625484a7012a0faa1b3c3670c5d153695486bb0d6606bc25384ab0d360bac2a6827513a7007c1ca462f895212ac317493fa4ae0d823f5ccb303c50d9e10183668ed312a4255835e8e9304048944367895212ac653836718f91ce61468281192d18b600483b52511118e01e834a808f011c8374423987e1d241c2439f989e4a2c622405186de0dac660400b8386418a004c009073600241c28463084618b49548c4309c60e7c624803700a2002c1a5462d870a118c21180092552310c629862d0a8608c4271803700a21a1c843442388c6108c00492a9070a317c1cc8c710e720e5c63347398a8608c403b84e3066a00dc3b48c79252631b41fd90f50e721d9c3b8876b05ae1e44385909b190e02642b38c61092248da005c543046201dc01b800a8de31bc41a54769866a104c3f5909d21e9118e63b8423870a108c2318203196d1d261018c468e2b023c121462d872e3122028c05106d6312a231c62d0a860024954842308c600d41c284e90e2a05a4907870b0ee21f4c2b182030a560d2c1cb8ca48e2b0024211862d0a864aa4231838509d2023c35d86b3035e090c175839707321a6c3a481750e2a33142b383130602436a3a4c035241e27ac4fe870905f61ccc85347158f961f4c83a873524ca0be4853462d801218b41c246518aca42bc853462da552080c6464463846e08a464a4423873600221f1c34f0ed20262005c4a7190100263168009001624fc5e68be30e2a150403c8bf9070a138c9498c7507c6080c0fc8423070a1acc25486bf095604fc3288cb90e9232bc6558c7d07ee0d9c5eb8421194d108e10286f918490f8e316800900161c54949838518da31e452c83e317fa0eac38a8c2318cd0f8e63c8bf30d6612a435f84a7095601a4072813f18de19441fb89d317ae2f6c5e781c30172108c23183e28c5b0024005893f179a2f8c38a8bf900f215041c284e3191219fc2b387d10ede31d4641862c99130024005893f179a2f8c1c284e317f21c5403c854118ea320c25384a502d2026438587710c5b0eac6338c230c5a2ff409f8c6e98eb129c399872f0e1231d2641c38517c61c542a08bf9040a429c101827907563294605838509c61acc35f813f195e19641ba86050cfe421a38ac3850e2a31aa640c7710ed61c2c63ad09b0132159c62bc1692545308e1c28bcd0012002c49f8be30a8201e45fc84e3094e0de43c790870ee219fc3858099182b05a42524bf9806a00dc1d58c6697c72f8c6118385040a31da5f1cce317c60e140da86b3034e1afc5f88059027e432432c8cf5196e0afc5b18637032d2fc6020909297c701e419c8279252633b41c281b50d7e32dc5f182a118ee0af465081d3006a331c07685c70e5a1bb43a3804d04be0abc0f58c8897c71aec35984a70d2e2f4e08b84a4979b24fc11c823318ed2766530809113b129663198c64927f0ec400447a3855e31fa38ac203195118be62e836718d118b61ba834a8bd7071436f8247217a39621abc7690695002e0048c4d06ae002a1f1c71501a10d5e1d58c49006e0e14273836b06960ec462b80790ed6426c25383e302d2129433f835687c70ec462b8c49006e0e14273836b19fe0d2a005c009001600246268c4b070a023c0d381af094e139c01b805106960ec462b83e30cfe15160c384a487c71dac84d84e706af08e483e4051895212ac1bc836100b62fe2005c3ab1891002604783850952069c0d784ab07c6002c6298c4d0312002449f805118960d9c38c8c4103fe2fe2028cc5918a6312404781a7035e0624223805118b2314c624841306d646fa028cbcd0826139401b834f0eda1f143b386ef06722fc425484a708ba117c627834321b231140ec85c50bd618b431787bf0a8a0e0c35587a314b2109c215836b00a20d5a52cc4a90956122c52c4bcd895212ac284850718820d9c62545eb8b8a17aa49fcc5918a6312420983850d661afc2538c510ca218c449f8bda801331640048384929731d449fc48b14c11ca62458a548013139465a8c4f0b860ff43948c4b0a0e0022394c4a909560d7c282800980120eb42a08c56812b0044837400b87c6002c04a8729127e320c94986b30d7e129c328894b179a11741f98bda979b1aec35984a719de10245ed848917c60eb434a494b894e33dc67383fd129524fe00583e3012a1ca49498c830952129c49f8cf719de0fcc5e6493f870a1aec35984a70c62339c1fe845d075a1a5466a8cf48e93326c5e98cf68e530e1467287490e5218cc65447498d661afc64186508e5333949498cdb07fa0e143948c8319b91ca65dd837b06de305438c8ccc812b002c1f18385127e4a4c394833509ce00dc04a874919b633941fd85c3069e1d9c64087bf03a631aa640c4a9095614242838c8106ce33323a4c38509ce4a4c66f8cf30e91337e01b83fb17fe1df41a74749a5264a7204ac00b07c61ca41c292930e92) (ReplayFast.packedGroup 6 0x42e2984c36d1c0133ee36d9174971f17ec3294a6b86120bcc54742a984ee0aa251cca6b05ea0c3451c4a6b94d60bcc5c749c98dae113467d87928ef725cc4e446c3835206c4046905c8aa71b14361855304461dec04181b8935b0bd44d65307888a24523fac7f50c794c164e48313133d4bf684f91f0936f0c1c97e497392e625d418089b6a6070be417d8a4a92e70bd41868972a603071425b52ff8afe438297ec2fb16f915ee2bd84dea5f71f1c34452f981fe0fba97bcd7b06da3eba97ac05f08894bce08b9118a5e3045c1554f8f84c63e3c1744c958da23252977c1c322394bb69768307061a25ba976c981060a26aa1aec35d00cd4bae7d98fd106d63e9a974c2f916e91dee04392e286fb1dec1be52e785ea28ba972c5cf04e54b5696a8b2d16fa0be452340bf817e019a6d0cffb1b420db480952e38aa6088a970c48b092a2eda96cc4c325b14b7e1778305060e28ea96ec2e904454b6e22a844d17294b66262859aa5af27fc1868ad8a5ab4b5450e82f316394b5618282ef146d405603f807d0371017e02f8362885b18441aa901508594b4e2a9821ea5a3021c0dc52c3a0ba4b0c01452cf860223aa966c263222a3e3e0d482bc99ef3e3c3d6487799ee18f243ac87710ea137a964c355259212da965c50d0a714b263c6919aa58f006c1b152c581e60612961c11302854b061a1833f23e221fa539d2c113ce0bcc53952c1860a0bbc4f552bf857a0aec09790caa57b098c17452bb83b6077c15d52b9a27618f22ccc6b90d621a5a2cbc5990b2d4ade4fc830d158d39be36685e10c75397e73783f51cbd4ad618989eca56712941dd52af8a4e4aba21ec343067e10f2445c1df0686176426f48899112222c26f52b184ce0af2957c2cb19fd4aae093910ea547099c8cc4abf8cd2054c23346a188aa112c55f46419dbe0db476a463d8c821a8431e529f82b60fba94ec2cd19fd4a3e0ad8188a51706fc4ba5289a222120a93dcbcb177a179c59e478b817604843c551918bd2065a3c5c3550c2e1e2a1bfc52d06fd12862509190a4e71b5c25b526584c6425292ec1330581495e24a84b0a21704842154d1b9a36442a92ac6d1092612ca3c5c78b078948de1319114a42f06a41605203890211ec0af9110a3df1b6c25b4e218db612ba62fcc5f1c4140560cd83c49b0740546c151bf86f20dcc76651a7807a0d3a8d1c2dd037145fe07d81b8a2df05940ae83eea2cb04cc15f50179ffe0dac80b51639c2634541b98e02a03f36a4804836d203d1d3e90b872e85671d3c15951618f721d6c25784b7090a06548bf4d1b9a36349c1438d68a25b0a7c20c8be69c433b8c710828b1d5d447636b8706a217346c69f4d8f8c261fda6c1cda31b1e360a6cbcd971b560dac6c550f59cba31d473f50db87de111286cc00d253d420e75d90831a5d430684e87aea10b42148608d3106d234ca860c37106ee3b32843cd3f06da3b8a842cd371da20db476d508386da3af23bdc77b096d00b60168d30a0c70d54216502f81e609ca7f4c37306f23fa27c7c66921dd38fe53c8abb0bc62ae2680c01f01651c1e22a8707096d33fe309863e99fb016c8854cfba27612da67bc7ef0fb5167e3db87d50b3d2b262f485e7159133d60e4818699e7016c1b14cf1821a001c04c4ced802e087a130c5c704c133ae01a90848aa300d484143c98aa20f22674c4ed210d126e1fd849a9847121c6114c11807630423fbc6cd0fed320e226902e9007480c4014c538a1a320a3d6c1bf0f5930360e18c5297cf13d46064be389ce2f8a32dc3250cb51d960e9876497b32f9c5ec4ce389da41f2670c1cf0285337e0e0917299bb123c8b74465891e119266dc3212181118e27a846299ab00f492a4ccd866a43d2078c23b01e133163729076996f32dc662890705e62182662c2f5061a210265bc8e912420c044224cb389ea10546064ca981de046a650c62922c9327e27c864d2285326e286850f0d911fde22987f6992b12d43c683c4852f0a4c14b8d3e991b018c1b04c89835206840c44c838a9213dc26f4c81893e0fba63dc51506c531de02f81b898eb104c20c8e7a98bf317c14482871ccd317e71f829f1f1d30765fa81f918392fe68e082748f5b122c2594793889a2fe224dc45d193e126c3d6879294330bbc1798a188b2f165c26f4c53816e47748b447e78dbe1f9a622c0b90b120f12621c5cf0c01303601e8c0c985f02041104c298396432252cc3f90822103c52c8cca984711248a68ad709612ffe0e191f897f31b5c8f74bf38b8a097a5f1c36b22c52f3614c8233198d0cee210833a94b34a4465f409594b22f8c04a852100122f34617409594b22f8c04a8bf317f20ebc6334bf994b208145fc83af181d2fe66428ca497e72fe4274820500724a445ff8c85197e2fcc6184bff982e03ac5ff4bf9820233ac6334be38406081c6338c8517f929661b3852109ce0dac52c8be317f2080c6148009006605bc04a80eb051e45825ffd27317ed2fe6632852114b230bc004803309ce02545f18bf381d649ca5f1ca5906ce0dac27392910a4230d40048033012a0d343b887350a420024273929118da0a64119925c97b705cc6384bcf85060a646304a5994b22f3410182070de62ff25e6ca5918ca081460586f3807e01643794a5998ba080c63e462f98f62c22156c45d24f62ffa04ac2ad2522)) (q (ReplayFast.packedGroup 6 0xf6280cc385040632c2807d0190802403a1f3c5c307cd42f69c290bd26214ed6246914c96a7123c5a9479f8f4e1e7a9d9c5bd0cb14ec60e480a503194ebe288835ea75b173487b415f82c6057a0a2c1c702894ea60b280a307da4ea29d5c165275319ec17453a78996137430053a589f218020afc15f00514e8e3708654a67306c422240a382ca028a339c6730cee137a342c4f307fa1a1414d9338a743143c31084dea73f0a6c5f345ad8b5a1b22851c239214541b683685e9214d4e760408028a73703d401453998b8e097a9bfc47107de0fac31090e2a37f0fec5f3406f80de443a7b2c54107113d862c48495249538f622b937e9bff17d42fc85969bf30c9c30f86c89a77019469d45338a6614c426f428b85160a7c1448e3c9aa73d847b283731aa534ce6fc8dff06d63822320cd33237e190269dc51d06c534ce69d8d3106d634ca9cbc62508850a2e70f828b1d594e5626684c50a7549ee93d91911666178c5dd45e7a72a25444b485e7119d4e568c8894d0bc623028c8c5e123214e4e2ea85d10d914e4631086c90baa11129c7c3fd1d9d4e362008eea8b97144c0f945c98b961724364538b8cbe123434451518382463a657c0bb22a132b66578cad03714c2e36f81c526154e2630d861909bd15ee2b7857aa70f1ba46144f398dce3ce430c85f50ca54e1636d91f499b71b8434a473f8a521b5405b90c30e7e336a9c1c6d523ea1ed43db87ef0faa18e435485a6a70336bc1458db8a6ff1874221466b8b1602dc335536d8a321b2297bcc9b0a6943ce8fe936c9f7743cc0c444ff89fe41ba3edd2f71f75113e22787daa0670fec209903290ef149c43b9312a6fb045c0c7536d97360bbc5c453138daa4c4a3edc5890daa149c2d387db0fc21e843ad842c984313f46108580a68b17341f45335899e14d2999d36d20154b1e26992c6a647173c13b5315898613342c051b78356062a4e2c05b00e520a63378829138a1ab483b49db8daa4c524e5c5fb0d3920a641489a58652096a414c66f105220ac35686b7236e276c08489cb059e194c2fd89a4939719bc0e286df21721d843dc84b713aa11444e551b785aa19bc4e5810f8db2071485c8455236d042629985312199025604a83848007043c0018108a543144429c524b8db64a82286c50d24952e7e19f937c96ef28fc5bb8301173d291624a848714894c7629585a280e3073408b8071030d320e2438c82a23f084c88f52b189ea4d12951c55d2645474e31192b0a337163c8cd51658c464a8a250c66f09413a6e3149164977f128c8e945ab8d721ac428685ab263a1a5a5dacbb51d3611245df531d8bfe4cd284cd31d23dd2da65b482cd05aa2d7263dd0991fa12da65b482c917310f361e68c7a8b5716ac9994f4b9e96080c0fe8e8c9e973bd40fa8f4aa6fb145426f537b846e3a629bcd09d068d4dde0fe82031d1d3cd679a81f91d954dd67978fd703f23b1274dc453176b2eec2268bb49bbb377411b82311d3537766ee822b1b7935667808d591c2536de11c822f046a36da738c7fd1c66103c1fa8e70a6e729042458ba0a6e313fc1a8536f80b24d0a23bc08908ee059a504cae515d20bcc504536b9b6a08b47405361a6d64d829b6d033080639fa9b5c2270466377299dd36b267638b29b5c4010832388a71bc4f10076106471b85f299eb045c67a4cf98db633e471053698a2e07b28b5c6db22d6169267ad0f319e93d6e2a085431eb53de61198de69a9b121434d4d3d9a9a3b247bc8d3c9a9b4da47bc81f51a994da66bc81f71e653de610081fb1d253d7e7648df504523d7a695cf79046208dc695534da69a3d5478081f71b514d369a68d3d03f235329a6c2052699344e209834e9a1f343c1b58d12a0430de41b69020a6cf14b42958bdea6cb0b644f55363946e2a729b0ce9b045a36f29afc233044e3732684c2271a114d7620983fb1b3d4d6e6e381f71bad07460e88330a6b308040fb8f34a6af07ec74a4d419a8234141168d2a9a834d541148d40a6ab341c0fc8d12a6a7371c0ff8db49353315427a803d13514d461fa8ef0a69f13c4781534d9d2607fc780534b9c86394c2008e48a6930b541668a82a68f03ac2019130a34b31548d28462a683100485f4d299d22352c69d8d2903fa34ba6a5d341040607d46a55341a68235da748d347040e07ec1008e90a68f3cc474281ff1d8d3cc610281f71e614d1627684e71e01402627484ef09ea40229a1c51721954d060fc8d42a67f00c485f533da67a10642018fcca67b3ebc2028fa49a474cf468f8d230802349a99ed33d0832100c6cf533d9b1610146c0533b88063bc26a0cd5703f2350299cc5c30be14cde7678e1f080a3b6299ac5fb0a754cce286933189ee14e2997cd731d8607dc796532d8e961162788cf1103fe08147404f119d4e07dc7884f799a1208ac6824d5984523de268acd151ab234f2995d05d02954ca61fa840d1b3d4c9e01d8419217d4be62ec92f8a64b00e468f51d78a8608c403b91d7012d4c8e276814ca6430b2c3f3531ba63628f454982fd16e94c7e35c86b10d354c7636d9298a6374c6c18482f315194c6e4f782f1145d4c6622c90ec94d7050c0a4812908b11fd636c87f5048d28de53589f905e228da98bc20f12814c568f7852725314c4e29385a6a6231b74123530f8dba1692986ce2122b345642d1530ba36e) (ReplayFast.packedGroup 6 0xcf42f386831f520a444674813803a0054039813f014e063a21fc33d068610fa33ec6e71836109426d84c90046135c19e8609022e4ffc0c78d85035a056432686450cfa1b2405880a725a636847b18813076a08bc8024da1867e0d0c6d0836b2022100c7314da1a05a100c73d42a999860d0c9eb82a88bcf0cfc1a1840120220db409f8d9a85531184154443fa04a3fec20090388553136c2648601067e0d0c8f88027067a071c094843f1b4239f40c585e702b20aa26d0c4db0992180419e833f068604fc08b90e70bce364680e836d200d330e2dc8cc290ff1b8c34d86710046135c110869d23b20cfc1a1932d0bf6364434fc87f0d3e3bf26c8c86f10e60bbc4344d85867a0d0c8128ffb080639ca661c3d708c24764371869b0ce2114434e85bd198521fe11382351ee9204e441881310de21fc0e18c229987136c013801d067a134400a833f068601cc6d0932d0bf609d46948e5b03e5230605883ba88c3109419e83410926121c4b086e30aea0eec34d808f014e02c41e986711056220c49a88fd1152083c8d040cb833a0d041a180cb0926121c431927510ad032e0ce8451067a0cfc1a188c107a6213406590252026368420183551ce6214c09a843e8197067446083d7101e070c22884b10f6e1c443d8833f0686032c80884031cc604fc6c883790b7a406a065c3d3109a02e40e1833d067e0d041a1836b06da0d540658853011e47c41dd883f0b660c7c8168461204523060ce83d7101e070c22884b10f620cf419f834106863fec7f98fe51fda330c23083d31099118619f834106860d541df885323e2115c41f885f265a1b5c30986b70f8611ec2308856884b056c8674251867a0cfc8018d8506e63f920cec85101a750140c780d302b6251c0ac88f5035606a40a78251104a06744a882fb022e23020ced403038621ec2ae8669063a0cfc1a1857512921b6ca0385a522ea1f843eb8447033a1f0c21f84251285501e19f83410b0616241e8893090f70cf41a083ba84a3094443d940501a6056419e8341077615fc4a888f504960bd4489425181a6056447a84c90046135c268822504420bc448982511292249407288a51cd614e4107852b1e22355aa02c0d302b223d4a02891301620bc443d5405811e034c0ac88f501c22094a02824d10f6229410791a107a624c28d0ca1f23422502a02c0d301c22094a01815b128e252436d81c3011e0d0c1da80cf0e221edc9cd91f9096e25344a88447089a476487b8942a80702dc45240d381a64ffc4605401a22a19c41508698a7ff071c08b818aa39b098c6fe4b0f91ba47c44a140d3961e034c4a88311016221ea069c27909b6132406986070d3a4ffc1da91cca7ff09e426484db01a6181c0138275208d034e13c84db004e034c13991e111ea4e6c177891281a709e426d8027003a396c13a867123ce473406993c0a57f187c15d9155257d4ff62ea83e8a7f7071c8f452df861a4832590d20d25be2c82947c1c7251d4fe622a8451174939069fc829b1c814fe69fc8e2d050a386a9fcc283053a3ae29fbc6c908ea4f329face4f1f56100c7e453f38bfa195a9f8c2bf244f146431492268327184c0c953efa11606221bec4550a5a0df2730c0890729152e28c861d244d0a2e1458e608a9315242a586c8a7db15f42b884dea3470ad48d153eb861a2f829f4c6e10cb14f9e7688ee908063892958c5cd07dd402635e86b10cb13b5e80492b11dae138c76a53e58bea17e426f46339dea18cc77c53e386262e029f0c6e524c54f7e7d283f71f5d4e760ee805b067e00fc9ce42c18c3e0b029eecc4305454f6e01d834aa7b33b1c3188ecaa45b0b6491681d6a7af04a430e845708811e3605c844b22ee1e349c253d5837e122c25a4c2f8a9e08fc6175273859a2c0a8f6d1ef0f6a1de48f647d9838649ca2d0c6890fb216828afd15f00054976314925c9cc3398476c446d88da4be29e9c1cf20f14f461e38d3aa79f4e6c12d53cda7260fba9e5c4cf098e14d29e4c5bd0a794f1e2808608a78b173423683ee9c830a641408e40a7870f743538b52a783187c40253bf892a1f9a834c2631cb5159e117856720d243c29cdc6e920ed4bf697e9094a41b483496f930314594a5e343907ca4ef01e494b51c589524712937d1c104ed0656279927681e301049cd40d3a4de03c2066c0cd032a034a3ccc4b3083a1e643d953bd896a2b5c23453bb83f607fc31f4537a62a14da9dcc4c3099e1822676c1ed03d613346765159a2b245a29dbc4a30d394b4610d808325a14e8e16a90b8a733162c9a5c6db25324e1286fc6db21be4e1299ed33d26954d3e26684d504ea4afa8bfd2f923e103b607693989bcf1af49b782be9b9337241138de6a2fb07741215029a74e0a927c5c2391b7539861458f8b050e398280cc4f509d23eaa807c4e7269d024e01a81e30e0a024a7ffcfa71f8a100c7254fe3a01e3f8a7fbc4cd098a14d27b3cca103de3a6a095c327025645fc6fec61f057937766ee8f671dae08a46fe4e7784aa0f5c1294e5f878e33f267fc03302de02623f6c64d22f91e2e0208ca902f6422a383c7071cee3ffc20190288e0f397c20783f91fed0ace2c7878a8327115436b852d059a079c67f87070fda064c1594c718bf64e8a60dcc1b18e132c625580dd276d306e80c85bd095632c41f08c1a9963080465853b78b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x10745ff89570f6a1ec41ee87a10f4a119c0cc842906aa24aa20ec33f068647c4471865f129a121c4168bff0f6a1ec43cd87a5083a119c0a78689076649a2344c94d124a040466e841a883b2ffc3db87110f661f1c3da879b0f620c7c32f86d1129a121c41086d107a624e44a684db0992135c268841d08021a246c88889049a045c0e48307032d1076080894d124a337420e482187a624e44a68925067a0cfc1a083431042395c20284031fde3fac1df87c31ccf18349964e57929a249441083d312720cf419f83410686399c996860d0f860efc72b84011cd1399e19e833f1cce100472a51738a5a0b3497745e9867e0d041a186b70d7217a231ec9250c7618f430991dc910f15742bf857523f6221a494c9250fb21edc38881c3067a0d0444e917321be023c8ff89288f5b1b5c3d6529d816e20e28ffc57507751d7619f83430c221d7286fc1c321bd47ce7358804a3bb236429388e0923f0cfc1a186110c26247a8cdc1c3220d45d62c792c88fff45d449487ff11b145d6492852d21864a7447042a789b6009c0e48e6b039e432415386af100a09da8b0c2a9039124ce19f834311b647c44994827867e0d0c41347938dae249419f83430c761e4c3aec6130eb93fb619f8343112647c44534853867e0d0c308861310a53d8e17282e7033e1ab48644e7b924a19f24edc0b1031d254e4a991f111bd249e97d87b2924b111c4ed8925124d39e69ef840d07ea3f32739c1c7030e39c60d481469b43071c8ad4d858dba169a492c44b08922492493c94308a2249a66ec1172321330e33886e10bf615fc34b4c39846626a249bc58b126d2c8603c82290a8e075a4edc33f06864982491c1af0d91247e45a91f11185247606e91ba923308dc6f742bb8c3e0aea48ac15905c9244e76d836b1de9074e0e984ef0a8247cc0f1490f80e622f233ec8bd01ca19f445e490b849a0722475d2df1641235e07288bd917a35cc46b8da3040634da46bc4c909a2419a45ec8bd09921344761820520ce3f4245ec4c909a2080410390671de9226e73593c08f1f13b43c7487b8b1622b2439c6b70d5a1952423d39b0391208619e83431c664004400ce79080640aa3fdc6b70d2d1d7647391f112b11bee18f8321112510f666281c98392248c969889b0ff6243c05d858f0eba211c0df890b198610f4190833f0686054424584b10f621e248cd86fb06aa047448a83d7088a247430e89da8ff70f5421e475d887a4d4c0e48923087a1d7488288ea8ebb226c05d858f0392248c21e83d724ea24742ae857f0db621cc107875d042117a699c83d0887b096c44d8821016e07244918321067e0d0c3719403122610f424284a3093a211c48c81bb02a20f4c487890b1b0a1ec43c486fb078a04741aa8915095247c422288d70d6e1af461c8193123d10f648981c9124615d4a01889b104202dc190833f06863fb443d891907a6070c243890f121610f46618847096205443d887890df647641e2811d06aa4c1a21ec08f10420724491889b0046135c058821f10e6157c8d0820f11d509462238e70819f070c06741c9839247fc4238485091239ca0e4c6d1039220840e184b50f62244c2f488210386226c368825106420d0ca0187c307a618347b1890f121610f448f92c919b917a60e488211136244c8ef891c839307242ae86d104a2226c190833d068617a41eb891d0b164d6c1ea890b121e330c25791610f621aac3c48f6322ee337448f45e9a3fe029c42341c9a3fe17a40e48e7b123917a6a0181c9123a1b448ff884704a2226c1908343090a127c48c89130ff63684344891f0bb617a445e88010f621e943e18cdd0dce185c9da88d711d6098c95f4801890a1b440e4891d096a070c1eb88208ff7244c24294030da2094444d832110021fec3dc87c3095e183421ec447089210f448a4cf98386477425a41c98392226c2c58cf8839316748ff8847084a246424491750cfe47fc42381c90992135c19e8341014e0eec2c0918726fa23ac17d88bca59f162c8b551759136162c8ba882084a30d041a1866104a147fea0192cf123e1b347b1889b06420d041a181bf092e4e2c25987b10f721aac8ff8250a807226c2c5858f123a0f4c487538b9986242a9adc89b016e02ec410935387aa243a967c34106864d4c05192cea6a7244c1a1891915ae33769eb891495af125c0df86d10892337456b84b2a5a7179c48c52998a56169a67cc4851226242c2288cf8a4eb0cf41a080a709460eea8bac1c322d5433e9a9820526b540e630687c2a03b15742d24827903247c4413501b833e4322808c6d7095e11544115007a53212ba802c6d70db6258a7f9c1cb0661214e41f91f110a534266848d049fdb0d041a192749fcb162467d4f63867e0d0c309861111ae47c448a4c399bf2187446b89150892048461c4e7d838612c43db8711143d39ee065890a9ce7109448c4e6384c60a926d0c49f1232244c2f0938a9b2308e450f4d85890a12c4661c4511225276e48f881388aa276a33ec01d002a01ca2f3c341068619bc24e847a88c3127c212425191d6197c05189188197067412880ca85531bac614425188a2118426d84c919860aa4128860108b210fa128c33d067e0d0c33e843f1026439c6c885e704a210041b690108bcf0cf41a190e71b22449c08b833d0bce36142d990049b230cf419f8d909b0b) (ReplayFast.packedGroup 6 0x199e33283070392073c86486af23e5199630781d1124a054c1a1834101a624240518961090e10943da87ef0f260cfc16688e723e2199a307c1d102a617841a1833f125e183c1eb88310cce47c433288e68ccf24bc257815309b613243008925067a0cfc1a1895908b20d547f146658eba45ca307c92f124a07440a983430682034c48480a312c2121c21287b70faa12bc4b38589262512be0a981d1095e1784332893c895f12bc307866583a2249445883d507a620c44b3892f0cc3149c9cc460f924a07440a98493084a1ed43f786d7095e39ec0a983d303a2249419f834106864cb422c860d0d5e1af48f886391cde0f448ee82cb034643240e444af82a6034c0e8892506820d0c49e88f30146124c21289350f6a1ec43d087ef0f4a12bc499861107ba14962158199227912be49284618c260b34737415381a607441a0834302a623d44a880a30d9a251c32f8461095e183c49844af86860d0406988f50146251c0e889510d9a249424484250f62197c0a984610cce1f0a230c3211149109636b84ae863b056426d8027063a4782199c21f0abd0c769ff827285b72494960872310d50a9e19f834311f247c4469419d8b721a5a069c0d305b6118442882f5107207240ce82ff10690676126824b10b6477c40740d3854e0b6c0ce842503a2118426d84c901a6180416b80270046135c2f084930a4a09dc1118f9d05b23dda153c485093e0a9c0e88461067e0d0c18e860d0e950c76242831d0d9a1984199431d85ea072419f83410686160c18e866307a206c422286af1851198e3328937113d0c7617a9160854f0a9c0e884610d9a198418e89250cc514960e884610d9a198418e89250a4a198e0a9860f1262198c35586678b1e2292331c7b9095d183e49283d507a622944128949270a162c8774525867e0d0c8f882a78a4a118426d84c901a6180416b82f505f60a9c461452588c2136c26480d30c020b5c0e88c8305ea0bec46282a7822e0a9a230c0d305b6218c30781d10eba254418e86d708c2258424386630a4a1ec2230c0d305b6118443146638dae1eca307c34106861974334926b12c10b6e18080d305e622c40e481d1037e249436b8951092a12cc3d8860f0cba0d041a1866912c2120c0d5819f21aa0b6c864904f128224f2307c6d70eba0c74292c7c31162163c2c5893d07a6259a069c5e701a5148e19e83410afe23020a9c1d1067e0d0c3e340d383a224940a980d30dae148c441824f1056070c25b87bd0ec64e8c48545238dae0f4c49a852307ae20aa291c92523ea1ec486a9317115110769af936a81a7054c20e80d3102a214220ec575067a0d04243841d09460eec0588ff310fe39ea20ec48703a21b5c1e98669063a249440a8853109a20e42c7860e82a70744492833f068640140a9894912b6320c243895523e212bc3da87b10f6e1d443f790d50faa1ffc4554333863a24943074153a00a19fc18e81d1124a0ccc0a9894710161074344893507aa22a4415858b03864e1486f93990f6233ec29185250f86198c33387f88d13107418e85890d1243543e1865d0cc6199c4048857102b0bcc21e48098b12202c33f8809124a4c043db87d5038a0ccc67d85a705e2148c29287f89013128c0e488a925fe02ec8c288828d13162449287b10fae44e49c288571056407493a43df87ba442a0a9d00502a60f7c1ea86890b12162c44f4723859617aa344d00503a20cfc1a186890e461f1e3088613161d1c8e18e892519ee2144069c4a301a51a2680281d1090e14a449290068c1f1f0c3d884ae87bf19a418e81d1104a320c24388270c260f7c3e187b120210f7e2c5881482a7054c334831d03a224940e193850f620f7c3088c230c1d0f7e49293850f62074419f834307be250c8f888dd0c26183e3e1858b11490f7e49293850f621e940e1867f090e4ef423383df0d12202430786130f86162c453460f924a4e143db87d50f620ccc3e387c30b4a4a6c30785410a4a1fe486f8fec8d1324949c287bd0f62070c19f83430d121f1c3e1860d088a047439180b71fd91f1e2c58fec8d1324949c287b10c261f0c2c58925270a1ed43f7889d255e10f2332c5890b1e22aa21fc2cb2171107619f83430c22184c4a941d18f8e1ec420e900512c621ec41081d10f861834492833f068610fa271c20701a10746344895d0cd2199432f87c70f6e1f543d8878921aa10744b1887b200a249445681d1039207146c28cfb09c6217c41683d51272470c2b3894083a322b4344895d0cbe25a43e3841d12c6401442f81d11059217e0e191b090430c8445647c7929a1a244ae8487083a40143d9c925095d1a26344846110bd1a264a685e712d20d0c1a080a3120a198418e841d12c621ec8028925067e44e43d887c30c1a10fe996867c883b0d041a1841d0146179c4828969087e127c180885e887f10742f38969129a124c26d84c90c020d0c1a08925067e11ec344843e883b0f4c49c88ad0b1e0c844ae87b312d2197c368841d129a121c49284db0992180421f833f068612bc99690390f611ece20e894d12ba121c1e98939124a0cf41a0857507760f5c0478e7d105910764ae841d0946217c21e894d090e0f4c49c81bf0f661edc38883d7105a02e48a8892a8f67249425846898d6e4cb220ec94d12ba121c1e98939124a136c264860112d2129432f83d7105a)) (q (ReplayFast.packedGroup 6 0x1d4624a89108e97207c40d82f310191c8e7998fdd03f23b2237dcf2d03f23f42375c6eb10aa121c42746eb891612544a246d985ea21b2366c6cd10660bcc43646cd85e20c2442046ab83ba0742344c4cb09a614e4009801b00e6076c694467d83824c4233cc87112420bfc474466583b6433c9aa8d048cc31e7c8a646398cc2219431c889905e20c2c44a8617115d198633088370c72226433288af0c2e0bcc44a46658c72226433286618cc2199e058857922f9199618688368cc318e444c8661115e0c3417a8837112a077c0ee89148cc3077433080a90cc715fc12146618c72096a32fc0b1048518f608b82a28c771bac86446398c7222540ef863b11220a9466288af060220dc9c393a68c7718e444a82f905f620dc7f988ae8c73077c0ee8f6285db0594176461783be07748a3433f8a520cfa307c6b70d5e406c17443c586aa1e243ce83c50d52418a069c0d323ed0cfe0e28589067d17a6322864b0d91179e855834a8b1f463491388048a6710542018fc68a47186c28f44d7807603ac874834c89a32e0c17d8bbc84a338cc3fe8251100113260d191b6895f010c03944a183fe3a2a21ec0150cea19e4299442d903601ac4764425905e01ac49643f3806233a21efc409080e0fcc7fc435986022cc2176c1df03ba19ec1764343837a06ec40f434186820c1c1828a6286832d341868a16867f1b748bd401d81ca097200ac01500390cce1b98fa0833b37cc1b58dea802b0054492930a819735b41b58d7680470db41bc8fb6802b0054011889b0339005600e80cb0652096c1ea8925002a00740e291ef0f6e1f5436e80cb0cc64a6216dc61707bd0676065801d05922382065c023124a067400e824f1cd64f040e286df26021edc388801d002a0b2440c80cb231d067600e802305b6067416782c910d221ac2fd861f05564b3408b886f05e620d20cec01d06120c0c17882c905b60cfc16d86710666008c0ce889b1169067637385fb03390cfe01188b9108617ec97842db803a008c19f82db059e0b2446788e705e2049c8e68908867f0074011888f059e0b24434886b024e473417a886e8667007401184c909a214e419982cf059221a4435861f024e4734163886f05ea223a199c4c909ae0cfc2c08332867f095c00a801d124a1b7c18482f10666157498087b70faa0cfc882931d12010cfe00a931d10b50cce12b84c909a214e4199433d8c3e0b1a199c0e5002a0cf419f8641046608d4070916285b70c2c00e41c987a20f6200ec847004500560e48023003a0054039884700460b3c16488bf11b2396c093826325e623bc179884883930b6c01188d9039a0b240e4831d8dd2432216dc89b00450b1e3708b8e854f068486441d19a5634520a9c3791ed1034e83083588197224c05b80bb10320f5446d40278da212ca011c0230196054c19f8343265a009c15380d3039a0cc419f834308b247c4357860d004e15d40e886d70ce224940e493010f6a1fbc16385db07621a62163c9250c7a0b1c31c42a787ae074436b802701a619c4492833f0686054c22c932d23e2183435782a7090a10943da87ef198a072434b85db0c7a163c163c2cb23b90a9e8e4802682a7249446b40d387aa009c2f380d303a2249442188fd11de23cc3d687b50f621e843f78789087a054c1eb890082a7034c0e886d7124a1624957842d054d032e011802701a60744492834109420f54882927507ae23d447e88ef120223cc2ae9005090e388429385890b3d008e492833f0686054c011867d08b247c401380d30946148c18e886e8047009c0e880231046128c4944023844a05a401384a30196009c01184d706660b1a0a9c153101e0b6c1d8884903a224943ec87b70e221ed43f781c3253a0cfc1a184af265a2d6c45e44af8d5e009c06988430ce2074436b8853124a1a5c2ed852d0c710b6e407884903a224943ec87b70faa009c19f834305b619f444391d926590b6e40781d1124a1f643db87d5004e008c19e80150682089405983bb0aba15d48fd885a82a7249400e801502a611644874153804e0744492833f068647c409484450c1a1abc35b8153090a0b6c1d886970bb633140e481bd095e1c8c8ee44afa00a074449286390fea1fcc16587b91c42238216dc153067e0d0c09484450d6e183420f8027090a12bc21e848503a20c2416d458f83a21b64492858f0c7112be01381d1124a09347a085db095e163e3f987b90849136e05c9150895f07440e486d9124a0b5431d4153867e0d0c09484450d6e1abc01391c7067e0d0c09484450d7a1abc1a083d90bd20f440d58153058f034c0e8892511de240440e8661112d054e013802309ae440c34d857f043d009e1638027124a07440a98665092610943da87ef09b612bc73744db86860b1c013892503a2054c3328493084a1ed43f7860f0dae136c2648601067a12bc31c8e6b040e07f46a78f4f027e38c2257c33f068647c406981d10c1a184448f88f908c3098c8cc42c7924a07440a98665092610943da87ef01a60b1c23088d2858f24940e881530cca124c21287b50fde11841a183410146237c0e886d70cca054c4928493084a197c73d87b9095e0cfc1a186fb1126163c73386aa804f24940e881530cca124c21287b121aa1ed43f784af01a6136c01382790cce09cc163889311a60c4c41f8b4b12290b1e30982c71cdd) (ReplayFast.packedGroup 6 0x15dc12782430e96023c064863907ca1d843898cde819302440ee801b0aee090c126859d04c2089406481df228e19fc31c81db108a23a416c82f903ce3c8c74185650f961f4c3b9873518aa3c5c1d183b91e323c7c245807a84c3024415d8261049a1e2446a4261812205dc13042bb8c06077400d81df228e0bcc3c488d0812302440ef81dd0036451c3668cc510e109160df90dc819305dc12280c904c2006c31c81dd049e15dc40f8243011e46841e9890c8193091406481df03ba006c8a3863905e60aec12785770e96090c04791a107a6212a15dc24504c3098400d42458122077c0ee801b228e1b3443840c98122077c0ee801b228e21b40ef81dd0036451c17688e904b6077c0ee801b228e18e440d80b7108206fc2bb8243011e0d0c12281e711a20aec3b08713019207dc0fd8e988577077c0ed93a30576240a1a1c639103602dc3a18713085a0322176c01b049e09862bf83b68123077c0ee801b228e089404881770d9a23a20bbccc50035024600d809105fa3314422409383ba3de47544091844a077c0ee801b228e1b3200dc0910126089400d81df03ba0c2c18a8679122a2112048c0930036077c0ee892105e20c24048890681671d7c3ea87610e2618e40ee930f0166337a049c093003605dc0b48cb682ef0d0c00d82ed12422234430824f02ee09844b2855d12be253c0e286390b16121c8b542ed8686024c00d81df196e0e9c130824f02ee157417688e905f618f445d42ed85ea23ec24482ec876f05dc12a43438126006c129834304b50e9e36c88708687199c65b42ed838a18e496788fe84c3056c24f93b082ef077412180a904b5024e00d81df03ba0bb417382e50e1a19740a7815901262484472895f10c20b240bb8261091611a2130c7ab0ec642e20bbc63901261c3447281e7003624840ef81dd05ca056443082ed12be223416b81db070205dc121830509160d0c1308e8f092241d43e58ce307723a1a130c34305ae171c27781958a8e159a0bbc093111a1c3447281df03ba0b940ac886104820e0431c81e7003624840ed830502ee3a046e68175032a3c3c38483b70e66315478441778126006c490888d05ae1c344728241070218e40f382c903b643c439e870902ee373c0cac3a7111905de0ed8e848127077c0ee82e502b21c3400d86390e2a079c0bb88450592024c0ef81dd05ca0564176848d0766076c79740938036077c0ee82e502b21c3438a8177108a0b2431c82ed1066079c0a782e70cba0b5c121839b03b6373c42283070c7221540ef81db03ba065424880350b423c2c78c807721fa12e42c68261012611ac3dd87450f55168601a81db03ba43c403c848d1e1e0edc784922918a9123624688548923076c0ee8e8121e23a220cac8551066076c39e8709032a0edc248848d1d1d12461d38832832b1cf43848195074f00d439b419583b607747408e87006e483a0bbc6390036077c0ee82e502b21c3438a81e705ce197417682d703b60c341898871122e12440bb83a704861c841d281951d023a246da90f10e7a0edc3848e87006e1cda0cac31303b6065439d90750e5a31541db8dd0832b0c3443883130c7200d42bc873712361c242c586cf0e66331c0ca85a08e77076c0ee8dcd21e2374a39bc1db03ba15e412d80c72476025c03c8f0a8e430774186887104860bb448b8491062618e40ef82e502b21c3438a81e705ae076c7878e8f1baa01dc01a87210e5a1ccc83a8709164243f4856858d0f521d043dd80968e43076c7478c55075a3cea1d3c87104820d0e16b81db03ba3a4c7898f53074e3d1487890750e5a0ee462a8f3e82ef0bb400d830d122e1244438831303ba157412185c7068605da2e3c2ed05ae13740ef802503b607747408f071e1e13bc1dc8f09007a09841f78f0c82ef006c43881dd0aba090c0ed817707663a3a0bbc543003621c40ee855d0486023c16b81df03b613bc0bb8f1f07723c5c62a872d20ea43c41d38f1882ef0bb400d89171176077c0ee82e5029e0b9c32e82d70b8e119c3d5872102ee040415145c78b8e1cec130471591aa0c3441e448d891a213a1a1c0a90685006e0ef81dd1ec6006c12587b30f251c360ef81db03ba0b9c17286b7242d1aae05884248c071e2441e442583961cda059c55d0e29006e00d824d27361e743c484cb09ba180c21280b3102d10960ef9046816718e4463873f032d006e00d825681232454430401b89ba132c26c84d301221094355801b00d621d200dc091084a077c01081dd0026006c059891505fe10b200dc013003601cc26584d3273614ec33246aba7361e743e1442581221b44009801b00e600843868425016616e4355470d8c72137426584d909a6204443a80b70386034438887b723ea11549cd8888884b077c0ee891505fe0c4445b881b0c72070c82d90610da247e425a848511f6056c9ff40918026006c039863903be0774417888d084a070c82d870d21aa024448a8907041e25041e9893a81232234417802103ba004c0598861012234223e3c4cb09a614e239fc73f11651f0e0ef81dd102e0bec189881b122a20323d9d39b0f391eb67a58c7a8f3f07ec74645a78a52169a332c1db03ba19923cec1df198a40a2332c6651a8208b478847938f26219c45b82ff11951e4e3c982fb062221b23c9c88d05ee241a3c4c1df03b644fa3aec1291c79))) (q (q (ReplayFast.packedGroup 6 0x10843e643e79eca001c1f3456d895212ac9d7454d88aa11345e044d78b8617146368bd518c10e864c0848912f507862db8a56819f1c342b68095070a07f4386856d012a0e1406781ff1815033e2b6838507423294273870d252232ac06781e10e3204fc653842306d605cc26b40cf8e1a15b404a8385019e1aec2a6863703f231922a6c70d0ada02540da8385036e069c0d781fd1959033e386856d03c21cdc2fd87210bea02541c29291019e121425381f914b618b45e78bdb0a9a183c52e46bb83c2033c4a5456d87c21c340da81a7249e129c0f080cf0d66069c86493730ada079435f81b5057e0f8431e8c0b03ee319231ec2d516e515b62b683e18b7a12ac1f0456d8ada300438684f922861c340da81a7249d15b638681b5034e493c38684f9094e033c37586c70d7606d435981a70d7e44a438782bd0ada18f40f9800d002e4514235456d98fa080462e43a18e6e121435d86b3075a1a6a0f0c6bb0e6e1acc24281e10d3508860048c3483c31c3494883a10e7a1cdc3869291074215fc27e80cf090a1aec35981a7035e10542038c4f19ce4324110856d28020ba4822870f03c230d22b6c4a7090e125452289f705e228d2110c7370e1a4a441d08415189e15fc636856d019e1aec0d784a7003e03cc17482211922121c24a822713ed0e861d683ff07f60e8439b857f019e129c65e845d18ce1cec1da8c308e7708cc0ba89f687431cdc2bf870d019e1aec0d792a907520e841758c8f189230c4643822d02ea4d9464c470d8d661aec24287370e1a1a5239bc0cf0e761cdc956473b890e129c24a849314cd1c3639d87470e7e4a4c3a284170e191d1662c84150e891d1e1fe83fb0e8b0eb4665473f99de104c39ec3ad197d1cee06784850d761acc39b869925591cde06784a7092e4a0a390c0cf094e2d1c2458a168e2b13c43f491a68e1b31641fe8413189e32d4624447f8c9a45120f0c64d0011033e24281a7035e129c0c680b10e1a033c0f08abb09122ad20f0c493090e2b0a067c1af090a069c0c6870d17b2023c23f84a709560784249848708922f4438a81c301721c8406784b68e431b5c36f8bed270e2ea20f0c1af090a069c0c5870d25261aec39084890e6e2d3417b8b8d23ce4aa40f0860e8e6f06bc9ff40cf8f6e1c4406747218d66129c5ee830b18522e8238ac9d509262772386c485034e06bc0c686bb0d662992307cc6b08ba31b22fec61f27821964289919521960524828909684c3307413045b7a5ce28f2153c60f1f1e0af435682a68b5b16dc2d645f78bfa17dc19f45f18b8a13ac34185430be21f9483a874724591b6694082768b8f02dc2e3407ba3d641ac03d46cd86d23802361c4f90c111a2659a8449166519e60318c768ce7059433d92bc8cd3059433d815507da0ba20c4c3b70311199e0458559043d19960ac8663838e062a330c1c72256061a31ec1e52236144c04a4613818600a2301c4df042a497c19f45c7838644322d2c4d30a26144403380288b4319bc34b4597959e2c8c5928b0305662ca22c6ca03144a28fc1598a428af74bf469d8e9a8aef1af435886528acf144c29c45478a2a4db229fc66105b5005600a93e48a1b00549f644df802a15ea078c01501e1137600a867289b300549d0415f802a057a124c0150491042600a81088973005479c449b802a4e22248c0152339123600a8dfe88d700549954071802a01c2234c0150d85082600a820888bf0054961443f802a165a216c01518a502f600a80bc84cb0054132441d802a46aa1f2c01521690ede00a8b508137005404d43a7802a45020c8c01503210e8e00a90cc8693005482f4343802a4172096c015025900a600a8028867f005426f42eda702372a160c4cb09a6419a15dce4f03f23872158c037069109865fa8c7303fa318a129cdcf03f237ca0d6c1ad1245083e0ef81db0581079e16a833e82ef184c8b940c9865223aa059c1c5217902a627c850c804300846a540a58dbe4c02049c4f5201d01be092806e812308f48f14025889645d2010c2011e61006e177930280270294059809303be077400d914710da024405484a308fe056c44086690db6029c82986390b160c8426e80250996008426c84d307aa21e4963839510ea02ec009855d0b4a14fc3f0860d0eb645dc86d887c8027024400d84a30996004c83783ba8127032431c820f015202440ed81dd014e36dc20e809307360eb49b08177046603940fb8d0882ef024400d84a308fe056c0b4867f09ba077c01281dd1d2e3a7c752849b07de3a82064c6390166162c054809103be077400d91470642076c05384a308fe36dc20e815b07aa1b6c47d88f111da169405d87e10fae1d6c86a91c322ee250447b8227045a49746dc8dc511a2117c158853e816702a407080a50152132c26980e507ae221429c8664814b024405480a50036077433140a981521a241298667012102a600d86890dc630a4048c177016621140ef81dd0036451c04880c9123618e42bf8243011e02a43a58751181902ce04881dd0036198c0ef81dd0036451c0648261012218e404781e705e60c1447f88b70b1602a43a582410166303421f84851396240a127c2c90fcd079e07081df03ba006c8a3884105de20ec31c80c910b2162c048808f04c21d2c12080b3181a10fc24289cb10b90326130809103be077400d9147049a) (ReplayFast.packedGroup 6 0x68c8cf470f864e049c07646f5a5024be21bec6d7038601ac1be43c5878a484a153c263054d1bae030805d01d91b2674d83ec8d7f0edc0bc80ec8d67187422b86548cf3021c076465b8396456a318d3350c01002600486788a8f00242a34189801206222d6c0090b5917a600485e88bfb00249f74549801215222f7c00927ed172600493cc8b8b00249fd45c18012468a2b4c0090ad116ce00492d08a8b002493744d780121e2a095c009025512ae0049390895300245fc44a780124bda211c00920291086004939287d300242e443e5801245c21f0c0091bf10ede0048ca8873f002484543858012326a1b3c00921d50abe004865a852700248e0425f801247a2110c00907c903e600480f883b300241db40578012015a0dcc0090fb906de004911a836b002440141a7801241fa077c00901dd042e00486c881db00240dc40cf838e32240a3409585aa114c2f54051806a00cc70e4009812a033c02884ab095206dc004928701da0a4c35986bf08460e1401d836b228a194c9488ccf080603ac08585fc819f014409f81b6812b0f840db4051844200240768345095612a40db928719a201441f083848013088404a84a908b2069c0da91790e7230dc9e48008812b18ac07681b70526033c60d86b30d7e025432a813f03b2097c9a384ed09e20ec4681425f81da0a4c62c84010b861ce41b341d9836e1afc35980950caa04fc329862b095612a494380ed066a0a4c0da84a708422f541f583e9057a039c00f85c109aa453c1ca825f18b2311c625839f1882313439c81d9055e014c6138bf3006e135a12fc4ab095206dc94380ed066a0a4c01d932719b232e46518c8b19ca1ce40ec82af00a630f412f84d780f21bd2210c0ed0526033c60d84a719de313c2788e370076106433f8c1522bd025611080ed036e0a4c35986bf252210841c28659012a139c09f8423268e1c52210d291052612a4253864d19ce1bac59a8b3707ba2cca1b3cc27006e42fa110c2210d7e111c35980ed06ce0da438784210a8a4a4426b865501da0d14948873b052612a4253853d183216cc1f880e7226213b42788d0289af03b41a2854525221cec94984d70526309c62c839f006e171485f8635188d15160768345052612a43188c4f0bde1cec5da85450d1118c6076834514b217be223829309522ed43758b3289af32c40db42218e720d9c38784210442108c0049294844303b41b383690e1e10841108719070a0a4c5f1876d0f8a17bc3908c790c62135a390c0ed06ce0da41498c388e330e1494880950e2b07e463645ef986a4a445ea8c3d0bde30b21b3c715036e1c641c2836703f231a238ac0ed036e033c60d84ab19fa1c8439c8c330762335c38a8ccc8e4303b41a2873b07ea1d1a38ac1b7095633f414987710e6a429c634470f8e1e03b41b484a91769088607683450e760fd452c929104411c3e0768369088e0a4c2548b350dd7033c60d81b5034e1afc2538c71094a045c0a340ed8e42319c39c8c3101da332c14980cf183612ac27986eb07b20e641d8859d197a33248538237215e4292375c0e5036d15b690a8cc68aa3429c01a921488ff133c26385388677113459a41af88962f5a076c72101da1ce461840eda5221c8465f81b7052606d435f84ab08fe33040d78c49001233f427c8cbb0aa21c3c07682bd19321d348a787770f2e31fc19d84510b6d15463908cc1252232fc25581b719fa32ec2108293095215145a284510d1115160678c1b094e17ec5e941af8e42033c60d8101011e069c0d784a70aa2151466445518e4211fc6608a59252232fc07582930aa2319a23fc72108fe32941c2820318cd06de0db84a90ada1cf422c91290c9a0404004873917ed15b60da81a702961acc35f856d0dd632d49968653243244a22b6c1b7184a15b414984a9181e44a49498c170e7e11642e1862b0e2906de0db82010adb06d40d3814b036a069c86b856c89af135c993456d8e9218ac5fe8293187e1d143a583850ada193490c8c6918f2319c26b840106da4cfa3a4c6bf0e960e142b68749187e4a4c996474b97fa081c0db45458d2615123a3d291199d0e7e25484a7073d1d166369293187d1cee52c873b199631641fa929319dd1cee52c840d07ee327462441b7836a069c86b8c65181606dc0da84a9034e06bc39d8cad08b2311c9498cab005e0a4c31587450c9a15b490c8cb9194e32942e1836d26811d1610283848e7f309460b8401181d1cf60da81a702951cee0da81a7088e052a39cc0cf0766306a39bc4cf0c0d1bae25484ab0ed2130c49f45fd89ce3042149c2930bfa32e414d8c648bfb0a4c39b8c97036a1afc2fe809503ca0afc82a86ea8bfb06d40d385fd08fe051a2fec4f905261cdc64b82790d6617f482a473785260a046324721819e0eac60d42938e6e0a4c1c281fd01290a4e39b872108fe1ce414947218e6e13e413c81b50d661afc39082bd0bfb1c3c32685fc8e73111c39b81b5034e1afc39d81e5057e1ce239dc737012a13e4375873704f206d435986bf0e420af42fe870e8e731c840a34737851a0a4463c47298082046a390d0550e7209ec63042ad8ee61e4415640ed994a06d435f82bd1932453c3d180ec8e1b08ac8f546eb8dd60a641468c468dd731941478c3e852731bc1498c508d8f496c93b46bb8476095a316c7291785183e01d915e8b6f)) (q (ReplayFast.packedGroup 6 0x48cc9d592a691f70fec81548f9861a2dd247bca3114c60bd45204581898e160247ad0351ff60dac80948f38a5614b453448f1a016105c80148efa1ca06da454c541112d202e14d91a48e1b06840c345f1868a202a142c2850be101c6009807085e30bc45394311862222a2178c30305e11b66277870c8727173c36c416382c60e4a476c12725e521fe2eb887e836f07940db48eb8a36042a2e0c3270b8123a607e937e91cf071c7dd420983be0822132d2bb04c909b614c829b1ca505760ae826c91cb239472183f91f49222e90d82151115069600981a48c7b18f45b082cd174923961fa840f1c91238e36b86d117590d2615e92bb069120e641c81db0571238626680172195237e5d38313148123762ec916f213d124695d84908ac342742b048db86e23e82220c421088109b6009826d05d5236607d80ec91af004c05e48d58dce194a469c2df0545234652482cd1449233e9fc8b9908a62e4a136c21504da0ba21acc3591621006e00d93e28d2f0bcc5c441a5874e06922d0c5a102cd042608486969197021c11141af976a114422a81ae918f2854591830d167903e607c85c8918b1b4449384b491872ab454982cb1509230630e93e8917f0e9c08548bd86d63f5a406c80d0215227644e88a991524ad455048bb8dc61a6a45cc64105321fd245bd30b152522d616988af153d22ce37590ca91630c045454339867211442298aac915f0b3c16a8196915b0bcc54848ab955e0c344f748a9860e0c144fe48a78c9a0aaa452c119022600a244fc0770aa1227653a8a81061a279a44dc44721a21a8244acbf5112a07ec0fa8bfa91334d2454f82c91511225e27693790ac522565fa8c0903ee318a449d00d1ad522460f793f0911f3b0c7e882051ae515b601a856c8e9f1d3c0f1488d840207d46a3488983ca07b40dbcbf5036d0ce655284551571074e19c81d2910f37141168ea4910b08cc1138de2821b0ffc086408d835202341a448838622284c1858a2091030bf4509487f85c203ec13b42f185e20c24508487d85d605743a882e690f713f430048798cf64a2243ac8751bc2089c6e14875845a08cc7514871892e2932378cd751fae0814762452f89ce1bc429744ab89564e5c19f486f807a36ea436c03b1b5d21ae7938ebb03f23eaa434c1fd04063a1a433c1f51ead094e1298dba90cb0c94076484796c6211a431c045076d1ce639c92e114ad21862438a6690bb3214329485b84f2181242ccdc9045a08cc75447498e92370a42bc4c3099e1802418c83108d5215623984a4907f0d0c01480ef028d20f641e883f145a0bfc52547478e8e3bda429cd0b1a5e08dc6bc4851846637d2427c2cf172521366db8d589097081c1008d591b8e08c475348499dea081c69b4847832e0b5493948459ebe2114118937a908b36ec1158dda90873f4c48c8ec290830b7c152483f85e20c2c51d483d86120c5417e8b8080cf019c124483b90762e6c17f8b748d2f1b8c34b483b86160bc45c4431186060c3c1888a4a90731fcc15e48378fe6466227fc04909fd06962ad833e828706940d98142906b13dc4124831808a052231fc6d50c7d20be56a8b0d167e0acc5a744f589e213d49518f048c0f0fa4303428b98be0a2c1b68d1a88bf046422f46558d7a1ac432a482d8a224e5a415cfad1af20db47dc4827a02e40ea412c5490b01208e8aa86530c3e07ca410c421222100260048364903f1bac0f5481da47e09ca40dc05d03e5205640a8d0f06f24c223f4cec90fd2394240cc6e107c1205e0db81f2902b37dc6fd83731a19204620a84191eed203e20a84191dfd20368e28625067d202e40489128d9b1b346fb836f1bf51b361ba86cc90132024766836f1da920261ba83691dbd200e00a8576900303e488847ff8ffe105420b8fae8fff3ea420c8fda8ffb104c72647f58fea3974692836d1cc91fd63fa837906d634823facd1f06e639523f9c6270c460cfa3f4c2871f0d1f9675d8ec706d63af22fec1c70bf91f7677a8ed106d63b6a21dced11c4a1054779406380c610ea3ebc08301891f0e52382fd16f91f0680f8fe91b120dac6ca41539aa61f040a98d548f830dac1b68d568f7710bc1b047b386d63ee23d5d2e114991ea624d86528f4704dc09e80ec8f3b1adc35686528d4b1e743528a3c8f3b0c2c1848a568307060c0be80ec8f2f071c3e4426d84da0cfa352c3151735119e09c814101d910a693e865709fa126a213c24901d9037e079802881ab037c06a80ec83331ed43d887a10f4a109c21486a50332119a3cad0fb24751e4e1a190a08f231e04399478b89ba11ea3c4c1730d0e28823c0c0330e361c2467847779f8e05c46f6476d806a49b22a8c2370aa10cee19d81968ed30224042839e8ebf0b741214751852609ca29dc8052782143c29d447988f2155239ec73d0ea2380c1148f6a8ea308ac11b8dde8e9b16bc96545558aaa0e523a5c6870ac90b8e17182228e2f19bc0b3410d81d605c401982ad0e2e0432260c0790aa10f9e2758541067211742e187c109821e043ca83e68677115419d4749846a1d1e1198e0a8e8b1ba432a473f9b763b140b88e1c87270e4c23e473d9b7e3b841188e9c8e773a946e282311df903a67c180e91c991a863508aad089a2a9a39cc49709122942390c16102ba00a238cc6550c3209ca225c44b165110ee21d8b408e2b) (ReplayFast.packedGroup 6 0x12ba310cb1914322ca22a9cb1116562c0c29f8b2889e7188487b44e58aa60f42049c4f301263b642728ed49393070c4e44b83864a09ba57acbb90a522eea579c36b1abd2b8e6c68d9906d635fa56fcadf15c62bd429f8af297030bcc5714b7f8d4e45aa5bec49722b12b0e0df84b691cf004c56188e696f3063488088ca96eb00c401d8d1895732ae45de493984f224e25b9c16509492d8e5898b2305e6285247ccb2716f20be452046978356068c0c341e183c21a5c47c82d7060207821accb9717920c3452940c997960c4c52a401b86b24834064801a96b707bc0f5936900ba0f425abc939230e0c1a1acc0c906b248325aac6d70da21b6c5f7459b8b36042a309c0c10c252d461778a2e89bf06dc26f47058e0a078a5a7cb3316722b444d091df16792d1e99483f5081a3d240fb8ef096833adc74181ff1a590d062288340830306040bd80ec8b3706dc2cd45d78bae479a499c0ed05c224ca279c09309e613a480548ef91de432a55acb41156a2d1a549c20515252cfe8738b41040a2cfa234c39b08d12d2e2109116968b40cc5a24b47a71e3b625a2cff507fa402a34bc69717352d0677f938d1da52cfe8209003080240b2549d35d1b020ff46c548fb969a12245a343df87be23ec2098a9291f70f7c47d90009643121c2498b54957312245db45d5838e2ae2173d28125f20b9c17285d522dd168e29485a2961f14a486141c987360722561c18d02ae107255cc18f22021caa23bc0fd08ed2ad620983fb1de120360038cfe8d831adc35e86c110192196432827295270ff47f846f58dea486a548c26308c21adc1734a8989861334267872b106d0c5610082071df50bf617e831517112a1699991531cda100472e4a739b2e40847f583732015299e0fe82071a9129962a08a3894bb13742414a5994b21982515c45912c5234646882d5059228aa033c06703191fce3f9880494b743042b24a5981560274528c343223117ae24a85ea8cf3020c33c495d80223402455c95d032e0b34538483b815a027c1a14423826e108c5ab46a590762a4c54682f5155d0cce35288aa81970ccc01180ca8bdf10c42f74067a09a019a463c5611ae6231c7d34a4b8f82054c11586409493200c1574a47a2224cf2401c0130b22164c401418b83160ecc0c3497b8c3625ea1aec9ef06022a32098c13106b9009e0e18026948b150c51c497585363eba463c36d1f650d76061835c8fff4bb49828974860f0c1c46347fd8ffe390c3fe8e52947f4c2c4c243339f560ccc6b5408d8362023251dc031007a34ba416cfab1ad6081475d44d98b7a34a2220c82d067e13642204a3989de300c0f14a379af60a7c68e427f946e0a5413f8d2c946f35a413e8d3e9293085419f48db854a491c15545619292236c6b5434d89da15841a648df9472237a51ac52b158928962808046940706dc4594439887220021afcd3b06bd12ae094880d09561af49d68b9e93cf01241db493f927e42c21bdc37b1af918ee0e7863a93ab04a4650939703e5272e9cd825c92f71adc30c81a4908b2da44224969834644824b1ce772736258a004c5110011256655589ef154a3d84551494ba10a252c2a8895903ea341a4b1c9631ced259e4578b9905a62c8a4b2cb6908a218f24b1c32321da073c859881f279234a24afc95f1a1522d645788b514e925860fa8d4492bf37cc1028dba92bb0b4c1628a8892b73b1c8d28faa90a33b0c8d28fa68823214472184111f5d254e1c2833e8f3f1e7c99748e18fe60afa1afce9b06be323428c82be911f478c43a4849911e0876424820312a5086e6768e77054e0874470821a9097212c422495983f60dc41bb8f36904b08040fd8e8e8c93139c2768fdc8c8713e432186490bf62092428c40d081e394a2f6c5ed10a23b224abc0e10d7525561168e988be703dc13b45ed846a3e2a25dc5f3097617b24a9c2011b45223639590468f3f22343cf49519c5e07dc68e494fa6b23b2a425c84b03a1253630e927c9297224c4a4c37706d235b2191c3231ced251e30f927c928b3d9c0f581ef03da04c49cb49439aea1a046bc479f8f3e34da4a0cd2f046a35e249fc28d05223be2499c0f704e9218624a849310c1237e4998b7f06022eb21a0c34111be2c9a183c30717360c4c51e493d8466384a2c0c4d50b0124ee5cc8529172d24de7fe8be71de923de49b88f7243a2e9a183c307060a295a498c93106c924e68fe90f316791d26243849317891d1e3a382390e9124de91188f6926b4cec99b45758afe15d412e48599b6e21621fbced91da20fdc767493394722922498d0e50a8d1c360d4870c925f48cc121492d85323152495c4c322b9236601480f781ee23623e1ca370f864d8a404c5930a3d1f7640487dc923324649754929955a14a45554927a6162c8a492c68d0cde248e2aa83ba924323748f8486581f603dc4328270923f065c296852916712456370865291e343d448a88f092370f8440b45a9862a0c2459844ab8b5212aa48cc9191f560da47db491986de0dd47d04903807a240a48bc52d0a562eaa48ad0f518ea105482049138dc21ea2455c8ab15251a66370869884a34444128491185ba243e9268276921b11cc1dd490b8c4e4652484c4cd098a14e2483cffd1cea106481e4905892a124c52b486d806e21b2481c035007236ca480c159119523fe02d83cc91fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256a171c53d035b425c08ec1eb1a5102ee06c80e1012203940e683ad035a02ec83c8e5b0e1e2dbc3af84c50c0102ee0d684570756024412580e501c20f5406c8447039a0f5c171852108fe486432691092292047415588650e0a0bb42cb82c9065a2c1c5858acb161a2c1405d83c485db0b3c1628b5d04fe0b3c0fd820105da20942c681711c2d1c161368557a616165a171c0e5039a34a444a881f03da44ac2618b6e835b0eb404880e501c203640e6845914d62dbc26281ad212a1c3c3af8600835b07345358b6f09860f5c29e8b3e810f021c0d6855705c51bf62aa92b28d2b23cc52a852914a5180646582428b0338d47a384031e7915469b38af481230394048453fa2fe425227ac30514f10e0e8c88ac915010dce24a849313f90246070809086631a4434681ac829b13d40a641e797262eec5dc81e7175d0c8e0ed8065005109562808c42829f123c29f409181221cdc1eb853c812f4b649654091812e0364191814f06621e8c0438090829f053c9cd83d704a90cc604b81cd20f233b4694421f9f5214cc726414f8646025c06c81cd14d61e8c37e83230f46021c09b8e770b66087c0b28331098a13542528601077604dc3d180490b660b7415283b6812f0f5c04b814f04fb193429e414f812e07341eb814f0e6e1a54610414f812e0c8c06c83730f460f542068c1f1096053c08085db018e0e0c13e8aa513de2abc24c8301062a2dcc546427d8f82032c40a81530c8201dc2a18cd504061544100827d0f2a359c241c2d7190d0e0e063844710960f5c33f8483154a2aac4f78aa31ec206fc24a86db048a24a47f283150f321c7c3d88457093a00dc67487a5154e2aa41c1846489073b5c241440d87aa34ec694437386460734895907905fb207c69440978646036439e87a307ae28b404b92190a7a159c27b87a9273644d42b483d5052b02244868a18812f28b439e83d7018e0dcc1d687a907621604595839b012e115c3ce911724060a54049840d15490a5653987391109025e51683d706e62cac1ea83ad018e0bf449489590127024c40a8153052a190403b8cd50e0a025a17eca2d06e61ea459583b10e7a0eb419180d90f4629cc442873902ca0bf23d4c1cd0d2b0cc473b437387aa0f5c5168d3b0d2a031c1b9889f10962a9455589ef15463d84494939b06650dce5168d3b0d2a1cf419180d9039a031c02483ab072e0edc8378279098e1ea422b879d1096445c9018373155e2a944f78aa715ae2aa23d4c323039a1cf406c8049076e09e4837869507ae031c42c892912761ea44228687171e2aea422d07b040236a23d4cec71be63f7423c8fc08d2b28b419180d90e7a0f543d18d3b131e076c22380c7113e140c34a8459108a425423d8263198a4c6a34ac6e10aee1e743d486950732156a422ccc5108a22da4c7c3ab0d3921164c78844945b0f5c69487370a7928662528a7692433a6c9e08458918714f4694484d94ce36940fd8f508e7b07345358737a73639da176c2ed03ee08046e7456d89861cda241c64119aa29c20e8c67b0905013e42681d11bba1cf4018804e88f7248484a437387560e5c23d8be9143224ec516856d1dba0dcc69c48b7918622da5c7c49513f9120e0aa839909051bf687f816507aa4a9a027c373009e01b437e86ef2416107c22c45a1a7c216820c9c193032d2e363608444970720145bdc6af21912d169748a3c945f0b744b9435d8252051a17ec35d05fa295c17f8a2e967f07b4694435d86ba2aba51ac1f51e7924a6494852d1469227e3208153102a1f0414a889e94e719040a9822910290a560658641052a29ca595c0650a3a0f541b14a8b95160be44f64a7787ae0f541dd89091cc129c63e0881523ae054a17bc2f7110129b67eb8e4f02e237ca3f9c7f326e9263e42681d106e61cf24c4cfd71aea0dcc7da493b9c1a3bec81f84792045112e2258b22832729b4538819314ed245e985891712750a167b9903d050a3e62260c2391b8d03de07680f709811fce77d81f51ea116a636884b686230c442d4475197061d42250ceed094234d2244c9890912263a2b7c07d01890ffe1ff8fa489bf1a3c345856f09fa20dc3f985cf09bd2c861fa8e2284cb07a41324a5d90ae487c52e48eb83da4da487288ea8de34f7415543158de20c546d282031a7110a62da84288523412c148828d1dfd2c461008d22950b290c17c8b7a91f72c8447d4a2d80ee01e47b64975851a25d2446c88d053901c60388cf49223479414e44c1810e244223cc23709810a1611782848113022423c40df83be037a35fc6db23610f162c483c487cf0ff41f34617808a1afa301c6170c0521e60b2887890c3218494248878b0a161c3df408d8afa15c413388870119238614e902f208d023604688e0913b4cf454281fd1c61221e0f4850c910b2214443488382ea05cc6d842498492063217bc30f05e20bdc51645a9913a220c2d4889c8baf03cc2eb4ab5a0923eba2ebd02f0bae09ba549c9ed13f202cc4b5495584662552206cab5167e2a4c5a24271881a4d4207dc27304e203ec881488185e22c444408a7496531cac81781270b890a76136828d05220a3c716426d84da3b2c14e8e1c8d831abc3604b198386267a581c1c325150576139815d04e128667068dc5040a34424ddc2d5059a26ba4b9c0f704dd1dee3bd897313760bcc4c044af80b2) (ReplayFast.packedGroup 6 0x29498587b105aa1e9401289fa85c727a466289ed05924c2a170c2e305c227ec026896b038647bc3de8763274633144f642ed8a524e0a171c9fd05c227ec026896b0a524e0c2f089f285c301344b581c323de1ec43d2859d05c227a49cd89ed05922a4a170c61f004a4e6c17040259cb6009440c86710cde27cc4f589f725f2121c8a693d713e90b864f689fd06220bd423089ea804b00942d889f8804b00944fd89ef0b061af498987e10f721d6c026896b05c2113c62289f506a6438c2239384804b20cc012848505da27e417185930b221b1435c86bd002a16b466d42ed809a25ac0e189ef0d62160c35e883305da27cc22890990a4219643298457091a27d43c689f085db0094171c37313e50096026896b13de160c01289f90a564a6a012c02513fa16bc4014025809a25ac2ca89f1017227940e189ef0b061b4464a802506a61d744fa42e193e216544fc85830386204c4f742c1911e1d1a15cc50907cd0a562a181d6850b3ea48d28ec484e300dc1ab91b484db240c436424b89f218c20f3d0571f523f1c1fa8fce839b418406641ad8bc24ae492a41938d921bd20c0c4a3031d01ce008801900e5058602a80c482470ddc1b48d92823b1a0425d8c9320f90366142903a817f162c43b40bd8d524472053c6811779024e95b8a9c80e30bc417b8a8b110101be219880080cf10bc1e8406391622a82026c0e5112a0132027c64d017d013602680a701ca0f5c027853d08fe01340e6939b01b2018c95580710292052c03790d12432414c90385cb1002128c36188e10f3e058416285610d11018e06c83d7009e013433081150222486409b87a30246055c0ad85a50a7213dc53b404f81ca0384031804d009e0eac0e6806f11cd018e08e804d022e013c5b784c7022a044426580bd16520eac60f84ff0f46056c823869d0301013e026811d022e07340278067012601bc0a590d106ca018c0d6856c8127013408e81150222019c06c87a302ae0c8c6944067809a0734049804f009a04740888115022e073409b812301b2004c033819303ce4e1c73b41e78c0a06ce7f98e76832701340888117026e171495287a302b6055c08a81cd0246064c72d864b177e23aa0c9c0130c0a15b40f6834909be4762027c04f009a0734049d05121da0bf2027c40d009a047408a81cd022e04441ea80d90026024c09b85c50af6115c091844707ae031c03381b31fe6092c2d981ed12224c5402781928367211c065891703ce3eac7ef84131fad024e026811d022a044409b812308b203643d185c502b6024c8c68d28812701349c38e770f3a1a6402693870222045c0e680c7044a06cc30f934f16f2024c5ab41b39222060647d83148247235c0c0411d8cc2013204dc8e51ffd01d615c890b23310136072807503660134887407581ca013403a8962812f195c9f4860880eb0734026814b02464344876806f07ae047400480970f8e026c03a41618f3e39e40b08b470402258203ac04d029204641eb806f039a052c29e81270b96486423f82c100ea08f42344075809a07340a5824b02920464235807504f2031c3cf8d3d04da17ec150923912960782136c12710e6447c46d420f8d861a340d34097809a07340a4896910c6092c1db800f0296048c1eb811d08fe049c13990ed24320f5404b823d0afe0b9400d4097812e14f4484847f041e21cc96e8242841f1b0c49281a6823b013403781cd0296049c08e41ada7d24ee20b0c27107ed050e2a3836482572d8c5a2830516a102fe9e58b1e817744ec31f409198b62172046c2030402361a026c0d901c207341eb83d50176023402683270256396c9e0861f0e1e0244484864f0ace464c2cd84f7002e0a541708716812303640e6804d01ca03841ea835f011a4f0472d9079024e02ec048824b044a031c05f814304c60cf40f04143864e425c9a190cb099e24cc40c8306817f115c72d83ed04da09e49e08e5b024e083c83c8327212e4d0c86584cf151224cc2e085e9012501360a18137011a115c05d8091049603941ea80d9039a0f5c026847f05824ebc326864f221202fc0d6845f11b649240b087a2835b111c81781ad208e0c1c5b1857f24c506b60d690470b2e0b24196832b160e2c2c0128aca858b18bc16782c516c106b684187db035a0a242ab41ad9e2a07dc6ae404d8286023422b80bb0122092c07280e101b2089406381ad04f234a444a918d03d607b43d1804d099e146c88b82c704da0b8c1768905062a12940b281e085db2d941648b9285c720b44ad91a509ce1bfc697426d8196190440a8201040636746c391bf18aa0c5439983990e121db45714143811a02ec07280d9039a44ac0a1881f04da229c694426d812244ac0e68143103e0f5422b9149191a048c125822507ae09b2145cadf15e109b62238d290a4211fc326880110ca09b414582e3162224d2171c84f16650a2e1458597105e0b245078b091ec22c1a136c893148e0b8c136892685c7420c1458be6811b02ec04880e501c20f5406c81cd00261164535812905c60c9c84a835f0a7e1c3c23d91f10fbe059408c847708e2037c1dd823d01190b8e1eb81cd01ca024412580e107aa02ec53582e304f214f406382ed0c7a2da446884951a520c5469d83b1073219043e08815040211e457142ed87ae14f405d8091049603941ea8225088e34a448b8d3b0196)) (q (ReplayFast.packedGroup 6 0x13fc45940f789fe03da40ac4ff169517be27f85ee888313fc220418389fe060a321c4ff0c8510e627f84388a0313fc280481389fe280a401c4ff126112ae27f84aa900313fc410400989fe00223fdc4ff12351fce27f883e8f4713fc3d1446789fe119a3f8c4ff102d1f8627f881e8f2f13fc3cb46eb89fe1baa06ac4ff01a9062627f81888b5b13fc2d645e989fe17a22e4c4ff0b9115a627f85688a8b13fc2a244d789fe135a254c4ff0951108627f842087d313fc1f443e589fe0f921dbc4ff076d1f2627f87c8873f13fc1cf436789fe0d9a149c4ff0525076627f81d880af13fc02b41b989fe06e20d3c4ff034d03be27f80ee821713fc08540ed89fe03b23efc68d0c090e1627f86e30cde0e123ebc05b065d1f1e60c93a48f0b0a843c247a990c2122c24a849717b91e660d892f48f2b13fc33c822281f703ec8a3477f801e1dfa3c7c0410f09018e41e80628f1b045c7394063804a22b403142658a36099205ec8130a4e02f2213c4ff038e109a3c1c01104d20d223bed2d7159d1db627f804d02820f92272d23309c91d5e05c80b7140e2e045bb475387160f422e5c1710b950c6611c907083af0b6414084ef0d0e150c18c87530eae41d439881d70002078a3aac29900721d523adc23d210117562ea87848e7b13b41a5472d81ca272c29e47218f52095a319c28d04f60a3c70d4323864618cc761471f8b9e01cc13b47198d06462a38bc5cd241106de3468691036d1c1612981f112bd10a627e8429074e17a237fc42f24a5139e231834b09ce3b1a15dc2bb1c5d1b263648235044e38ea364ce2b045e386208ec4eb02391b161dd83d3254d1b0e02689c511d20f9225acb5509691afe16c81948d5701cc1f7469996ce0a9c5c24689837e42622d3c6d50b4d152602185a4867f0cfc1d185490d35185e3e287f084c3098430b44cb8026132a211c2610845123e27690a485e3123c1784675839e2e0a21cc1a10871088613082208ccb01743eb4655802607945fa86e3117d193e0e2804d1605181e0e186be8bdf17bc4104325864a21f2280c5010c0d191e345892489a7134c5444439836210e231fc49f0d55069619f8391034918de1af8ca08493004c0e3824888ef11dc1dd463580924192318c8831be205bc726422d9b8e08b4753462fa7e641ba1b9c02506e6125c55d46098dae1b7c5cc4601946a3b522fec459028d156e87c90090ab5172e019834b0ee21c741388107800e041a2e0c3c719e5165672985951a4e0804716445d88ba01ea2d9c4e90ee61f2c29590a48b5300fc4e245958b2239fc2ca8e2c8b4b0164849459b8086424a2cac2031ca516462de80e50b1b4f3c29e440183620af440d412d825a2e321fec3fd156a3f6a1fec3fd1f8e10047d443fda0920ff47d245818efa1e3a130c0e104c114d6026825a8497193412544ff809a098660285bd04c113ce11d91bd044511ae73b82a904ad0f8e9d5801b093e063a07cc03707c5030e27b9315018614d2071c0f907de038c03942f785ee4f9a21ec159064a0f9401f915a85cb07d41018580818303042c6420fa14a01e490840c1822a04440608159064a071c107825905ca0e7c03e904c85cb10f4060811720a20b9221ec1c7064a05640608111022a096410780810106084c2fe896284b3004c0ec846a841f045408b81110182056419281c700264e6c2c8843d05ca083c174908f20aa09cc27986570caa0964309825f0012049427f83d084b3045c1728115038e0134009859504be0d0c10982588b2b01344b4808302c1083e19286b921f221cc33a820e85cb05642eb82e48b23045408880c102b20c940e3804d00264f04828870f0dd6184c3eb919721f2479a21ec6e7087a0ba42afd0550e3110f621e90f88187193c32388348183157c1e98159064a071c026801301821e8c12f883b0cb6096a060c55f00260304061841d0e2a157c0618013018210740ac8325038e03748ad455f82b20c940e3804d07b21b9c2c6813f022e1e8c26c86eb22ae1f5c2af85608b1b19941d98da08ac34ee48aa455790d221aa144cd7b051235722a3c1f9046a08cc6ec431f84660a048d2431b863e0c6c54144ff83be48d404588d889bf4a9414e44cb8e42440a0ccc44907ba121c0cc8e5889771b5c22a806b0f050e2687c90091235026685387330e121cb43b980350a8201e41c4918b0132116c62b41a3834606c40a344a78a7a450c26c445f81ca27120edceb903b63c940fa8f88884704f421141db88be3e7c75c82051ad2076c8ca84c32402133441b4479809a39dc31d825688d30134088895c88470134211445f8a2607b472d93c8889f144c2da933088671444833440d89f219341a793a48323042c2f48b2f03210fe674d81ef25f90fde26c825a850f391c7be82871d7d0f9e35787fa87ab16f41e2c53d2736013490243658d221a342fd84a6869f1a4434683e912a5037601f80dd07c909b6136834e86af0d7c8f8433da41e47548f5432d8082051a195d37526ee1fca193c5890b162bda191d3d90c6e18d478142fd8b72013412b42f785ee103c59042f79d9e0fe470f4155a11e05548dc42f182a2452a012c02513e50b8e026825c804b009422889ee804b01344b581c3004a27f42d487b70e2201344b589e5016e034403589ee85c31ef43b193a2804b0b844fc86e3004a41dc4f6402585c6) (ReplayFast.packedGroup 6 0x18c40c7868714ae0dd6662825a868f390c70e836d234a08140fb8e4f1c5e159c27c829c85f338741a385bd05f10d1e72785730e790be627d856718b62542070ce1d046e20cc72840a7876a038470e80a70e26393c39e86f3057503861d78e431c3a00f47268e510b2a13c43008770814f0be47278e1d01c2392c1d78e43014e0ddc1b48d1d0b523912053c5bd0a7a39347218e4b080e394492187670dde0d1c27c859510e6336c05343478b7a159c29c8e2f0a22391428583bd07b10be672683af1c86392c2038e5109da0dd41a3876b21360be41ce92971c8d0be670e82351ca101de23c807726e2390a03bc2411b6208f471c80771c3a00d441a8e4f09d2089441f827109ce4694318876705f20e9483a90f11c8d20fe41a8e4f06d639140f782ba906b03942bc858c906708a43c28e388ae7039425782ba8853072c85b43e7840a393a0d6c453035900c601b8031007a341214bc297051a28da14bcd2f052e3462084c0130212245421483e68213004c2da81088ad7064434e44b98d1a1a440854429897215ac2b984cf0852244a418c19f1ce1205679a8fde8feb3c540fc8f848fd707f474a479d91f60caa3c2c23d05f9194e35682e88b2701645f8455b839e2cea1a0c1b727710cc602485cf0f0a0a8425193c684c30e5c1e840f1809a004c09490d121ee051c02d908d01e10736198885482ff07343ec407d80fa1cda0a7c17f04c101f611d85bd073a0ebc2dc86e700fa140c4bd865280fb093411d85b10b7a02c41ce83b3075e164c2dc814f0f3a0d04322807c8683148c009855b0fd6006c35187a9068223d23f5c013060e156e2ad85f68f3b16f40a783af073a0ecc2c986f30b723b5c11d80b1044a0c540c087a901961f04320815308b61a1c101820100f636622b7c05d0add1e46329879d08d7187c444407d8b7a16fc329814f0b620fa4085845709b2201401f813f00fa11ac126876d10fe0a8c26c83d700e60ecc1ce80b1003621e43c5c7a9065511ae1eb846a8f0f44940a2436188ae0d822c9c3d31a76136467e928708ae164a37bc5b10215164e93e854b09b114ee02a83d08a1f1cc425f86f6881b00bc99242ad855a1c0c91243a18742125c24589dc87230f2c0b042af87221e2a13bcc9f07ae193427c813f0fda306403987c70b26143c2b6853b055e09dc15140a98c9a02a47fb93cb081913c62788d128ef302048dd46c9a13a1b6227ac4f5152d15fe364822708063dba134c01f04d2088a1fbc7a308ce012a1d3c1d907ed06462fc81910d16004c1d3856b093616b21d3c191009a15fc12b41b380260e9a0c8c0c10dc217e42fd8ff30b2e06cc0c7868d002649a4739815703224b8c1218e76836706cc2cb80130bf2090c0e38111022a1de4322849b23b2085c0bd82588ef3071c2cb824307aa1b842fa85f90bf6025c09b867925c647440854597816206ca19fc0df06910b1639b88b4830324144388bbc829f17e42dc86e707ae004c2fa83a70ef243e41d787371dae0934112866f073a111c3468671074617ec22b833f09b207bc0c081eb001a053a0c0ce5b09a612a489380e7025622e409583150c821fd40b98180829f006402e81e9254a0f44058811b0f0e0b143198597029e0b243fa831502e6283a3c3c0cb02550cfe009803f138a0cbc02c833e88d711ac8dd47798bf217d43738013074e042c2dc83b323b110a634584288e7b081468e47138c9a4f222eac64d094d10d615085cf0ba9050e0a1843502151b4e34985e910f510ce27c84328c731c2c93b46038eca0a7c3c844eba4ce1e1c39a84eb046e41b2300c7350df116ae2108815224610c4237810a89b7104c9cf437f806e1cf21a7d3951832004c9d284f9163e16ac1a7437b86d20dd40fa8f4286e3421c76c436f91b6006a0c3c23b1202061a0c0c0390fd505f601f817d07c9048e6c1818106ea048a0c0c18106e20dbc6c3418186f63f9a00acaeb06fe01344cc806b002a111c26d8ae92616029416482cf0f6e2b8456987110c3e11840668ae51412023c17a811703022bf226dd39b06fd00561bf939b009a4814574801515fa1b4c026899903822bac1bf86010c3e2b84164824704b61d8438984db07a62bc2300c04d06fe49f412d401595d20dfc31c86e11cee0f5480493e921f2195c30f861b0bf6005456982ef15ca08541924427807e20c2196c129038e109c19690d08bbb4594548860308c10dfe026899906fe2bc405c8aeb15f601344cc8527838612ea1bfcafb15d611545758afb1142228c02689990dae070c8fa87b50f6e1de438887d507a62be4293860100d64c7484c9383019a0dfc2758ccd0ece331444385dd15f9180602689990dae47d43de876327462ba228fc2f3162d0cfe8ec851f067d094e7958dcf1c5e3ca40868f2e837b00940de81bb1309053e59a8a15166e2c4c0a78b0480ff01fc129455790d6155c300482f906607d41018f5480ff20bc0fa82031bad01f603e807f08cd20ce78081fd1d2520be6e381fd1b691b0e01f817d0ed913fe27f86c2867f13fc19f442989fe10a22f9c4ff0be5038e27f80e284b313fc12c40c389fe030a3b4c4ff0ed119e627f8678832313fc0c8434f89fe0d3a06ec4ff01b9103627f840c86cb13fc1b2438989fe0e220a1c4ff0285209627f8a2e904313fc4f3406f89fe01ba40fc4ff10c5206627f8972902f))) (q (q (ReplayFast.packedGroup 6 0x1040f1939b0c7614f40928027009a0f646628397071e0e6c1e3838d07320e2c87181dd0f1a06bc8de88f50c0a4a3412b916d07be13cc2a880d883bb073c31d804d07b24e6c1e390c90d5e438c09a40098c7601341ec8013025207741a1838f00110776092939b04c204d60d781dc801304a40d8863b009a0f640e790c90d620f448c681a9001204d469441258c7601341ec81cf21921ac4356939b198a004c1d983b5073a0a541b481a9036204940948135068620ec2408221014207745f2869f11350da60e7814b065e0aee02d853a852b003c2134261822a39ca013c027052a39ca0eec1cf03ba42cc87687e1273618ec46141dd839e43249cd863b0a7a009c3588cc5009a004c846807304c201040ec89c5035601341ec83d107320e2c1cb81dc84c3073c9cd863b0a7a0004418855b0fc23d2a0eec7a911e903263098260804f073c86486af01e24e6c31d80c90d96331415d8369035e14f40268001004e0ddc81d82411c120ee41d283f313a225dc4cb8497037e162c0ee43f3a2b24e640ba8a0487732f2c4e78a5516fa2f1a013c695037e0fcc5e589cf0772125c01343f38a520e921dcc9cf178e46c45764377809a0ddc4e78bc727322bb21bbc04d074a0ddc4e88977059a0c044d8846113710e965e48a53070b0c04166869886ef4e649c1868315dd0da60268aaf004a2ab44c38aab12520ce424b82d9a2b21a0c9c142bb809a18ec112825681934e6c66280c9039e4324357863b2736331402682d9009a03c415d42d993422cf450a8b392366181c56842bb8576178c1898977149e1a54529844d27050aee169854d00010326064819681e304a40788442852b073c86486af022a078c0888117009a0a5413785d702b209641f2821312c50a569cd863b0a7a073c86486af022e3314302927b009a076c14a90d3035e2d3c13d8000852b04540269093138a016487181af1e9e00040fe903c84d305240098e73007e1e4a11ec64d0fda1f1c95883850a7906de0db885684131c9c3a0821083c742cc2d2880483bb1b6c2cf84b280030da46b981dd00b2166c1b48d7303c60004072825683c716e41eb8fa706d235cc00081dd1d8601642de85bf0712078c020803f00ee210c89683d31a7624644ea8aad130e272455341e383ba0da42d28d7283bb00041b48d731d861bec2de872c8003000411e8fce80030da46b9820918b63f440ee823b1eba09047e98ec3044a1a1c36c87cb0f9e41d43e281e3000200e414a807705ae0b647c080f3190e3f5434281f91f8a3cb42ec89452221078e76181dd04763d741208fd30db21f4c39a83691ae613bc11281e304f20a6414080771f0202c43c7423d84120ee40ee420983ba08ec7ae82411fa6150c76182251f4e0e941048ce906ee2142104c3691ae6077406d85a9057624620eec3691ae603941ff8ec306d235cc0ee8043095e24640f786fa83bb0ffc76186fb080a16741f9823d1fa607747618def006a08941b48d7309c201648ca9201099a133c41b8269041248cc13a8fbd04f22992257cec3044a0da46b980430082214420bc29900ed10161ff83f303ba3b0c1b48d730df601cc84680590052096c90080410ab50ffe1b485911ae50fce1b48d7301ca0fcc15d8fd087e7148412183691ae64dc41d88fcf18f63e9c1b48d7300b23b0c11283691ae6424c020807707cf0a6465943a5807a3b0a1c3c0730e510da603483691fa213842de85670f3d0dde13c828105321a1c7c08077258a3f3a1b4c52100d221221a8c21f0a660ffa144c2891a5d053e0a78242868f00f45ba402d807600e401643418eea3d9217ccc89223103f607e929e857300e411a829924a10ab61158a44853f2d5425b410d93760432129c457222104364e382c91365029e1d780a701ca12bc62d807e814f03942578c5b26e2321405383ab021a0e5c3918077053e00cc11b87650e661c241298781244a105c7df425380ee074e0b8832a821b0eac9b88ec9190a029c0478c5b00ee3b1c762873f082e1a041a884c7021a321404780e518b64dc40e98a63149a44cc48a852d14c1074e94786aa821b321408680e5095e316c05383ab072e01dc0e98fc7082e0ab20e9c0770066023c07585c3080a0ae411b829f19d6094c0b88a6d0a12074c7df42b99d8a3b1c7428ebf03aa0ae2156c08f0eee3b0411b8602821b01dc64280a726e23f2c1d583971fb23f0c086829f1d91038601981710559029e14e82ab07563f6c03b83af075a063c7f0869d0f1101de03b80a70756390a053c077014e0ec472840a780ee029c1d98db0814f029c68e859101c10aee2de858c81c3387411c80771c9e03841b58e450732391c03c85410b660e1c1de8d3b057503860538d1d1c3a08e403b91a5057609e414e80a986824652053ce1d07ce01dc05383991c8d029e70e85bd0472004c27680790a82029c05491a504e20c4c1f940a980ee0ddc0548e4a814f38742ca829d0e3101de05382f901c239141a383691a3a01dc72f83ba86d303847228e1d03ee07bc71743479c3a393c39e80e11c8a0d1c03b80a705f20eea1a3d3d10575038670e82f91c8639340538db101c20d1c2ce85b90b7a3944727836b08c61dac84d874a868f029c6d882f91c86038470e834706d60da47278e4b279219343fe829d17cd0d1e0538db101c20be41a38d1d01ca01dc72880a71c9a) (ReplayFast.packedGroup 6 0x106477c8c55044a258c20c840f1df200041a28101081e106410181f5120e465c7a742618b023d9212fc3ed083e13b47028e1506d6141c2f38336847308e48da424b84962bcc6b3424b86da0de47c64249866e1bbc3b393da847f10540014217873a0f420e5c6e503962efa067c065019d084e5cc830d14a907660e38065225e09a20cdc453177906662c486db0785013e27c804f06ca092a0c6c4d504d6088a0a2c0650289061e032804d070d06167828fe104061644821417f84f222320b2c0f300ca046a049c04d04ba059455e8ab701260094224804d13164e6c56286110fb21ed43d887a10f4a05fc24f8ac1030a128c563418587ba1124249852482ff4e6c5628065156e059455e842902ae2a3c0ad8c831581024e0bf8ac7156e33140b48a9d01264efa0bfc04d131606ec55b8165157a126422491b30f6a1edc3d087ef0e22061456286110bc239bc0bf88070336138a0c2c30d27362a720bfc165157a2adc56b8ac108921844215830107b60744547416582ca2adc0bf8025092a06140c38a9d0fce1cdc562932105a20bcc5438a7d259a2a3a0c3ccc502c9061624a81650c5218745438ac52642331454e417f82ca3fcc1714165958e05fc0c2817f004a0c3454e831314fa05949cd8a87059a2b120c2c025158e2adc026898b03862aac228800108ae2b141898d8f14fa0594543417f838e0194026898b038604a40a39119156e111c22b806924aa2b14555817f0f6e023c38880d1016a171454782fb02ee06145434165a12a098c1808a8e81272a741818a7d0f86024c0128165153a48dc1648a8682cb2a7436f8aab03560594560848b27aa1f9c3da87b10f421e940c38abd156e11440cc846505b60d4c1c08a87259a1af41aa83d11561061e9328a8705962b1437085fb0d65061653e8ab70e1a1a5c0e391650e6e1c3c2e28ac502b603f45478ac119062af48f88aab06a60df20bdc5430699055e0328662829f019452c4135885a15a208bc3db27ad04564db840c8107097c40c406780ca019c1518065009a071c0098a5900ce43243578083022a201408b843d00e644bc4878242822f10f40be82ab09920a8c2e785f280cf004c0328a59001204e40e390c90d5e020c03382bf022b1bcc8ca8243099a061a033c06700ca3fcc9cd86050539019e02681c700ca004c52c92010012111c86486b1049a4e6c29e8ff3123e276c8c084590c0a09841d5839907b2019c44e408380ca004c004813514b101960e3804d022e045423c8213030a4e6c12680830a7a3fcc86480090c0a0904358845907f245b41d884250492413411f80650391020e04180b108f1044637290c68107084c0a78479030a090c30581c7002604440d5808303b24e6c1268ff7031a34a20a7c11708f2085c0d4814f042e056c0ab817b0426045c0c2818d0cea45b423c824d2736232c8d78ff7165e438411fd0470f39085e1098117030a063433a916d27360e7c3cb87a31fe61814823833b0f3d063623c81850426044408b81c70162090c0c68901042e088a0c6c4cd03da2dec9a74185809a096c0c284790b72197a0c2c4790476071c0c28b7908f208fc026825b031a056c262811520de1b1211fc23f0a9e2de20c2c3b10309085e33c81270fc106160bd81170222061423c81c70026090c10b86eb0fc210740938678842f0134009811102f6071c23c8117030a090c21a8217074d10d60268479022e04440c281c70486096c109860b09ae1362109c47902b203040888115022e071c0098213049a432435786b50ca610740ec86eb092209cc9e58d28842711e4026825b0b72197c026825b08f2056408881c70026084c20e81d90dd61362114c73b045208ac11b8de2884f460c402427d84fa0afa208c641051a032a206cb2d05ea2c721e3c3c707750e4636f88e286070c141818024817302e4293436986d2118206bc0d7072110162da864287ff00f420641b1803e1e0a0d0c1ab034101be0d8806e87e7174421c40e38842038a0d2c01303490cf637285a084db0d1413642c1844a0b02118c231067907460b281d087bf4e9c52e43b9905e1c8a1d2c013114901d609380748343067c412406f834201ba1c6c377031610642ab431d8b72007609a831d00390e0e0b7807e86ef20541bb82030fd5062e03b818b040607f470b418b9c5207d471a4135827e0c7409a829d05564e6c31d8cc50a6e247c9b883b1076a1e14478818b14f10c7609a813f088e05041c1829d063a093429e804d26e20ec4155891f11e209821c1c04d0af2096a09ac13f09fa0e0c325868f02690e0e07285b920ee096a1b0c3610a450dde4338f0286d3189c2ee43318daa2c3a12cc1cf14d5027e009809e82f300042078076813f02c404f8793038e05e42348258852b1b34699427da27e188c39542299c1e08a47ba427788220002130c01513464e645a44097827e0aaa018c61b0a622022015c03119aa34c40158dbc80a3130c267861b012d00e603b8051007236ea116c0e500e5032600980c907b1088632693a483c725546ed82271b7507761c18e3e831708b411382331bc9052e1988434826b1bc4302412584ee09f206cc64b0d22487a004d39b039e00240d1883103161f2409a4027804e24f47804027846a1302004c63b009a0f640e790c90d6200240a58041004e0aec8494027839e432435780090296)) (q (ReplayFast.packedGroup 6 0x4e6c5d1414181d2297c09a93ea81d305345d1814117c20c2c0748ab6829b05045f0806500ce024c0a6865b05fe2e2a0a6c14117c21b440a68485009a275c009808f1076060c05a8cf8829b01940a68ba300ce10a40a0809317160bfc5f0414d828201945f0830b13b62ada0a0c4a300ca276c3904135809a0dd2092c065223103a603380e79746039602689a481b701344e040d9942e121c50d40d580ca18d2063c5ef08ea274a054c48d0b3102066628574803b004c036806f1fe609740a7801d03b101be251856a80db06442dc93b6800b10fc0e4400380761c74001922f020a1064207840301ce00140ed806d00de3e4492980811d66000484a8203229e3e62040c71d000600ec9178005081e01bc78e8eb303ea0002037c06d0e3a000c20c803b245e00140ed810501ce100c11f8101024a02040378125063a494c37f841f007602a43fa81f504063c82054c3451dae3adc7418eaf06d6179c3e64081824a039c0409253256210c40548eb51f36080c07440a988de11c40a084671026100426180d881030494037cf951d62080c7bf406d8e3a000c20c803b245e00140ed810501ce100c207823f015201b47c88d6100de327c7ca82051d6101be6b08f1b03fe3e54326834e80db1cd401d871d245e08fc001840f0806041407380050832076c05485cd010201b40379245047a4d3406a8b4080df1934694406d8e3a000c01d810501ce1064917800503b6494c207823f080602a4958846f01020404036864b212a2222036c5cd256211bc04086ff24a610c4036824b00de11c424e8857018e466440d8796818f295452b919919c2289c5b4864f1b1d01b603682208103358c0408eb281533e5c6b28f930b9a494c95884311d6a08140fb8f9b1e3e088427c864d226e19bc32a406d8c9a13e432a9136800b00ec38e810501ce01b40548101000608fc2018005018e036c11e831481b70d146cd91130402087a063c0a900da173c01d871d020a039c0639253256210c423780e501b6013c11084f90ca9036e39a871d00760414073806d000a02a406380db2562040424e8135213e173c03786ff068a0534670883d03c23154320414d80de4bca09ad2b10b9e098c24e82530c09039638e803b020a039c03680050152031c06d8e9b24a5036e958846f01ca4da40f685e9036d031e054800500da173c01d871d020a039c00184030e6a040406392e501ca04d462a80db044a1adc35e86d3043608d42bf41359a6a3b0410391091dd903960728d28818f031c07280210941039626c804e818f173c15b80db1a6a3b0410380c71dd9036e06d8d710406031c6ce40db840a08047e480c7809e0884346836681530014080814881030804000400580da00ec38e810501ce00140038003081e08fc39a870b02020d1405492b1018e020421d8c5501b608d411390371ee230bc1d486a281b708cc7034081a562494c2e7846f0102039406d87470c3a4912072cc55236a370a06dc74710ea13f434985ad0eb50206929803f0102016422f89d48103494c04093c52562116c2e780e51dca3a3477a850901b6438c9ce8e9b0725036e20f861d086e491476d85f11dee0d0419b408181b600fc27c845f1942438c37a862507e6068c040888b030646ea072c0db007e494c62a822508be328437a90e303461de41f98182818f1c74036803b020a039c05492b124a6173c11f8735024a10c40638c55044a0394237813501b61bcc0c98c810ef104d6092831d026a0ee4853807e826b089418e936f0bd2042c348885904361812072c225063a0cac37982290436199c46e90890901031e0368125068a0c7476b803b0e3a041407380a90dfe494c20f8005047e031c76e8efb0a0e0dac12440c78e3a00ec08280e700da02a42e78125063a4ac4003870b08e2094c0a0846700ae0cbc24e885722ae0ee411c807e815301b401d871d020a039c00380030806103c11f87350e1604040638ee91dd63b040928eed03be07f47458059015208948da8dc1007e028401440a981520c74777821b1d4208bc8da80250d863702063c0d5018e0c740928fcb040640c2063cc55044a173c1a290250e0e49149188405204e080c000406d80761c7408280e7000a001c0018419047e1cd43858101068a09a4036831d030a031c49a80d5846a3152063c41904d20c740c280c701aa429c07240fd88de0d9a072c419063a0614115822525f2176401d80e5026a11c407e8e110ef2204209ac3ed085e0c740c2876d007e164412f40d5a5f2116c1f6842f0bb2106418e8185068a05344078ee308da3b9c7b287730ece4f6c1b58f0304a64f22063d2f904d2106462a91b5101e372c238803f0ed901b639a871d000609a401d8105000e100c20c834500da315469f880f1de211b41f692f91dce10bc218845b08de0dc476581fb040e3a54781851306ce4cc41308f0480db1cd438e800304d200ec0828005080610643808345044a035469f880f1de20fb497c842f086211bc1b8806d018e3b2c10381351e05035639a871d000609a401d8105000a100c20c823f0e0203546cf82011f99035620c822503be00ec08083450bb20fb497c806f085e10c406a87fd1af61f6c237820500da3f7c063813586ce095a06ac20303ea08046d58da71a9e11bc2388367026a36b4853822b1a2e356c06a86ba826b04d485d4269881e) (ReplayFast.packedGroup 6 0x3c200ec159003a2e5a0acc0e7178e0564529817d172e114c18485eb05e60c140498b6906b22e141b48b3882fb2f1c0ac8a5302fa062459c8cc5070a2f220c4cbc705a605f60be8cc5179105f65e380e702b2294c0df87f706260c046c7860d16722e142308b6682b32f1c073804d00ca071c4e68a6b0386114c0c481591fe605f45e48d8f16cd06265e38189059a2d9a0c4c065038e29ac0be823d172d05f60e38065024e051c490804d00ce2aac134831d0de621620acd30b172d022625287a91099020e2f482aa80df1d2455c40578d921eba01cc05704c200e4145806f0c760b12037c06513b5015e1308039038e0194145805700de020c1268847024e42542fe4083851601d4455406f80ca071c1eb817d22b60f5c039828b04de09d40938427099e465202bc3d700e60a2c37385bd0182015c952815880af071c1eb817d0b7a0f4c12f875d1cb6127c242806907ae16e403780c100ca18ec7398447050500e60e38065051605a42dc83d70b3a098403980570272068c04484a3093e05f41e980830dce16f406083ab0732062495293b900723b5c3f48dfd050e083c382418980e639040acc5770951020e09c83d700e6071c032828b0c0a089c72092f906ae09cc04184cf0ba61e62044c1a300ae0f5c039908d038e0194145808901ba0564159408987a6019405381c70516004c2dc818904660eec0ac808907920e5426a82751c8217a459741a380ae111c1308065051609740f880a70ffa068a0f8c28b04c2015c22381a3093e097403282bd038e02c48ad83d700e6029c1e9933d07d60fbc22b857b099e30640f8838c84bb0194034828b04c2015c22382bd0596071c058915b049a04e41eb8073190a068c952860508ae37f41e9825d090a127c14142cb8946276a15ed30b0c7629d20d1ca7926160934593405787ae01cc846806500ee071c0b480130b7220c40d1814700021e4c02b832d1076322402181af0946127c37385bd0182195c1c492b110063b5c2ab809b1232134430742b389be08aa158c1c314fe42a20bbc177059a0b545af42a18c924f6a0ecc1d90e6d0a2e0ec82a91ced07660ec81c700ca16e41eb86f3087a46541219269099a232a0ecc1d907ae01940e3843d05560a8c49083d70e3d0a0e145930b050626bc4de89c3137e0acc4ca428b85060a2c15089af137a270c15989be85430b244d689b48517264c16489948507070c25887b70e2242a406880b7051509c61eb8053021a23440dd839119a605dc25d82d5059a02dc56d426ba11a46ea134c059211a49c2130c22504b5097e2a583d324fa115c943425d8ffa494c070425b8c7639da12bc013068508fe37c811f0e6212fc30b401d809a0ca411f8b39060a294c060801d127108fe194823f14a60c2417983590126330c5c2423f809a030400e8b8505ea2f2211ec05305aa2f1a104c3210411076e15085ff03b5084e2ed82aa83f726f474d81e5172218dc65784470e861ee43ec405396d2259c09381fb00a63a6c3149265042623b46f386f305aa259c12b82f526fa4bc425c8bca842707ec5b4896700a6499411f405380a601a430483d703f608f40d7821319a60f4c5d8421385aa07ea029c1fb16d2049c4b3812526320b540298213246e2f2a12bc2d5170d07ee5cc8b690c120f4c1af8b9103f6111c65092da83f70f5c4de81c3096e334c3d881fb04974354124ccaf15cd08fe16a8052847b0b544e7423980ca0be2119c065251d08ae319807705320a0c7554229854a307c1514227835e11640004099846e0262110c4311001047e11a8683023d03f640085c9086203f210fc1f51a9d08660398252840f2dfc46241ff8196249a0a5c04902950206026808083ef01240b241df8486005c8d7418d831a252413a41db857a20e46fe91d91855006e174801a83ab3f7c6bd82051d95072645e8fb483270c746b5900d089e20b20c2c13b008204fc009876907961fca0c1d357129d05de5b682c91739053602693ce828316f4026825b0e26002208fc4ef0e9d03be00b8219099503ae348860481c30d4403b402d805a387a03cc7a30226059a029cb99170e0bcc52a404f856e0a8a019d1d90371004602983b11af2038400880331a1603ac027405381c200040088d6b0066342c01b8079044a35d420380531af20e6c0758d6f056218e43b8405381c200440198d0b0aba014c1dd40e189f21752008c3ab072e35d46b78713002100ce6b583b507660e746bc8d751ade13b4697803300f31c4c4b140338476354415c86870d7e065403b84831ab900460008c1f075e0eb403b8d0b1af2102c019817100f2258c112922501c21c0c6b887731eca459c22d8011256103ae21988c680a713e41cb8053118e14449e884d90a71014e2de8053073635e2029cd6b06fe1d9c37784f90ace350c253874d0a7219340d38511000235b42db87cd1ae2107c23a93fc809f0e646b785bd09f2159c6a181d51ad60dfc3b3877300f23d9493385410ed6426c3b8870b0dde13b401b8335180e129c3a6804f0a72069c4b185050a22197411287bf1ada09c4936848f19c60f041df80530f9a05440dd86cf0dda047c30a87e281c303ac07040e9827a03ba073c0e7198a2f840748a5f02820c4c5a4414182ee05040a6417796e2039c0748a5f054e2e2c09a830117c105365ef804d13ae05dc5dc41418282)))) (q (q (q (ReplayFast.packedGroup 6 0x147a06cc671273617ec0c888f9019b0bbc1828a3080274c2c1678013065217ec0c8930b059e036431081c5019901463708050819b28446118a1b000a1b843378051893a1a6a009c3290bf601440c880d90c4202943d887a505e6004c32e866f05e22c6a009c1910bf6014419480d90c42039417980a50f6e1c442ed80050dc21a6c08b810102de033450f8069162a052400985e8822f0bcc24a80a50f6a1e6c20d83dd093a2c6a072c1fb05e60a0a06cc0510bea17e42fd8191038a0ca4370861d01b2042c2c181b325aa426429084571181036602880a50f621e942fd81910cba19bc0728a1101b2286c08b8abe81cb0bcc58d811716a501462fc85fb03221b842238449037204a407286b90cda0acc19d805083730ca431040e5888e17e4370861d065a06e407241a58d720732056c5b90349027e056809e81df019417d40eb801e03ba06bc64b01d5021604280d681871314061426780ca108a120c06524d108e600290e082230014088422f8d164742110c0f30abd073635b81cc843b1d5c1854207882a172a0d2c2db0349075e13f828882cf08bc0eb41338b721b12061c4cd055d024e0328350810313bc853850f2315012e2df86f6800b16e400284f725420b8c10e8457043a001427b85b901020b8c06185710686159c74d875b02820d1c9964005800a089417e4005875a0bfc2dc80931a520a2c10e85710afa0d0c12082ff047216e413381670266425428e844500960012049c2e3043a115c1108025037e020411083730b72024c2ae8369154a2ab455785e1040d0da6171808104420dcc22385b90aba024c295930c868f020437a836c847302041b4404b8232012a10ec34706e208e40d782ff244208741134371a73611621b6c2a506d30db41d8836886db0d1c17f823904b10da617e8239068e019c2dc853d05fe0c7484b8d29062a099c86587a92312134a11cc5b90299088617f83b1076a08e207fc0ff04410d9e00f92a486cb1e140f143478b7214d218ec5b905150bfe18e82e38b72002429a428fa3364e12133c39b16b5059e2b8857d05c6099c17f412b8dd204aa054c16708e211da026c04d05320a3c762404d9c4e0a3403b402d868e0ffc0164013802602a2002c04d00090d6602684888433013410c418d80260632064c04d01910d5e02689d886ab01341d042af80260aba0dec04d03790d460098a50825b004c0964161809a05821a7c04d16310d3602686648693004c309434380261b021a0c04d12b90cee0098440821b01340864337809a1ffa19ac04d147d0cb600984aa8643013486c430b809a1dea180c04d21190bfe009883685f7004c3c942f9802617da171c0130a190b6e00984dc82bf004c0af42d1809a20a2164c01309350b1e02683e4857b004c21f42b380260e8a062c04d01890a2e02683d8850f01344d14283809a267213ac04d135509be026899e8053004c014426b809a260a134c04d13090996026898c84bb01344b6424b809a2642124c04d13a1091e0268986847b01344cb4233809a25e210fc04d134d07fe02689ce83fb01344cd41fb809a25ba0f8c04d13c50796026897c83b301344b841a3809a25fa0c4c04d12ed060e02689de82b301344f04145809a2602095c1410cb1038e694814101c635ec10f8d3e81c74d640c140278a8e009a057cc1f014d001e3b8800724f1001600980ff0bb2184c0024073882a304a037c6e724fa43e423540618b7201848c681af08b2089c81d81fd1e9901860308459044e002402940618b7206bc22c8826808f0f4c1af4033876616e434e804707ae00cc039806f02b21bcc846803f00260d0c213824d065e01543eb807d108e0f5c03986e30b724c7c45d91d90cde038c113814524c100ce02385970b720f5c45d803323b219c491e814107a601f451284d91a7615bc0c4824d015e02840308123025501862238061027a0eda030c4d91a7616e42ce81a3248201b432087c102a6104403041a3869208ac42381fe8313004c86c895d03d6432c95284c3106d05662dc8671117501861ff82ac808f33142ff8047002617ec2dc8e77015e028445d91d90cde0e8c2de83d302b2136469d826503d600640308145272e048c029822682b31f5c3798808828b4ac4996406f87ae00e4135406d82fa18ec0368a3d0c9e051438887b700de18240ac406f80da187c037844724ae2e4a0a2c06d0c9e28f41e98b91028a187c9e0806f03ca111c5c984950962092c3d8414587a601b40268b910c9e05143048b99031207ec573418980da28f40ac87b121aa1ed43f78b9925b62e5430893bb049105664678ac2828b01344de90a907a62e42037c6e7276501b6093814500da4c2c3f3848500de16e48ec84470312121437185b9263e042c33781590c5906262de894680db01bc194805300da16f430f82c7149204aa037c06f02fb049c0a2c039024901be037832900a606043f3406f8652013436f8145061a01bc1678e5b142a098c0f0414f80ca00e4330406f80fa1f9c242814f00de1f9a0a2c14513a1053e1198180828b0f4c0be8329002605140c482cf05922cf45b5873720d207840ec814e83132f049858449177905165d9875d0252115c5de8d3b27822dac16482b10fce01a40a2890482fb070419480531796091c3b087b9033647d20acc4530f5500760ac939b003903c60e784570c3a) (ReplayFast.packedGroup 6 0x1dc020813f0276117c48c800080b700dc4374001800200a41a285b91dae0044039834b07ea1dac27f909b015e3f2a01dc5b9007e00d40148101007601cc02d809905421dac84d83b9015f0d142dc8ed70b3a4294085405b8052004402d88ff04be0d8c28c834502f21eec99e84b910ad026601d83450b723b5c2ce819d0fca01cc03d808b041e040c04c408b8f663f7203dcfc106d63ec2039c5b90b3a0ee493f810a807f00d40148011007e117c03d859d0b720e741d986f304c2022c09f8077077200ec195810b0a8201ca045c345000224641dc832b0216101c454407b873a0044197828b05761ac483b8534806b164400840298022164423c8081002203bc7d680af1d76406401480351bd201ec0b7807680f7004402085a50102155a01ac23b1eb20e741d98fa31f520ae4343807708ba1afc0ca807b1f4a3dec16b845b01ea486c2ec80351d360fc2014c081002200a46f483b304763d640778fad1d763ea40b38f7b0aae00d601f8059073a02847d180df057201da014c081002203bc7d680af1d76406401a80fb1f52045c34380290d8e3e8a014c08b1d7640642ab8059232a4804919851b05ae06c43aa8029008201da08bc0fb1f523aec01a80ef1f5a02bc80c8f59241e08c4384867f0d021ccc7d790a70aae09e49dc919481f703ec02085a50aad03ee03b8ebb006a02bc7d583991f4648943848733179903be0c982e2815f02bc1da8364815f3aec11a8fac814f074c03f40818022029c09f801101f6316c05383af075600042a480af0cae0e5c021830101de08b41bb807f06561a04204810b0e5209e4040832306ae0472085cf291d7e07e47e0410984f24b9207dc01126e2316c2a483b8802300446b5805780ae0eb46bc40579a5e15740088d6b128203ec685803500ae042403b814b07560e5c6ae8d751ade0a049284109802235ac08480111ad60ae41cb8d6e82130eac6ba405780ae0a5c6bd80fb1a1600d42ae8941002235ac1d58397128648ac6b74057802235ac0248d7b2432015c6bb80fb1a1615744a08cc70e5e426c0088d6b09de1a0c1cb907d1add03ee00883af1ad5015e13c816503ad004600880051af100461a28011022e35d42ae8d2f10a603ec26d80e28023045c6ba8d2f147608d4343801100ae296c6a8859d12ad00460858d2f046a011408b8d75068a104c20383fb021235ec0008d7100221c5c07a80cb016241cc8d24117876604841cc8d6f068a045c6bd8d0b1a5e03ec27584d9077a0a2a090c3b3022e35ec6858ccd0ed60e6484d8d6f0a820c6208bc3450bb60ecc69780fb01c5042e1a28d2f046a34bc03b8d6b021603ec89680e2821734bc6b5807707660f9c6ba41099ad6258c1338077082a0ecc6ba40fb9a1603ec2ce83c50b3a08dc6b5803709da04241a591a50ee21dac13c870b0eb2426c29a832905360c7c14c8d7b1aba01dc07992a505ae042c91283171ade1a1c1cc8d74821705d41898d7519c60e646b741098a5635da07dc55d1a16214c6b58d2f006e13b40f780fb0aca158c851867f097a35ec0088d77019614bc8d2862b10b503ee6b587d10fa61dbc39a84630df2231c06587131af503ae009865681cb076c34e40db81b22cb459180db159d02ee294934b23de1aa405d40d981ca2cc4137834f01b2284c59191b30f6e1c441e9820b16490396591826f019a065c1e980b916490366591826f01ca01ac06c40e580ca071c223835d0895036606c826f165a0a3c05b8ace81b3019401c83d302922c9422380d881b709bc36d834f0cd5036606c8cd304dd036636b86d1032e2cc4066c01302120532009d39b002614d2038c6e121f21a6a009c0130b721b8434d866f0ce200cc31d85fb03220334099824300e1033600985b90dc21a6c338863b0bf606448d6800f00e2004c2dc86e10d3619c4019822e81370cac2ab84071e9501be03784d880274e6c2fa85f9002606cc29a4013a73617e434686e102160b2430e861b034e17a41f080cd0bea17ec072801301f615649d493450756036c04d82e9103a0b9417b40138bf61a34370810b0c3a03640c8862107c2004a072c5fb0d1a1b84085861d01b206442f483e10442036c1748621002712140668449002612742a940138026033206cc5f90d1a1b84085861d0bd20f8406685fb0322036418182ef060a04a45198a23058603aa06cc68d0dc2042c30d83e10bea17e42fd80d902ba08ac2fd868d0bd2064406686e107c217e406c81290216186c2fa815d0c3a2a141d5911701ca03ae224800081cb0a3413d8eb31d5a0fd475840db833e06a40d5814709ae43b206cc5f90d1a1b8408582c90c3a17a41f080cd0bea17ec0c8807101f603ac1068559275203641878a4301b644540d4819f028e061c87640db84e60d0422482c081b30094537831b04d206f45418a99153602dc09081510e4a08243d393c2819b17e42fd81910dc24e6c06c811701b6033452088f9061e04a427a40cd819a04a418140db8bf217d415e831d01b21b846a685f50bf206cc07380152736064406d82331482070436e91ca81b74e6c2fa85f90366039c00a8117060a039406d411781b24e6c2fa85f90bf606443708a17164e0c241798a79162e04a415e831d0d36121408b412987c2042c19282150591045e14381b3002a039c072c607048903669cd85fb01b22c9c0c88a170ce2)) (q (ReplayFast.packedGroup 6 0x12c3ef802323b61042011c0190b720c0411685492352248a003c3d31a7600bc03685bd00460eac003829d005b164c208400787a634ec011863b000e0eac017806d0b7a006c02d80ca800f0f4c2de801b00d2098402d800680470f4c69d802f00da16c42df85bd006e0adc0258031052616e434e801b00320a440bf82df2122090c42c835917d201ac6148039004600b402b4037a08e00c631d801b032e00bc03680d905aa043a017c5bd005e00642dc801b0c76211c2f686e3006216c473b8037048500c631d86e3003216e444481eb1cee19c40ef402f87a6006c00c85b9005e08941268847048616fc2d88031006e0134037403787a634a4748822d00021d4447e4031805e006c1268847044a00c47488035000100c690081eb001a005c0498306805f18ec0268310803718ec00d401f86e60caa00dc04d006216f43738791003e00c400d85bd0b620f4c373801307d219149e3802f00da15840f6402f9cee34ec22380190b72090c037834d010e119c2088641066e03643be820101a5007e00d80cd006216f42d886e7003216e4017801f00da0ccc12187911112191401b81e1027a234a017c0190b720894017401f80e216f42d880310036033437380190b7201e4031842104320c541b982430f2217a433d91af003e094a03cc0cd006216f437385b107a600642dc87a9062a0c042a48059077615543fd4063803216e40b181d10186473c031407180e201ac1e985b10036033422386e7090a129403c81d10c9e12c410e910680f311bc2d5808280e316c400d80cd0dce01c4252830b03a2424407f93aa80e3006c06680310b7a1b9c2d883d3003216e418580710602152402c845720d20eec3f886690aa901c6373831506aa19ec1f0888880df34ec00c85b90bda001c034806b01960c2c1cb83ab00f21a8c1aa4007803200041cc8006806f1b9c00c85b90486021c3f040318b7a34a4018801b0b7a16c4373822d08ae4f0440088d50c32033401b81d106dd00de252878a8063006c2d885bd07a61b9c00c85b9002617a43228d2904be0244180822d027e00c49e086fd0bd2004c37380190cf619dc2a282f907c5006e2de806f0b7a195c2de85b100360e6411680690dce004c4a690f904c200041f081b51e9600dc40080a303c2114447b40378026129200dc01b0b7a16c437390f907c206d4195401b80e2006c00c85b90b7a1b9c2d8859d21f209841f081b507721eb403f8557006e101c3438a5a80e316e42de848500e20f4c03d8d3b09b101ee2de801b0246060202ed2030f51006e2de85b10dce03ac32b90f9183e0f84037822d00ba20c4972801a80f30204034898880bb16f4021862f235a025a026c019029d00ce0328019031d00be10d88588033006401786f312420064180804d123a01a4017803f088e0f4c126807d006609c2017c0190602013448e824d044a01f403493c9007e00bc029404d80720062017c0190fae0ebc3ee83af076600643798069007e155c04d828d17cd006603e8018804716e40658a4b0059006600c82a9004500b60be88988033008c00c832112c6108c26c93d303d5008e73b8019875e00641268053003216f42dc84d903de190420887c10476054c2ce82010406361c01e82ac80330ebc11d822509b207bc016802f0b5e16ec0a0919300f6008c00c933d01fa09da017c02d09b207bc11d8225011613640f780cb0066215c03681ec805b13640f7824d047600cc2de80cb005a215c30281ed01622a440f0402d808a13640f7824d047600cc2dc8503005a455c0f690cb016204bc00b80190236474c731804d015a23dc03c83b303cd00b6065822509b20044019859d099a133c28b851b0132005c02e81e901620dbc1739281042e0e541d983fd005a00ba04cc04503d6028419f408b83aa01dc0118419105901ee3fe8022805f00442dc8fad1d9220ac40582051fc205047ee402d9eb6225c7d78ebb12ea00bc08f4023805a00442dc859d053a01ec0118ecb21063aec74c868302f5008e2ce8023047e3eba011c9a90b7a008a03dcfad1d9220ac4d44073824a0274055825680b722bc06c404d815a0fba020c46f009500ee0b7871b0e122034082403587360e742f68029072e0e6c76b8399073a00d401d838b0082013403f820700ee019409a8738809b0044014805b06961dc439a8059030a01dc103892d1b750106008828506561694020804c80770a2c01ac01100520e5c1cd8ed707320e741e98007065601fc103807700820e64014839d07a6001c195801100b60e5c1cd8ed72126167402c834b0ed6426c3a583b8800700d401483450022000c020813f08be2462001c035007e001c01483450b723b5c008822d00ee00ec1368771014e000a01dc077068a05e43fe80e1082a1bfc0e4400380ee00441168029007e016c01a800304f200ec2e0825f06be133c139856d1c8100ee385871d0392067420a81072369001e01483450b723b5c008805b00b234ec849804100ee00ec0e4819d02e21054136800701f100ee00880592126010403b85b9060200a403682a103e61dc426683950076469439f8002807709e40aa822a80030f4c00885b9007e00d401483450776000402c8d3b2126010403b803b00da480201dc3450b723b5c2ce805b033a1f9403d808b24fe083c2a08103147100060088029007e016c01a83450076) (ReplayFast.packedGroup 6 0xa948238022806f0a8c1158022806b0e2c01c4033842e00e2012c29d0556008e0128287000e331401180251699008e01280150066019c01a802303861b6c3358a14806b070c01186db236246ca019c02500e229e2012c02300e20094019826b22d21ef43b1803501b60b1433e403580e200cc13580232736065c2298529270633140ee40338066065c01b80db004a0252019c033019a00dc06d803515b20bd40608acc806700cc01a89fe806f00d4019806713fd009601984850926121c012803700de015c5104037804a00dc24384930066008c00280db00c607ec5108a1b016619bc02888ae80c7008c002806304ea23ec058806d07020e2c0cc8b4280c701941654025890e124c0198071004a2a0453d81111ced00d60198071006a1214243800700c601bc012811114f501be11c866f0396286a031c007006a124c019807114422a0402bc63f11f500de229819708a2124c066800a806b001c0198071006a09ac03381fa806b008c36d81c3239500ce24a8033032e00d49cd81bf004643740b480cd0c0e0cda01ac033032e033456c8033032e0c340314033837e008c24a90dd0f6e1f540198331049500ce0df8023092a437422987bd0ec61edc3ea802300e24e8c29485a30b4e036c9c185870b0a17842ef85e500661fe466288c88067331446640238046065c0198035016e01ba011c0630046065c1708197014a114c02d402386520334011830d00ae030401b4071844a11e2037c527000101b624f815b031e11f406a83ba80c74e6c06d4061a7364f2201fc069007d007617585f28017002c52b818100c62f1400e830703c201843398b6a803b4e6c036400b80da4e1c036801d08ae2f045de82490002070c0608b8918462f140ad86a502ae09040398485011e01a4005401d8492000400e806900de171c577406f8302121404f80ce803b0074242818100ca1e1a00ec01d16d601b49cd8060803b01b430f8127003a01bc183846103c101be30f812b0e8901b65e5819b049200045e587d90db6070c8d88aee80c709240008aef0db6217c9ea4061849e2e6a00ec1c700ca051a000c00100390176000814c80b70004073405780020452029c0010191013e000829e809b000425a404b80021a52023c00112510106000847e8073000414540378002287201ac00115a900ce000821e806300040f2402f80022c02016c001030500ae0008158804700045ac401f8002282a00dc001145100660008bea802f00045344007800214d2001c135000316f400f801b0006001c0348261002e008c0004017800e00e40348003090a007c126864f002e006c4b2810d09620f4c3db8711215205da00bc00704c201a4001800187320002003c003003e006c00c85b904b634a40f681b70486001c00f8d2903d607b400b851b099a088c420804a8007096c0158003003e006c126863d003e006c01988d1092a0c52015c003003e006c01c802b049a18f44689201092a0caa015c2610006007c00d80238c762262001c25b0036089c00f82250006008c2d885bf07a600642dc83bb09b24f440f681eb128a222426184cd001a005c063812c80474964694401f8046006c490802b03de007c1e982270a7e18a4126817d009601b4337806e805700ac0038023003605f400f82270c52248400c821b008e14fc02581e300da000c4c4866f06e500ae00f8047003600ac1134023803e006c11383d30c6d007e00d802d08b2007c00d863b00a60f4c1af802d0046098401780070cfe09e42dc81af006215246429133100900c600c85b90b3a1f7414a8651104d00be33f800704f2006c00c859d0756116403087dd0ca20a52011c02d003618ec1e9835f00a6008c00f802d0036116409380070b7203940a4402d803e0f4c1af8629009619bc29f401f82fa18ec017802d0b1e007c00d8053075600c42ab84590fba0dec7a54031805e0c040038059074a013c00f802f005a163c00d805307320eac2df800722ca012c2308301000e01641d28261045a09e400d919511de130c23983df035e116412887dd040624da017c0470036007c016802f00a6006c011c3ab004500be00d824d145500b600f8047005718a429f804123e1007e015802d00560984017801b0b1e007c03686a106e6116447a401f84c2152400f402f800e00ac8b2802d005e152440286b7072e0174195402f8056001c03a8263003216e449783ba805b001c03a8263024e22441168301003216e474d8f6723e2152402c85a507a602a406283f68057001c18a87a900da0f4c1af8279003216e42ce802d005619041dd87c1055a054c3399232805b006c18a87a900da0f4c1cb86a3005e0934185802d11bd00be6948007003216e410d884b06e500b610e8526800701a40148345003216e41e983bb000600d2011c4590245001e1e9800704c2008a003c02f0036001c89f8e9b003216e42d885bf0b7a34a4180822d02c212a43af8467035e1eb2011c63b005e01b400d82c500462acc54f826500d60ac2011c455021e0cd405c8a94800f00bc00d83d3000e008c15b804b005a181400c867106ce191a011c023000e176c31d802f00da006c0cb845501b201348cc864f0c1a016c61d402d803616c42df8501000d008e00383d31a7600bc03685bd004608ac60f802c804716c42df800707d20f4c69d802f00da16f400d82b7056a))) (q (q (ReplayFast.packedGroup 5 0x6e0a080568027001c009801701e20dc2009c007090a111c0328cc527360004009823d03fe0624294858b0d11004e0058001001e2eec8ef8aec801f002c000852905b100360008071155a011c123801b1549000e0068065212e000c01785150a3a144400783cf06c1003e22c835b00710036032909700060f3400780030f46019484b8005001a035c0d28142801b04f4032881f0f460edc074813708f2008c121904705ba068401d872b09a6131c006400f801e000c23c800500c600e41e780b1027a207a007c00300720f3c015400d801a003c0c681f28007008c0018049235a07dc823400380ca00c401e803100ca000c009909710461ba40034013800a11e403290970efe191400993b903e6396c19f8c87008a1d7c8ab87a2800704f40188065212e000c2b6845903e611ec40b40038082000c032813f0046002c93d81d5051a0c4c0258f028083008c09f80310822019401ed097232500d69cd8016806300d401893c900824f04817403b84fa45b201ac023006205048234031827e34a2017c3cf00bd00ae032813d1041005e0038015802e073c02780150a5a4f24038802b00d200a40048cc51d8e0d1409f803d00ee0a64659892d17ce3f5c39993f50076129423880dd1be500ae00b804f002a14b400293c9198a3f746bb806b0012111c015814504ba00c434180be805706fc05e802b035a016a00bc009002a0b4c011802f0232044c6628017039e04dc22c8035124243243588039069207bc3a9853e806b013c9e48039069203b402681ed16b613342679059098600d41c7912302590136098815f011100be00b8258805b1f84694401b8bc24e0a00bc017003304fc004401780124f2400a852d009e0b341698023002e08b40e780050272006486486af100a1bcc02c84791122432c1218039099a182c272401980da009200bc2a70012111c900818b002e076450093990035005e1c1817307660caa00ac019000e11e4033801500de00bc016801700d606ec05b80d10e221edc662804c80df005429586db08a201bc0d18a0d038619aa037c07b2495005600a845100b5005636d8451095a00540d1866b1419005636d84850916125c037866b002901be0f882d1047100660038479003214ac027807900fa0064295924b037e12c435385830b160c9c3d881fd0f4a01ac037828f06a602d41e887530702431457f407d803201e40b68495213201ee2c5801480f3068c9cc8a0c809f001c033847880330014017802d016e01ac0e180d10e221edc02784b10dca121434d866f0032122c0e5801680e70234416406f80d647b2036d323006d018e1e3803880af13ec5b7802480a3) (ReplayFast.packedGroup 4 0x6410182050021008600c828d0021006e1408f84802b001c00a939b198a09540e790c90d62005401280f3003607bc017401b802a006c00c8020805f01240294015805e00540038003001100560038061000e11e413c8225273600548d28026805f00bc00c8025000e176c89581cf0fc2038a017c01927a6001a013c0730033001c00c8027082e0a34013c0270053008c90081cf21921abc3568f8f024e00140174027800a00a4018939b002e16440138556805315240218007039e0b1c116830100364e6c00b9371068a01a423c80670072002c01483b9040607d48d686831ead00e69b88c850679009e01391a4806300fc00383d50de60a34038939b075e005c8d28556803f008c00f893e801f001c030800e803f000c012400f801e001c9cd802308f2001c6628067002e2bbc1898a04801f00c423c800700ce4e6c00b800f0072002409f8213088e04fc00f8add15da08f4000818b02d60b3405d4039801e34a200fc01f04ba0bb4506400f800e073c23c939b002e00c4662806724021f84876844715da08f40c0800e806311e40038cc5039e019c002812700564e6c153801721921abc15f802f21664f4c009c01303020c52017c479232a13343ca86f3048500ae662802b27a619d48ca939b12560092015c003216601d423c80670f1d)) (q (ReplayFast.packedGroup 3 0x242238003045a001c00c801b002900260048006800b001c000800500060022002d3c92256000400381cf003200b2000c05d0002019400b93c9000e0024662813f0025000602e8037004a005c0008007001e00240e7858b088e4324357801d041a08ec12c8c85027200a415f80f7016a08443a187b9000a12147104005800a02141dd401d839e43243588025006e173c0028243003a0cbc3eb8055006500760e790c90d5a44ac38a93d30039006e084822a803309e4015400384f2000a00ac279003d004677a8479044a0054008827900a208a40a08027000e00d48d24011802a008c028802102820044100801a8023) (ReplayFast.packedGroup 1 0xe20f54000805d000a000c0084001800e331402e8017088e002c000800c800b000402340038672000602e80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27780 : (runProg 6 (evenMask 217) (s27780,get4 s27780 0) p27780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h48 h76 h82 h84 h87 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7762,(R u1 Z4 1)⟩,⟨(R u20 Z984 20),(R Z5089 u87 87),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z7006,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1293 30),Z5339,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨Z3194,(R Z7173 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R u30 Z1510 30),(R Z5506 u87 87),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2575 113),Z6708,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z7290 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z710,Z4767,Z710,Z710⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨Z2801,Z6842,Z2801,Z2801⟩,⟨Z3665,(R Z7573 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4008,Z7795,(R u65 Z29 65)⟩,⟨Z1074,Z5114,Z1074,Z1074⟩,⟨Z2191,Z6022,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z7044 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4341 u87 87) u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1324,Z5372,Z1324,Z1324⟩,⟨Z2384,Z6444,Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R Z7196 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5531,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6739,Z2647,Z2647⟩,⟨Z3458,Z7329,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R Z4816 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),(R Z5733 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2881 u24 24),Z6874,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3719,(R Z7643 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,Z7850,(R u65 Z63 65)⟩,⟨(R u88 Z1118 88),(R Z5141 u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2238,Z6108,Z2238,Z2238⟩,⟨Z3097,Z7106,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z341 79),(R Z4396 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4651 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5564,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6764,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7361,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),(R Z4852 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,(R Z5778 u100 100),Z1990,Z1990⟩,⟨Z2912,(R Z6911 u82 82),Z2912,Z2912⟩,⟨Z3769,(R Z7664 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1260,(R Z5176 u106 106),Z1260,Z1260⟩,⟨Z2312,(R Z6184 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z7136,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4460,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1492,(R (R Z5436 u87 87) u106 106),Z1492,Z1492⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7263 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1813 u100 100),(R Z5601 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2775,Z6812,Z2775,Z2775⟩,⟨Z3618,Z7444,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z875 20),Z4902,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2096,(R Z5851 u106 106),Z2096,Z2096⟩,⟨Z2977,Z6941,Z2977,Z2977⟩,⟨Z3831,(R Z7687 u92 92),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3950,Z7766,(R u1 Z15 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R (R Z5095 u87 87) u106 106),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2148,(R Z5982 u92 92),Z2148,Z2148⟩,⟨(R Z3016 u106 106),Z7028,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4306,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,Z5350,Z1297,Z1297⟩,⟨(R u48 Z2351 48),Z6288,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3198,(R Z7180 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z482 u12 12),Z4512,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u30 Z1514 30),(R Z5514 u106 106),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2598 49),Z6716,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7297,Z3378,Z3378⟩⟩,⟨⟨Z719,Z4794,Z719,Z719⟩,⟨(R Z1896 u38 38),(R Z5671 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6846,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,(R Z7577 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,Z7835,(R u65 Z34 65)⟩,⟨Z1082,Z5124,Z1082,Z1082⟩,⟨(R Z2211 u47 47),(R Z6036 u82 82),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3063 127),(R Z7050 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4352 u87 87),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5377 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6464 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7200 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4580 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u20 Z2665 20),(R Z6748 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R Z7335 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),Z4824,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z5746,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6881,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3738,(R Z7648 u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4152 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2243 48),Z6132,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R Z7112 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R Z374 u24 24),Z4417,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u20 Z1399 20),Z5417,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2528 113),Z6564,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4664 u106 106),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1734 u38 38),(R Z5569 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2727 113),Z6775,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,Z7387,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z786 79),Z4858,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),(R Z5787 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),(R Z6915 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3794,(R Z7675 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨Z1273,Z5190,Z1273,Z1273⟩,⟨(R Z2319 u47 47),(R Z6200 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3140 63),Z7151,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),(R (R Z5457 u87 87) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),Z6660,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R Z7278 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨Z1820,(R Z5615 u100 100),Z1820,Z1820⟩,⟨(R Z2779 u38 38),Z6817,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3633,Z7458,Z3633,Z3633⟩⟩,⟨⟨Z963,Z5075,Z963,Z963⟩,⟨(R Z2130 u106 106),Z5862,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,(R Z6972 u92 92),Z2984,Z2984⟩,⟨Z3848,Z7739,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,Z7783,(R u65 Z21 65)⟩,⟨Z1048,Z5103,Z1048,Z1048⟩,⟨Z2152,Z5994,Z2152,Z2152⟩,⟨(R u63 Z3024 63),Z7033,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z261,(R Z4314 u87 87),Z261,Z261⟩,⟨(R u30 Z1301 30),Z5362,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2358,Z6328,Z2358,Z2358⟩,⟨Z3215,(R Z7185 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z486 76),(R Z4526 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u30 Z1518 30),Z5521,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2623 113),Z6727,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7304,Z3395,Z3395⟩⟩,⟨⟨(R Z723 u94 94),(R Z4799 u87 87),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1905 102),(R Z5709 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),Z6852,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7618,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,Z7840,(R u1 Z39 1)⟩,⟨Z1086,(R Z5131 u106 106),Z1086,Z1086⟩,⟨Z2218,Z6064,Z2218,Z2218⟩,⟨Z3085,Z7058,Z3085,Z3085⟩⟩,⟨⟨(R u102 Z293 102),(R Z4368 u87 87),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1356,Z5394,Z1356,Z1356⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z6480 u92 92),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3250 127),(R Z7221 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4624 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5541,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2678,(R Z6754 u82 82),Z2678,Z2678⟩,⟨Z3493,(R Z7340 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z751 79),(R Z4828 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5766 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6889 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3758,(R Z7652 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1228 88),(R Z5152 u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 Z2253 48),Z6152,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3118,(R Z7116 u92 92),Z3118,Z3118⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4422,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,(R (R Z5421 u87 87) u100 100),Z1407,Z1407⟩,⟨(R u113 Z2532 113),Z6584,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7252 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5575,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),(R Z6781 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7392,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R Z4867 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z5831,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6922,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3816,(R Z7679 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4270,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1283,Z5327,Z1283,Z1283⟩,⟨Z2328,(R Z6220 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4482,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1502 30),(R (R Z5481 u87 87) u106 106),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2549 49),Z6676,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7282 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z689,Z4755,Z689,Z689⟩,⟨Z1827,(R Z5635 u106 106),Z1827,Z1827⟩,⟨(R u102 Z2789 102),(R Z6823 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3641,Z7479,Z3641,Z3641⟩⟩,⟨⟨(R Z967 u84 84),Z5080,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z5882,Z2135,Z2135⟩,⟨Z2990,(R Z6978 u92 92),Z2990,Z2990⟩,⟨Z3861,Z7754,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,Z7790,(R u65 Z25 65)⟩,⟨Z1069,Z5109,Z1069,Z1069⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R Z7038 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4326 u87 87),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1305 30),Z5367,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2367,Z6412,Z2367,Z2367⟩,⟨(R Z3226 u94 94),(R (R Z7190 u82 82) u92 92),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 Z499 76),Z4536,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u30 Z1525 30),Z5526,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2634 113),(R Z6731 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7324,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4806 u87 87) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5715 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2849 127),Z6860,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,Z7624,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4132 u87 87),Z7845,(R u1 Z43 1)⟩,⟨(R u30 Z1096 30),Z5136,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2231,Z6092,Z2231,Z2231⟩,⟨Z3092,(R Z7070 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),Z4376,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1388 u92 92),(R Z5401 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2510 49),(R Z6492 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z7226 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4644,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5548 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6760 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3517,Z7356,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z4839 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),(R (R Z5771 u100 100) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6904 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3762,(R Z7658 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1232 u87 87) 88),Z5166,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6168,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3122 u92 92),Z7131,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4432 u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1452 30),(R Z5430 u87 87),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2536 113),Z6600,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R Z7256 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5585,Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6791,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3604,(R Z7424 u92 92),Z3604,Z3604⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5842 u106 106),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2958 113),Z6930,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3827,(R Z7683 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4282,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R Z5333 u106 106),Z1288,Z1288⟩,⟨Z2341,(R Z6232 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z7166,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1506 30),(R (R Z5491 u87 87) u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2569 113),Z6692,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z7286 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4761 u106 106),Z702,Z702⟩,⟨Z1834,(R Z5656 u106 106),Z1834,Z1834⟩,⟨(R u102 Z2795 102),(R Z6827 u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3654,Z7486,Z3654,Z3654⟩⟩,⟨⟨(R u20 Z974 20),Z5085,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2140,Z5960,Z2140,Z2140⟩,⟨Z3002,Z6996,Z3002,Z3002⟩,⟨Z3868,Z7758,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7763,(R u1 Z5 1)⟩,⟨(R u20 Z985 20),(R Z5091 u87 87),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨Z3013,Z7007,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1294 30),Z5341,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R u30 Z3195 30),(R Z7175 u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z478,Z4506,Z478,Z478⟩,⟨(R u30 Z1511 30),Z5510,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2593 u82 82),Z6712,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,(R Z7291 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z712,Z4785,Z712,Z712⟩,⟨Z1885,(R (R Z5665 u100 100) u106 106),Z1885,Z1885⟩,⟨Z2806,Z6843,Z2806,Z2806⟩,⟨Z3666,(R Z7574 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u100 100),Z7812,(R u65 Z30 65)⟩,⟨(R Z1075 u87 87),Z5115,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2193,Z6024,Z2193,Z2193⟩,⟨(R u127 Z3057 127),(R Z7047 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z285,(R (R Z4343 u87 87) u106 106),Z285,Z285⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R Z5374 u100 100),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨(R u102 Z2394 102),Z6448,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3234 63),(R Z7197 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4552,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5532 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6742,Z2652,Z2652⟩,⟨Z3460,Z7330,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R Z4819 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),(R Z5735 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6875,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3722,(R Z7644 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4144,Z7852,(R u65 Z65 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5142,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2240,Z6112,Z2240,Z2240⟩,⟨Z3099,(R Z7108 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z344 79),Z4400,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨(R u113 Z2525 113),Z6553,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4652 u106 106),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5565,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6767 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,Z7367,Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4853,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5781 u100 100),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),(R Z6912 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3771,(R Z7665 u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,(R Z5177 u106 106),Z1262,Z1262⟩,⟨Z2313,(R (R Z6186 u82 82) u92 92),Z2313,Z2313⟩,⟨(R u63 Z3137 63),Z7141,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4464,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1493,(R Z5446 u87 87),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6624,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7264 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),Z5606,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2776 u38 38),Z6813,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3619,Z7449,Z3619,Z3619⟩⟩,⟨⟨Z889,Z4903,Z889,Z889⟩,⟨Z2102,(R Z5852 u106 106),Z2102,Z2102⟩,⟨Z2978,Z6942,Z2978,Z2978⟩,⟨Z3832,Z7736,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,Z7767,(R u1 Z18 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5099 u87 87),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2149,(R Z5984 u92 92),Z2149,Z2149⟩,⟨(R Z3017 u106 106),Z7029,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4308,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5352,Z1298,Z1298⟩,⟨(R u48 Z2352 48),Z6292,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3208,(R Z7182 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z483 u12 12),(R Z4516 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u30 Z1515 30),Z5515,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2610 49),(R Z6719 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7299,Z3380,Z3380⟩⟩,⟨⟨(R Z720 u94 94),Z4796,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1899 102),(R Z5690 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6847,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,Z7596,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4032,Z7836,(R u1 Z36 1)⟩,⟨Z1083,Z5125,Z1083,Z1083⟩,⟨(R Z2212 u47 47),Z6042,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,(R Z7051 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z290,(R Z4360 u87 87),Z290,Z290⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5379 u100 100),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7215 u82 82) u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4584 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1618 30),Z5537,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u20 Z2666 20),(R Z6749 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,(R Z7337 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),Z4825,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5750,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2886,Z6882,Z2886,Z2886⟩,⟨Z3741,(R Z7649 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4158,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1222 88),Z5147,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u48 Z2247 48),Z6136,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z7113 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R Z375 u40 40),Z4418,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1401,(R Z5418 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R Z7237 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4665 u106 106),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R Z1735 u38 38),(R Z5570 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2731 113),Z6776,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,Z7389,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z787 79),(R Z4863 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R Z5788 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),(R Z6916 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3810,(R Z7676 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4264,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1274,Z5192,Z1274,Z1274⟩,⟨(R Z2321 u47 47),(R Z6204 u82 82),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3151 127),Z7158,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u94 94),(R (R (R Z5466 u87 87) u100 100) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z6664,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z7279 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u30 Z683 30),Z4752,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1821,(R Z5616 u100 100),Z1821,Z1821⟩,⟨Z2781,(R Z6819 u92 92),Z2781,Z2781⟩,⟨Z3635,Z7459,Z3635,Z3635⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5076,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2131 u106 106),Z5866,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,(R Z6973 u92 92),Z2986,Z2986⟩,⟨Z3854,Z7740,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,Z7787,(R u65 Z22 65)⟩,⟨Z1057,Z5104,Z1057,Z1057⟩,⟨Z2153,Z5998,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z7034,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z268,(R Z4320 u87 87),Z268,Z268⟩,⟨Z1302,(R Z5363 u100 100),Z1302,Z1302⟩,⟨(R u48 Z2360 48),Z6342,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3220,(R Z7186 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u76 Z488 76),(R Z4528 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u30 Z1519 30),(R Z5522 u100 100),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2624 113),Z6728,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,Z7305,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R Z4800 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R (R Z5710 u100 100) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),Z6853,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,Z7619,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4126,Z7841,(R u1 Z40 1)⟩,⟨(R u30 Z1093 30),Z5132,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2219,Z6068,Z2219,Z2219⟩,⟨Z3086,Z7062,Z3086,Z3086⟩⟩,⟨⟨Z294,Z4370,Z294,Z294⟩,⟨Z1366,Z5395,Z1366,Z1366⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6482 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z7222 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4628,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R (R Z5544 u100 100) u106 106),Z1659,Z1659⟩,⟨Z2684,(R Z6755 u82 82),Z2684,Z2684⟩,⟨Z3495,(R Z7341 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z752 79),Z4836,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5767 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2897 104),Z6891,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3759,(R Z7655 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R Z5154 u100 100),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨(R u48 Z2254 48),Z6156,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3119 u92 92),(R Z7117 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4424,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1409 20),(R (R Z5424 u87 87) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2533 113),Z6588,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z7253 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,Z7393,Z3598,Z3598⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4883 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5838 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2953 113),Z6924,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3817,(R Z7680 u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4272,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1285,Z5328,Z1285,Z1285⟩,⟨Z2331,(R Z6222 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z7163,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1503 30),(R Z5482 u87 87),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2550 49),Z6680,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3322,(R Z7283 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u30 Z690 30),Z4756,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1828,(R Z5636 u106 106),Z1828,Z1828⟩,⟨Z2790,(R Z6824 u92 92),Z2790,Z2790⟩,⟨Z3642,Z7480,Z3642,Z3642⟩⟩,⟨⟨(R Z969 u87 87),(R Z5081 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2137,(R Z5886 u82 82),Z2137,Z2137⟩,⟨Z2991,(R Z6979 u92 92),Z2991,Z2991⟩,⟨Z3863,Z7755,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,Z7791,(R u65 Z26 65)⟩,⟨(R Z1070 u87 87),Z5110,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2159,Z6016,Z2159,Z2159⟩,⟨(R u127 Z3049 127),(R Z7040 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z276,(R Z4328 u87 87),Z276,Z276⟩,⟨(R u30 Z1306 30),Z5368,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R Z2373 u38 38),Z6420,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3227 u94 94),(R Z7192 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4542,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5527,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6735,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z7326,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R Z4811 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5716 u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2855 u87 87),Z6870,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,Z7846,(R u1 Z44 1)⟩,⟨(R u88 Z1105 88),Z5137,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z3094,Z7080,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4378,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1389 u92 92),(R Z5402 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2511 49),Z6536,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4646,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5549 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6761 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3521,Z7358,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z4848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),(R (R Z5772 u100 100) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u88 Z2903 88),(R (R Z6905 u82 82) u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3763,(R Z7659 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1233 u84 84) u87 87) 88),(R Z5172 u106 106),(R u88 (R (R Z1233 u84 84) u87 87) 88),(R u88 (R (R Z1233 u84 84) u87 87) 88)⟩,⟨Z2295,(R Z6170 u82 82),Z2295,Z2295⟩,⟨(R Z3123 u92 92),Z7132,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u88 Z391 88),Z4440,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1456 30),(R Z5432 u87 87),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2537 113),Z6608,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7260 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z5586,Z1808,Z1808⟩,⟨Z2750,Z6792,Z2750,Z2750⟩,⟨Z3613,(R Z7426 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4896,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z5845 u106 106),Z2083,Z2083⟩,⟨Z2965,(R Z6934 u92 92),Z2965,Z2965⟩,⟨Z3828,(R Z7684 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4288 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1289 30),Z5335,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2342,(R Z6246 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z7167,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4494,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1507 30),(R (R Z5492 u87 87) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2570 113),Z6696,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,(R Z7287 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z704,Z4763,Z704,Z704⟩,⟨Z1838,Z5657,Z1838,Z1838⟩,⟨Z2797,(R Z6828 u92 92),Z2797,Z2797⟩,⟨Z3656,(R Z7568 u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z978 20),Z5086,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2141,(R Z5962 u82 82),Z2141,Z2141⟩,⟨Z3004,Z6998,Z3004,Z3004⟩,⟨Z3873,Z7759,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7764,(R u1 Z9 1)⟩,⟨(R u20 Z986 20),(R (R Z5092 u87 87) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2146,Z5978,Z2146,Z2146⟩,⟨(R Z3014 u106 106),Z7008,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4302,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1295 30),(R Z5342 u100 100),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨(R u30 Z3196 30),(R (R Z7176 u82 82) u92 92),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R Z480 u12 12),Z4508,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u30 Z1512 30),(R Z5511 u100 100),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2594,(R Z6714 u82 82),Z2594,Z2594⟩,⟨Z3375,(R Z7292 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z715,Z4788,Z715,Z715⟩,⟨Z1886,(R Z5669 u100 100),Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6844,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,(R Z7575 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u106 106),Z7833,(R u65 Z31 65)⟩,⟨Z1076,Z5116,Z1076,Z1076⟩,⟨Z2199,Z6028,Z2199,Z2199⟩,⟨(R u127 Z3061 127),(R Z7048 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z287,(R (R Z4344 u87 87) u106 106),Z287,Z287⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z5375 u100 100) u106 106),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6456 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7198 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4564 u100 100) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5534,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6745,Z2658,Z2658⟩,⟨Z3462,Z7331,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),Z4821,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1958 102),(R Z5736 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6878,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3733,(R Z7646 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1150 u24 24),Z5143,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,⟨Z3100,(R Z7109 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R Z349 u87 87),Z4404,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u20 Z1396 20),Z5415,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4654 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1712,(R Z5566 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6769,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3543,Z7375,Z3543,Z3543⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4854,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5782 u100 100),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R Z6913 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,(R Z7673 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4254 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1264,Z5178,Z1264,Z1264⟩,⟨(R Z2317 u47 47),(R (R Z6188 u82 82) u92 92),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3138 63),Z7142,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4466,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1494 u94 94),(R (R Z5447 u87 87) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R Z7267 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4726,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),(R (R Z5610 u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2777 u38 38),Z6814,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3620,Z7450,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z5073 u87 87),Z917,Z917⟩,⟨Z2107,Z5855,Z2107,Z2107⟩,⟨Z2979,Z6943,Z2979,Z2979⟩,⟨Z3842,Z7737,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,Z7768,(R u65 Z19 65)⟩,⟨Z1023,(R Z5100 u87 87),Z1023,Z1023⟩,⟨Z2150,Z5990,Z2150,Z2150⟩,⟨Z3018,Z7031,Z3018,Z3018⟩⟩,⟨⟨Z244,Z4310,Z244,Z244⟩,⟨(R u30 Z1299 30),(R Z5353 u100 100),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2354,(R Z6304 u92 92),Z2354,Z2354⟩,⟨Z3209,(R Z7183 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z484,Z4522,Z484,Z484⟩,⟨(R u30 Z1516 30),Z5518,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z7301,Z3392,Z3392⟩⟩,⟨⟨(R Z721 u94 94),Z4797,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1900 102),(R Z5692 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2821 63),Z6848,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3684,Z7602,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,Z7837,(R u1 Z37 1)⟩,⟨(R u30 Z1084 30),Z5127,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2214 u47 47),Z6052,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3073,(R Z7052 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z291 102),(R Z4364 u87 87),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,(R Z5380 u100 100),Z1341,Z1341⟩,⟨(R u48 Z2467 48),(R Z6474 u92 92),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3248 127),(R Z7217 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4586 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1619 30),Z5539,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u20 Z2667 20),(R Z6751 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3488,(R Z7338 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),Z4826,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5752,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2889 88),Z6883,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3745,(R Z7650 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨(R u88 Z1223 88),(R (R Z5150 u100 100) u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u48 Z2248 48),Z6140,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3111,(R Z7114 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4419,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),(R Z5419 u87 87),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R Z7248 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4668 u106 106),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1736,(R Z5571 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2732 113),Z6777,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,Z7390,Z3560,Z3560⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4865 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2009 104),(R Z5817 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z6917,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3813,(R Z7677 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4266,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1280,(R Z5313 u87 87),Z1280,Z1280⟩,⟨Z2326,(R Z6212 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z7160,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4474 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,(R (R Z5471 u87 87) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6668,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7280 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u30 Z687 30),(R Z4753 u87 87),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨(R u102 Z2787 102),(R Z6820 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3637,Z7464,Z3637,Z3637⟩⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z5077,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R Z2133 u106 106),Z5868,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,(R Z6976 u92 92),Z2988,Z2988⟩,⟨Z3858,Z7744,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u87 87),Z7788,(R u65 Z23 65)⟩,⟨Z1058,(R Z5105 u100 100),Z1058,Z1058⟩,⟨Z2154,Z6000,Z2154,Z2154⟩,⟨(R u63 Z3030 63),Z7035,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4322 u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1303,Z5365,Z1303,Z1303⟩,⟨(R u48 Z2361 48),Z6344,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3224,(R Z7187 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u76 Z496 76),Z4532,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u30 Z1520 30),Z5524,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2632 113),Z6729,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z7320 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R Z4802 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z5711 u100 100),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6854,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7620,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4128,Z7843,(R u1 Z41 1)⟩,⟨(R u30 Z1094 30),Z5133,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2223,Z6080,Z2223,Z2223⟩,⟨Z3087,Z7065,Z3087,Z3087⟩⟩,⟨⟨Z300,Z4372,Z300,Z300⟩,⟨Z1381,(R Z5398 u106 106),Z1381,Z1381⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6484 u92 92),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3252 127),(R Z7223 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4632,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6758 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3496,(R Z7342 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z753 79),Z4837,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5768 u100 100) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2898 88),(R Z6901 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3760,(R Z7656 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u87 87) 88),(R Z5155 u100 100),(R u88 (R (R Z1230 u84 84) u87 87) 88),(R u88 (R (R Z1230 u84 84) u87 87) 88)⟩,⟨(R u48 Z2259 48),Z6160,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3120 u92 92),Z7128,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u88 Z382 88),Z4426,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1412 20),(R Z5428 u87 87),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2534 113),Z6592,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z7254 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,Z5580,Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6784,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3601,Z7395,Z3601,Z3601⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5840 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2955 113),Z6928,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7681 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4274 u100 100),Z194,Z194⟩,⟨Z1286,Z5329,Z1286,Z1286⟩,⟨Z2338,(R Z6224 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z7164,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4488 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1504 30),(R Z5483 u87 87),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2551 49),Z6684,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z7284 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u30 Z691 30),Z4757,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1832,(R Z5653 u100 100),Z1832,Z1832⟩,⟨(R u102 Z2793 102),(R Z6825 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,Z7484,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z972 20),Z5082,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2138,Z5954,Z2138,Z2138⟩,⟨Z2992,(R Z6980 u92 92),Z2992,Z2992⟩,⟨Z3864,Z7756,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,Z7793,(R u65 Z27 65)⟩,⟨(R Z1071 u87 87),Z5112,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2162,Z6018,Z2162,Z2162⟩,⟨(R u127 Z3050 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z281,(R (R Z4332 u87 87) u100 100),Z281,Z281⟩,⟨(R u30 Z1307 30),Z5370,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u102 Z2382 102),Z6436,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u94 94),(R Z7193 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5529,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6736 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7327,Z3420,Z3420⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4814,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5730,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2859,Z6871,Z2859,Z2859⟩,⟨Z3716,Z7629,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,Z7847,(R u1 Z45 1)⟩,⟨(R u88 Z1106 88),(R Z5138 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2236,Z6100,Z2236,Z2236⟩,⟨Z3095,Z7097,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z328 79),Z4380,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u92 92),Z5405,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2514 49),Z6540,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4648,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5550 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6762 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3524,Z7359,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z4849 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R (R Z5773 u100 100) u106 106),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6907 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3764,(R Z7662 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4182,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5173 u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2300,(R Z6172 u82 82),Z2300,Z2300⟩,⟨Z3124,Z7134,Z3124,Z3124⟩⟩,⟨⟨(R u104 Z392 104),(R Z4444 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1490,(R (R Z5433 u87 87) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2538 113),Z6612,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R Z7261 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4704,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,(R Z5598 u100 100),Z1809,Z1809⟩,⟨Z2753,(R Z6806 u92 92),Z2753,Z2753⟩,⟨Z3614,(R Z7429 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4897,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,(R Z5846 u106 106),Z2084,Z2084⟩,⟨Z2966,Z6936,Z2966,Z2966⟩,⟨Z3829,(R Z7685 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4290,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z5337,Z1290,Z1290⟩,⟨Z2343,(R Z6248 u92 92),Z2343,Z2343⟩,⟨Z3175,Z7169,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),Z4496,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1508 30),(R (R Z5493 u87 87) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2572 113),Z6700,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z7288 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z706,Z4765,Z706,Z706⟩,⟨(R Z1843 u40 40),Z5660,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u102 Z2798 102),Z6839,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3661,(R Z7570 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z979 20),Z5087,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2142,(R Z5964 u82 82),Z2142,Z2142⟩,⟨Z3006,Z6999,Z3006,Z3006⟩,⟨Z3874,Z7760,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7765,(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R Z5094 u87 87),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2147,(R Z5981 u92 92),Z2147,Z2147⟩,⟨(R Z3015 u106 106),Z7027,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4304,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,Z5349,Z1296,Z1296⟩,⟨(R u48 Z2349 48),Z6284,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u30 Z3197 30),(R Z7178 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R Z481 u12 12),Z4510,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u30 Z1513 30),Z5513,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2597 49),Z6715,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R Z718 u94 94),(R Z4789 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1894 u38 38),(R Z5670 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6845,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,(R Z7576 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,Z7834,(R u65 Z32 65)⟩,⟨(R u30 Z1081 30),(R Z5117 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2210 u47 47),Z6032,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3062 127),(R Z7049 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4348 u87 87),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5376 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6460 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7199 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4568 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5535 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2664,Z6747,Z2664,Z2664⟩,⟨Z3464,(R Z7333 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z746 79),Z4823,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1959 102),(R Z5737 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6880,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3735,(R Z7647 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z5145,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R Z6124 u92 92),Z2242,Z2242⟩,⟨Z3105,(R Z7110 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z353,Z4410,Z353,Z353⟩,⟨Z1398,Z5416,Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6560,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4656 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1733 u38 38),(R Z5567 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2719 49),Z6774,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7385,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4857,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2004 104),(R Z5786 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),(R Z6914 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R Z7674 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z139,Z4258,Z139,Z139⟩,⟨Z1265,Z5186,Z1265,Z1265⟩,⟨(R Z2318 u47 47),(R Z6196 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3139 63),Z7144,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z406,Z4468,Z406,Z406⟩,⟨(R Z1495 u94 94),(R (R Z5454 u87 87) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z6656,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z7271 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,Z4728,Z669,Z669⟩,⟨Z1817,(R Z5614 u100 100),Z1817,Z1817⟩,⟨(R Z2778 u38 38),Z6815,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,Z7451,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z922 20),Z5074,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2108,Z5856,Z2108,Z2108⟩,⟨Z2981,Z6944,Z2981,Z2981⟩,⟨Z3847,Z7738,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3980,Z7782,(R u65 Z20 65)⟩,⟨Z1025,Z5102,Z1025,Z1025⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,⟨(R u63 Z3023 63),Z7032,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,Z4312,Z247,Z247⟩,⟨(R u30 Z1300 30),Z5360,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2355,Z6312,Z2355,Z2355⟩,⟨Z3214,(R Z7184 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z485 u12 12),Z4524,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u30 Z1517 30),Z5519,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2622 113),Z6722,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,Z7303,Z3394,Z3394⟩⟩,⟨⟨(R Z722 u94 94),Z4798,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1901 102),Z5707,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),Z6851,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7604,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,Z7839,(R u1 Z38 1)⟩,⟨(R u30 Z1085 30),(R Z5128 u100 100),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2217,(R Z6056 u92 92),Z2217,Z2217⟩,⟨Z3082,(R Z7056 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u102 Z292 102),(R Z4366 u87 87),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1343,(R Z5381 u100 100),Z1343,Z1343⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6476 u92 92),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3249 127),(R Z7218 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4588 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),Z5540,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2668,(R (R Z6752 u82 82) u92 92),Z2668,Z2668⟩,⟨Z3491,(R Z7339 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),Z4827,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5761 u100 100) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6884 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3756,(R Z7651 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1224 88),(R Z5151 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2250,Z6148,Z2250,Z2250⟩,⟨Z3114,(R Z7115 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4420,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),(R Z5420 u87 87),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7251 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4670 u106 106),Z618,Z618⟩,⟨(R Z1737 u38 38),Z5574,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),Z6778,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,Z7391,Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4866 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2010 104),(R Z5821 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),(R Z6920 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3814,(R Z7678 u92 92),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4268,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1282,(R Z5316 u87 87),Z1282,Z1282⟩,⟨Z2327,(R Z6216 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z7161,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4476 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1501 30),(R (R Z5472 u87 87) u100 100),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2548 49),Z6672,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z7281 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u30 Z688 30),Z4754,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1826,(R Z5633 u106 106),Z1826,Z1826⟩,⟨Z2788,(R Z6821 u92 92),Z2788,Z2788⟩,⟨Z3639,Z7477,Z3639,Z3639⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5078 u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2134 u106 106),Z5872,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,(R Z6977 u92 92),Z2989,Z2989⟩,⟨Z3860,Z7747,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3994,Z7789,(R u65 Z24 65)⟩,⟨Z1059,(R Z5108 u106 106),Z1059,Z1059⟩,⟨Z2155,Z6008,Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R Z7037 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4324 u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1304,(R Z5366 u106 106),Z1304,Z1304⟩,⟨(R u48 Z2364 48),(R Z6404 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3225 u94 94),(R Z7189 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 Z497 76),Z4534,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u30 Z1524 30),(R Z5525 u106 106),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u113 Z2633 113),Z6730,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7322,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4803 u87 87) u100 100),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5714 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2846 127),Z6855,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,Z7623,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u87 87),Z7844,(R u1 Z42 1)⟩,⟨Z1095,Z5135,Z1095,Z1095⟩,⟨Z2229,Z6084,Z2229,Z2229⟩,⟨Z3091,Z7067,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),Z4374,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z5400 u106 106),Z1382,Z1382⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6488 u92 92),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R Z7224 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4640,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6759 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3510,Z7353,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z755 79),Z4838,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1967 102),(R (R Z5769 u100 100) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u88 Z2900 88),(R Z6902 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3761,(R Z7657 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R Z5156 u100 100),(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨(R u76 Z2278 76),Z6164,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3121 u92 92),Z7129,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u104 Z386 104),Z4428,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1447,(R Z5429 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6596,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7255 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5584,Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6790,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,Z7396,Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5841 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2956 113),Z6929,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3826,(R Z7682 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4276 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5330 u100 100),Z1287,Z1287⟩,⟨Z2339,(R Z6228 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z7165,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4490,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1505 30),(R Z5486 u87 87),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2568 113),Z6688,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z7285 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z693,(R Z4758 u100 100),Z693,Z693⟩,⟨Z1833,Z5655,Z1833,Z1833⟩,⟨Z2794,(R Z6826 u92 92),Z2794,Z2794⟩,⟨Z3649,Z7485,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z973 20),Z5083,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2139,Z5956,Z2139,Z2139⟩,⟨Z2995,Z6992,Z2995,Z2995⟩,⟨Z3866,Z7757,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,Z7794,(R u65 Z28 65)⟩,⟨(R Z1072 u87 87),Z5113,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z7043 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4340 u87 87),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1308,Z5371,Z1308,Z1308⟩,⟨(R u102 Z2383 102),Z6440,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u94 94),(R Z7194 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z525 15),Z4548,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5530,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6738,Z2645,Z2645⟩,⟨Z3452,Z7328,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),Z4815,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1955 102),Z5731,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2880 u40 40),Z6873,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3718,Z7631,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4140,Z7849,(R u65 Z62 65)⟩,⟨Z1112,Z5140,Z1112,Z1112⟩,⟨Z2237,(R Z6104 u82 82),Z2237,Z2237⟩,⟨Z3096,Z7098,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z331 79),(R Z4384 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1392 u92 92),Z5406,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),Z6548,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4650 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5563,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6763 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3536,Z7360,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4851,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,(R Z5777 u100 100),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6908 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3765,(R Z7663 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1259,(R Z5175 u106 106),Z1259,Z1259⟩,⟨Z2303,(R Z6176 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7135,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4452,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,(R Z5435 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z6616,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7262 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1812 u100 100),Z5600,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2768,Z6809,Z2768,Z2768⟩,⟨Z3617,(R Z7432 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4901,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2089,(R Z5850 u106 106),Z2089,Z2089⟩,⟨Z2968,Z6937,Z2968,Z2968⟩,⟨Z3830,(R Z7686 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4292,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,Z5338,Z1292,Z1292⟩,⟨Z2344,Z6256,Z2344,Z2344⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1509 30),(R Z5501 u87 87),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2573 113),Z6704,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z7289 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z708,Z4766,Z708,Z708⟩,⟨(R Z1844 u40 40),Z5661,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u102 Z2799 102),Z6840,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3663,(R Z7572 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z980 20),(R Z5088 u87 87),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2143,Z5966,Z2143,Z2143⟩,⟨Z3009,Z7004,Z3009,Z3009⟩,⟨Z3875,Z7761,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27780 ok27780)
