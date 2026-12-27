import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 882796790993616934) (lf 57349)) (node (lf 270353) (lf 6641530507245635469328) (lf 270353) (lf 270353)) (node (lf 99740291233317385788735498) (lf 95663149383726) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 122606687453222) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3228021) (lf 990902975944425546) (lf 2885787659)) (node (lf 1433647) (lf 94563100622872) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 100061195894838) (lf 5704933445) (lf 5704933445)) (node (lf 136905641205941) (lf 666607515668217864) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715085) (lf 819744752848519196) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1080981565829988376) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 9298122896727891165262) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 7748461250260765179916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 117658683621452) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 1134992876326518812) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 1004396185324437524) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3490127) (lf 909828284765143096) (lf 1204359)) (node (lf 6912598055) (lf 810727102864588816) (lf 6912598055) (lf 6912598055)) (node (lf 51132458639373) (lf 8855446057362144362542) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 909834883244310596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174653585) (lf 1135002771930857496) (lf 16174653585) (lf 16174653585)) (node (lf 51132995510293) (lf 1116994970222952506) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 8117333079141820743688) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 94563100622883) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995575837) (lf 1117015860944044116) (lf 51132995575837) (lf 51132995575837)) (node (lf 140754468896988) (lf 909804097791148044) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 51131384569869) (lf 1135020368882270286) (lf 51131384569869) (lf 51131384569869)) (node (lf 175930450870328) (lf 7600869300864496861228) (lf 175930450870328) (lf 175930450870328)) (node (lf 7047274535) (lf 12819152934) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 108863597101106) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 162734700691494) (lf 7896134284241535614992) (lf 162734700691494) (lf 162734700691494)) (node (lf 1843407) (lf 9297996781644673400884) (lf 1843407) (lf 1843407)) (node (lf 7852679251) (lf 108858899685446) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 107212048072720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816485367955) (lf 1008906378532012056) (lf 102816485367955) (lf 102816485367955)) (node (lf 5839167513) (lf 981897974504865868) (lf 5839167513) (lf 5839167513)) (node (lf 136905775456441) (lf 945830695786921992) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83418980840616371656237060) (lf 95668451049518) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 9150395794262824747036) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 9298240000213807661152) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 9932996628) (lf 2056415) (lf 2056415))) (node (node (lf 990878240020267148) (lf 1117010366271782998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 1080958476085723180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161895) (lf 13289119814) (lf 7584161895) (lf 7584161895)) (node (lf 3162411) (lf 13288128572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 127550597431356) (lf 11208351879)) (node (lf 129204361715851) (lf 810733698323546136) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 1080962874132299828) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 120953527591004) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 13086851096) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 131948912148504) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 1135026961187029068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 115458116829196) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 107214598209590) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446215706) (lf 963856087936237596) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942183) (lf 1004423672310235144) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 8117450179329202356244) (lf 1056881) (lf 1056881))) (node (node (lf 1269903) (lf 702640708586242064) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150548925446248644652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 884831) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 127556905664586) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 828760191998033970) (lf 548869)) (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 1116988373153185838) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 97863783407666) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3252619) (lf 1098999263142969436) (lf 10403029131)) (node (lf 11745452199) (lf 1008900880973791256) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045651) (lf 927841584434233398) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863540) (lf 97865662087176) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1204243) (lf 107212853379100) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 1117012562409111576) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605909) (lf 9150593980134220103758) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 882782497342455820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 131952334995532) (lf 12550643867) (lf 12550643867)) (node (lf 4094074925) (lf 8265123215508996046876) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 882786897200971796) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 127554489745446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3277139) (lf 101162318004280) (lf 1335435)) (node (lf 127005338427527) (lf 8855247882485865283600) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285601103884) (lf 819754093328646196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132323242088) (lf 990899676537126980) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953073684624) (lf 927840484519739416) (lf 131953073684624) (lf 131953073684624)) (node (lf 5839151175) (lf 1008908577555513402) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 94568939421740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 6641611578635998052380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105180088500219139439820828) (lf 1135043453861691476) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007727) (lf 990868891083964428) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 123156241842260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 8855247897879028072492) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 14966669354) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 127555295051826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 1098979471933669432) (lf 13221601413)) (node (lf 32438747504683) (lf 1008885487811330064) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174932113) (lf 1008905279020564532) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907479523460) (lf 1080953530431176720) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 102259682131992) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967253) (lf 1135020364117164108) (lf 8120967253) (lf 8120967253)) (node (lf 141303956185273) (lf 7231790286609372577804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 1080959579020197934) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639513) (lf 819740899725983772) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 12818907144) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 801722101559345172) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 7896134299634698403884) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 13556768842) (lf 16175145191) (lf 16175145191)) (node (lf 3375405) (lf 15570108476) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 8117477227315245695044) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 927827290380009496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 8265123228703135580212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300533) (lf 5460866824533992112136) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7600842263877932630150) (lf 117660831105048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 963883575726948376) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 1117024657037197388) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 134149814779916) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797333) (lf 102265520750650) (lf 2214797333) (lf 2214797333)) (node (lf 138001260044443) (lf 1116978477548535836) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 12818939916) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 8117477200926966628372) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 819734300642705424) (lf 1564823) (lf 1564823)) (node (lf 1908933) (lf 9150593961442522431532) (lf 1908933) (lf 1908933)) (node (lf 15772246187) (lf 16376389748) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 134154512400466) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 7748542335944778924082) (lf 286739)) (node (lf 352291) (lf 774698305845559312) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 9298086850338686091310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 909828286174543928) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 810743593928343576) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 1135007169977679926) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 1008895937198424092) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 1117024657037197336) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 7453367388276404027404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 113260637093966) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 9298167905236374257692) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 11408998442) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 8117450199120411656248) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8264979093723850162192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 9297978767246163886132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 122608700719172) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 1008905279020367896) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 9150566947541339553850) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034805) (lf 990866690986704904) (lf 8658034805) (lf 8658034805))) (node (node (lf 46731190542357) (lf 1008913530458210348) (lf 46731190542357) (lf 46731190542357)) (node (lf 466999) (lf 6862999529118679597084) (lf 466999) (lf 466999)) (node (lf 139103322218653) (lf 9298167937122211463254) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889000144529899614) (lf 93468420816916) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 88521223348365) (lf 136352529055828) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 837764093791649836) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 12348809272) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 107759387836476) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 8265105194513416765456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079569) (lf 927840484922605620) (lf 16175079569) (lf 16175079569)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 94568939094040) (lf 3154255887) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 1008908577555300376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956272724) (lf 131948912214092) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1121531563521933496) (lf 666609717912698892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 98966516703364) (lf 1008905279020367907) (lf 98966516703364) (lf 98966516703364)) (node (lf 136351858475188) (lf 837755298235498524) (lf 136351858475188) (lf 136351858475188)) (node (lf 8657838173) (lf 860288693024784392) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 8117396136133673811988) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 1135026965952036954) (lf 778255) (lf 778255)) (node (lf 12027736546106338197510) (lf 9298086849239174463532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 14966997074) (lf 16712016101) (lf 16712016101)) (node (lf 3506479) (lf 115461874925636) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1140924421) (lf 3441009) (lf 945863681135755332) (lf 1140924421)) (node (lf 59927477723179) (lf 1008892084880637976) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953375891) (lf 9298167918430513791028) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 6789032397843495747592) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784716) (lf 131954482479128) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322573461) (lf 117653516222488) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407790235) (lf 981897974504915022) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 7453232280287582666764) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214797321) (lf 1008908582051905594) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998013082) (lf 8265069172313467502620) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 1004410478438940684) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 990873289130475540) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1318945) (lf 79170474541072) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 810743595539005486) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 882796792805621798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 15570141288) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 8560235103986494619698) (lf 1204357)) (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 1116988373153251374) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 1044940129259290680) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 95663149137944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 927843783054819386) (lf 7852433477) (lf 7852433477)) (node (lf 16712130803) (lf 127552476479496) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 783720904101576748) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 6862963500321660567580) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 1080983764853276756) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946164) (lf 882782500026875916) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1286173) (lf 1080977171206242382) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 783720898799976492) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 1004423673115541524) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 11409391658) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8117477220718175928376) (lf 4630585349)) (node (lf 7046897703) (lf 1008885487811264528) (lf 7046897703) (lf 7046897703)) (node (lf 16040714439) (lf 7896044232040197341236) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 945864779774967878) (lf 17248952553) (lf 17248952553))) (node (node (lf 95117487743109) (lf 837759150552727568) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 837769590141796376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 9298239979323086733370) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 8117477194329896861704) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980732527781374738436) (lf 810743601377476654) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466997) (lf 7896017197248293535772) (lf 466997) (lf 466997)) (node (lf 1135030266232520860) (lf 8855446081551400173658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 107762072190996) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 981902379597906006) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 927836086473424940) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1826876) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 1098993765584617532) (lf 9597689991)) (node (lf 102815948431499) (lf 9150593946049359642640) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026200147) (lf 9298086853637220974644) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 115455969452114) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 100066497314840) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 5637767192) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1008923970718318668) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 9395732492) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1116999922052169780) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 909801897895477256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056893) (lf 945837291111677972) (lf 1056893) (lf 1056893))) (node (node (lf 1319055) (lf 1135030262339436640) (lf 1319055) (lf 1319055)) (node (lf 15503909063) (lf 1116987273641623596) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 15570821224) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 134153572876356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9731907719) (lf 3539313) (lf 1044942872938086468) (lf 9731907719)) (node (lf 1351139264859291660) (lf 783720896249823256) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1089988771729391762) (lf 837769591349788726) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 8117197971152999383048) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187983) (lf 138551552344088) (lf 1187983) (lf 1187983)) (node (lf 1098979476296319124) (lf 136347495596056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 1135020364117213262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 801717703512834060) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 113260637044812) (lf 1946378259) (lf 1946378259)) (node (lf 4094124061) (lf 981870486714220572) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 12819005460) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 97867675353126) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 1080943082922508304) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 9150395804158429397038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016382146554406048989228) (lf 945847187588923430) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195205) (lf 7453250308979743342630) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 990883183661121574) (lf 90117)) (node (lf 6509830161) (lf 6862891436130552741904) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 963865983540887598) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 1099000915765919782) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 3277173) (lf 1098989367538319434) (lf 5033271307)) (node (lf 61026049810471) (lf 927836086473162776) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 1008906378532192310) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461493) (lf 8117233999950018412552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187981) (lf 837759151358033948) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 1117010363385823256) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 8265123242996786741326) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 117660831105100) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 8043744272225569259548) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 801722103908155412) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 111061815083046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3539279) (lf 945857082320977976) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 7600869285471334072336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 9150593962542034059310) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 1004413780731969604) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 11678351504) (lf 819754091852234776) (lf 11678351504) (lf 11678351504)) (node (lf 64327672045589) (lf 1135009369000869946) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 8117369107938839773192) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 94568939356204) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8855211860285916020764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 1135030259721961556) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 9002920912068589207564) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 117660831105108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441222253529727008) (lf 810742496564248620) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7449927751) (lf 11140849702) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 111062620389426) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 990893080339775544) (lf 10000343173)) (node (lf 1333122668064718856) (lf 8265069165716397735952) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1974479) (lf 927840484519936052) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 774698310208405636) (lf 963877532305375248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1080963973643681816) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120967255) (lf 1008919572671742028) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 1044909887589253128) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516339626131) (lf 107214061338670) (lf 99516339626131) (lf 99516339626131)) (node (lf 466969) (lf 9297969746852769595420) (lf 466969) (lf 466969)) (node (lf 778327) (lf 9298276029010826690656) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 134150351650836) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489035404) (lf 1117010368419266646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115943859833552900) (lf 1116987273641558060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121098345) (lf 13288333382) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 13556596796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1099005860212703292) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 819740897712504856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63228026183699) (lf 1116991671688134708) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 122610311331932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 113262784528408) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 136347495530520) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 1080987063388209228) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 120955675049996) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 981884785264377910) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 981870486714155036) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1044909887320743944) (lf 942187) (lf 942187)) (node (lf 1056865) (lf 882786898073387028) (lf 1056865) (lf 1056865))) (node (node (lf 1564827) (lf 774698303697911824) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 9298122878036193493036) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 1826924) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 13556875338) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 9002839868166017318962) (lf 90119)) (node (lf 123156108116112) (lf 9150287701274697891856) (lf 123156108116112) (lf 123156108116112)) (node (lf 981897982089117834) (lf 927837186387722286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927727) (lf 1099000916571226162) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 3449251) (lf 1099005860212736104) (lf 11476770955)) (node (lf 11745452175) (lf 1080958476085461016) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 963870381587464246) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 101164197019656) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1080987063388209176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398294557) (lf 9298167932724164952142) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 909804095509331980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 136350381572172) (lf 14698127515) (lf 14698127515)) (node (lf 4094074909) (lf 9298140883638609985564) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 1004410478975811604) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 11140956198) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3293523) (lf 1098979471933276216) (lf 1597579)) (node (lf 127005875298439) (lf 9150395787665754980368) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 819754093865517108) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1004423676336767044) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81000834017453136398098442) (lf 102265520676922) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16107552912) (lf 98961684070424) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1080966172667183162) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 7453313342881852227592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 783712102170083356) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8265123247394833252438) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 1044912086612508684) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 123158389325908) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 9150395803058917769260) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 12819251250) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 134152364916786) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 909834881834975292) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 1080943082922999824) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1974497) (lf 1080962874132234292) (lf 1974497) (lf 1974497)) (node (lf 111830139851395719213236274) (lf 1004423676739420234) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 102260219002904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510256153) (lf 117653516222540) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315284712) (lf 7453151215494289850380) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 98966516703378) (lf 1116988376039227438) (lf 98966516703378) (lf 98966516703378)) (node (lf 136901614297269) (lf 9150404801462079504412) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 9127583752) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 828743699323617300) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 1080983770423492698) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 8043708252224643252268) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016103) (lf 14966931530) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 884796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 909834884116725828) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 85767544340504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 9150566944242804670516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 76974940848136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 119859854393368) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136852) (lf 1008919572671741976) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 1135039055815114828) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 6789149493632830849036) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 927843788759089210) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1134992876326453276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 909808495837659156) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 837748699420622864) (lf 1826967) (lf 1826967)) (node (lf 1613961) (lf 9298167914032467279916) (lf 1613961) (lf 1613961)) (node (lf 1126030764498567338) (lf 1004396186532397094) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408193) (lf 127558113624156) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 8560199075189475590194) (lf 77978150488493595035746308)) (node (lf 417827) (lf 774698306382430224) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 963865983540953134) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 945857083193573432) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 16040452239) (lf 819750793317302296) (lf 16040452239) (lf 16040452239)) (node (lf 6241820741) (lf 9150593966940080570422) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 111059801817096) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1135039055815114776) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767885) (lf 1117010363385823316) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245789) (lf 7748515293456293724172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 113262784577614) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 9150666010240467468316) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 107763548586026) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3277145) (lf 882806689282687032) (lf 1089541)) (node (lf 1035927981061849222) (lf 9297996761853464100880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 837768491838160948) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1099000917779185732) (lf 16175194345) (lf 16175194345))) (node (node (lf 95117487743115) (lf 783715955024183312) (lf 95117487743115) (lf 95117487743115)) (node (lf 63225878437907) (lf 1080962874132037656) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 8855446063959214129210) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 74774038937608) (lf 8121131113) (lf 8121131113))) (node (node (lf 46732801155093) (lf 1080958479508570156) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 810733699934355484) (lf 3825655833) (lf 3825655833)) (node (lf 138553499295962) (lf 9150666042126304673878) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105595) (lf 97866467393556) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 138549404860500) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 837764094328520748) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 14966784056) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 111063023042616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 1098986069003108412) (lf 4764803079)) (node (lf 102816082665643) (lf 9150548910053085855760) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429406352) (lf 8265069185507607035956) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 990907373118521426) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 107213926793240) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1116994970222805016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054145634328) (lf 136347495596108) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153058410315186360) (lf 91268860657676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 7896044218846057807900) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695200) (lf 828737104602660872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 828743702544842772) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551960966120767406094) (lf 1080987066810892384) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12027736550504384708614) (lf 963864884029325356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 14765514844) (lf 16712081641) (lf 16712081641)) (node (lf 3162419) (lf 120959433146436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1677795333) (lf 3457393) (lf 9002956971651933814852) (lf 1677795333)) (node (lf 59926403964941) (lf 1080949679992307736) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 9150666023434607001652) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 630578718649188360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784712) (lf 136350381572120) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025301) (lf 119852807913496) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 1008919572671791182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 8560036924712169029644) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410057) (lf 1080966176089964602) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 9150512887853136592924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004418175020449804) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 9003001981259928535060) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 7600869301964008489006) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 1004410480183771174) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 134155988795496) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8560280139982768406578) (lf 1335429)) (node (lf 1368103) (lf 783705505637187600) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 1135002771931168814) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 122609640030268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 11745468561) (lf 963865983540641816) (lf 11745468561) (lf 11745468561)) (node (lf 5704818709) (lf 102260219150394) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 9127690248) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 774704902915325980) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 1117012562409111636) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975708) (lf 9002893890470824935436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 1080977173353726030) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 6715425585324827770924) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 1044916484390510612) (lf 134155989721284) (lf 134155989721284)) (node (lf 3277077) (lf 101167015591986) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 909828287046959160) (lf 1409392645)) (node (lf 7046750217) (lf 1116971880478769168) (lf 7046750217) (lf 7046750217)) (node (lf 13893165199) (lf 8264979113515059462196) (lf 13893165199) (lf 13893165199)) (node (lf 1974505) (lf 990900776048754758) (lf 1974505) (lf 1974505))) (node (node (lf 95118293082253) (lf 89619861962768) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619602099) (lf 100060658843672) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 9298276008120105762874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 8560199052099731406856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371656237074) (lf 819750800632234030) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825639449) (lf 8043591149838238384156) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944732) (lf 9150593986731289870426) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 111060607123476) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 1008923975214694486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565911115702338) (lf 94563637755948) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 13154902084) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 12348915768) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 1044956066809086012) (lf 10134560903)) (node (lf 129205167038635) (lf 9298167898639304491024) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033483997203) (lf 963869282075836468) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 102265520603160) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 117653516156952) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1080981565829988428) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 107761535320076) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 1135006073083625524) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 945830694914506760) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 1098959680723976212) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1117024662070427760) (lf 1564833) (lf 1564833)) (node (lf 14430036103) (lf 1135001672419541036) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 15570108511) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79174032212100) (lf 3424627) (lf 1098986069003436100) (lf 79174032212100)) (node (lf 11068532865973856059404) (lf 810742494416699416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089990970752647314) (lf 837769591886659638) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 8559919828922833928200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 774708756574732316) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296319124) (lf 138546787287064) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 8043744299713359953998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 828739301277106188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378251) (lf 5637767203) (lf 1946378251) (lf 1946378251)) (node (lf 8389107771) (lf 1008892084881096732) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 9932890132) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 101166210285606) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 1116971880478343184) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 9150404811357684154414) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630434348) (lf 1004418176765280294) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3227973) (lf 7453286337776762372134) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7453376411968333201450) (lf 155653)) (node (lf 794657) (lf 702640711807500304) (lf 794657) (lf 794657)) (node (lf 120410416439435) (lf 1008901980485681198) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 882798991828877354) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3309941) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 1360147563759878158) (lf 94563637493784) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5704933397) (lf 1080963973643862070) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982863588) (lf 91268592222216) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187977) (lf 89620667269148) (lf 1187977) (lf 1187977)) (node (lf 65424767508519) (lf 1135024762163740696) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 9298140911126400680014) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 119857706909772) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 828743701672427540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 115459861659686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3162451) (lf 990893079265771576) (lf 1597575)) (node (lf 100617059360903) (lf 810727103401459728) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468941) (lf 9298167915131978907694) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 945863680263340100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 16107552940) (lf 837768490630152216) (lf 16107552940) (lf 16107552940)) (node (lf 64327135043605) (lf 9298086856935755857978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 801715507710803976) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 94563100811308) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9150359765465805717532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 1117024657037197396) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 945832894810177548) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 119857706909780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 175930450870304) (lf 7896017206044386557996) (lf 175930450870304) (lf 175930450870304)) (node (lf 7449927719) (lf 14966636582) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 115460666966066) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 9003002001051137835064) (lf 13221568645)) (node (lf 162734700691464) (lf 963849490866536464) (lf 162734700691464) (lf 162734700691464)) (node (lf 1695889) (lf 98961684267060) (lf 1695889) (lf 1695889)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907479523466) (lf 981874338628845584) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272537) (lf 1080977167783411788) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283577) (lf 81373255860236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626117) (lf 981880387217866798) (lf 99516339626117) (lf 99516339626117)) (node (lf 991289) (lf 6863008536317934354460) (lf 991289) (lf 991289)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 7453250299084138692628) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 1135024766928781398) (lf 270363) (lf 270363)) (node (lf 15369543813) (lf 1135001672419475500) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 14966898758) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 14093533244) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 7453376426261984362564) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 837755296490422296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 1135006070466052148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 1099000919389798492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 13086916632) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 138546787221528) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 1117015860944044108) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 127552744914956) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 1008906383028650038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 1008892084881031196) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 74774039224328) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 9002893894868871446548) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 783705503086870544) (lf 1826971) (lf 1826971)) (node (lf 1908935) (lf 8265123224305089069100) (lf 1908935) (lf 1908935)) (node (lf 16846250187) (lf 16376127604) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 127557442535506) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 1098976173398392882) (lf 155655)) (node (lf 1335331) (lf 9297861653864642740240) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 8265069182209072152622) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 101161445589048) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 1116987273641295896) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 1008906378532257846) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 9127297032) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 981902372551442516) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 990868890009960460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 136352529055820) (lf 12550627475) (lf 12550627475)) (node (lf 8389107765) (lf 8855446047466539712540) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 891794096455729172) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 134151559610406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7453367412465659838520) (lf 1335443)) (node (lf 819750800901554310) (lf 9297969740255699828752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339946054) (lf 8264961099116549947444) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723052) (lf 1044942872669577284) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 81000834017453136196747268) (lf 107212047581200) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107536528) (lf 963869282075574296) (lf 16107536528) (lf 16107536528)) (node (lf 118211661586583) (lf 1135009369000935482) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 8117396129536604045320) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 981879287706239020) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 783712102706954268) (lf 3825655861) (lf 3825655861)) (node (lf 123709890977949) (lf 8855446079352376918102) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 1098955282677858316) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 131952334995540) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 14966734898) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 12348522552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3514795) (lf 945863679390810172) (lf 882786900221427845)) (node (lf 90068884478223274941366282) (lf 1116971880478834704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 1116991671688069172) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 1044946171204460618) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 963872580610506776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120868889) (lf 119852807913548) (lf 8120868889) (lf 8120868889)) (node (lf 9445854497302812360888) (lf 7748299120674179547148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98966046916740) (lf 1135002774548742190) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416630964) (lf 837755297698627612) (lf 12416630964) (lf 12416630964)) (node (lf 1827023) (lf 14966390792) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 7231952420594004721684) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 1117012567442522202) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 8265069181109560524844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 14094426194) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457325) (lf 16375513148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3375473) (lf 9002920942854914785348) (lf 1122313)) (node (lf 1417261) (lf 963856087935844376) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 8855446060660679245876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 6124949611188743929864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9346855575561) (lf 123156241842200) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 1117005965339246616) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 1135043453861691468) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 747674507984289804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677893641) (lf 107214866645050) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078634) (lf 927827290783072284) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 14966423564) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 8117513229723985657876) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 79169937670160) (lf 1564815) (lf 1564815)) (node (lf 1908873) (lf 9298276000423524368428) (lf 1908873) (lf 1908873)) (node (lf 68727060930667) (lf 1004400584578973734) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 14764834908) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 9002920932959310135346) (lf 1106053)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1008901980485746734) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 1004418177973239864) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 95662612267032) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 9298167919530025418806) (lf 7852499029) (lf 7852499029)) (node (lf 7986798647) (lf 115457848393736) (lf 7986798647) (lf 7986798647))) (node (node (lf 82814444134824463330082835) (lf 1116999920441557020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1135043453861691416) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 1135024762163740756) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 8117450174931155845132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 9298239962830412316700) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 1004418175557320724) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 120957688315946) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3293529) (lf 9002893914660080746552) (lf 872488965)) (node (lf 8486322024707295297670) (lf 79170474967056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 7600896326860307644468) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 909835982755938374) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293049483) (lf 810737552788455440) (lf 95118293049483) (lf 95118293049483)) (node (lf 92484965266054652776169490) (lf 1116991671687872536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999917328870719638) (lf 9150593969139103825978) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 7453367386077380771848) (lf 8121131065) (lf 8121131065))) (node (node (lf 29139004465157) (lf 1116987276527599660) (lf 29139004465157) (lf 29139004465157)) (node (lf 8120639543) (lf 7600869292068403839004) (lf 8120639543) (lf 8120639543)) (node (lf 123160135155868) (lf 9298239994716249522262) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 101165002326036) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 138551552344148) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1564732) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 115461069619256) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 990902974870536252) (lf 4764852231)) (node (lf 96218878664843) (lf 8265123208911926280208) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 95668450738200) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 1135009369000722456) (lf 1482805) (lf 1482805)) (node (lf 1549304248285167640) (lf 138546787287116) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153058410180968632) (lf 93467883945996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691192343) (lf 1008905279020490804) (lf 3691192343) (lf 3691192343)) (node (lf 16644513974) (lf 8264979100320919928860) (lf 16644513974) (lf 16644513974)) (node (lf 17248821469) (lf 882780300131205128) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1117015863829921888) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 1008900880974118956) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664621465828) (lf 14764728412) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227955) (lf 127556503011396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1677860873) (lf 3482023) (lf 990899677409542212) (lf 1677860873)) (node (lf 59927477723149) (lf 1116978477548142616) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970954113218) (lf 9298239976024551850036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187076642734132) (lf 7231754255613330292744) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971768328) (lf 136352529055768) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101167217918100) (lf 123151745450008) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191345281055680184474) (lf 1080977167783460942) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 747674511205515276) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 9298086840443081441308) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 1004423672578670604) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1098959680724369428) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 981863889643962384) (lf 2214830097) (lf 2214830097)) (node (lf 43435877294091) (lf 810743596075876398) (lf 43435877294091) (lf 43435877294091)) (node (lf 68726792233005) (lf 909818390569893926) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 16375513196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 9003001997752602951730) (lf 1597573)) (node (lf 3691372583) (lf 6715425569931664982032) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710733) (lf 8265105211006091182126) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 120952655151164) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174669997) (lf 1008901980485435416) (lf 16174669997) (lf 16174669997)) (node (lf 7852433429) (lf 1008908577555447866) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 134149546344456) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 7600833263271384809500) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057693) (lf 1135026961187029076) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946140) (lf 7748542315054057996300) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 51129237020685) (lf 1117005970372755534) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 6862999537914772619308) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 11945869362) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 8117513249515194957880) (lf 4630618117)) (node (lf 7046897673) (lf 1134986279256686608) (lf 7046897673) (lf 7046897673)) (node (lf 16040714383) (lf 8855274923874838855732) (lf 16040714383) (lf 16040714383)) (node (lf 2105585) (lf 1004423676470984774) (lf 2105585) (lf 2105585))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617462112403) (lf 100061195714584) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510272597) (lf 113255335444556) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554793) (lf 909801898767892488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980840614172431630340) (lf 837765199141748782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 8264952078723155656732) (lf 8120639541) (lf 8120639541)) (node (lf 138553499295900) (lf 9298167939321234718810) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056439) (lf 115458653700116) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 1008923977362178134) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868503918561476612) (lf 963864884029259820) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 134152767569976) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 120953527566396) (lf 11208302727)) (node (lf 129204227498123) (lf 774704900767711256) (lf 129204227498123) (lf 129204227498123)) (node (lf 63227623530515) (lf 981883680853753908) (lf 63227623530515) (lf 63227623530515)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 107214866432024) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 119852807847960) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961290) (lf 1117010363385823308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 108861046964236) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 927827290380402716) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 1004418174752014344) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 7453367392674450538516) (lf 1056889) (lf 1056889))) (node (node (lf 1826977) (lf 1135039058432458864) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 8265105209906579554348) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 15571083368) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 13288439878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 909835983628353606) (lf 1006739467)) (node (lf 11611234445) (lf 819749693805658136) (lf 11611234445) (lf 11611234445)) (node (lf 8929206034056095482002) (lf 9150422830154240180278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 630578721870413832) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940489) (lf 783715955829489692) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 981902372551442456) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810525) (lf 8265105228598277226574) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 7231952416195958210572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 10939433036) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 1080949679992766492) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 14966489108) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 11140562982) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 1134986279256260624) (lf 270361) (lf 270361)) (node (lf 99740291179273090748661770) (lf 837765193840148526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824868412175078228012) (lf 990883183862710310) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260741) (lf 828753594928267302) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 7748542331546732412970) (lf 286725)) (node (lf 10805813393) (lf 702640712344371216) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 1080959575597350958) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 882803389875388466) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3342709) (lf 1098993765584830546) (lf 9597722763)) (node (lf 1360147563759845390) (lf 963864884028997656) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 51132995625029) (lf 1116992771199696950) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513076) (lf 93467615510536) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1319057) (lf 89620667334684) (lf 1319057) (lf 1319057)) (node (lf 11437512781245968695318) (lf 1008926169741606936) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398294605) (lf 8855446074954330406990) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 828739304498331660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 123156241842252) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 122605479100436) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 120957419880486) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1044936275599523896) (lf 1204363)) (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153036) (lf 6863008549512073887796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 1004418178778546244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953073684624) (lf 98961147199512) (lf 131953073684624) (lf 131953073684624)) (node (lf 1761367) (lf 963872580610719802) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 828737102253850632) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 927836092177694764) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105181121531399715726983244) (lf 1135039055815114836) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 9002956940865608237068) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175930450837536) (lf 8264952087519248678956) (lf 175930450837536) (lf 175930450837536)) (node (lf 7986798663) (lf 12819185706) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 120958225186866) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 1044936275868319800) (lf 10000375941)) (node (lf 1400875) (lf 981863889644453904) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 981883680853688372) (lf 16175079631) (lf 16175079631)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907278172292) (lf 1008895936393117712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213631667) (lf 1135007169977434136) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885273) (lf 1117005965339246668) (lf 8120885273) (lf 8120885273)) (node (lf 136905641238713) (lf 6789068428839538032652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810733704834072708) (lf 1008901984982138926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639513) (lf 819740899189112860) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 666607518017028104) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 6789203541226405904404) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 1008926174237950042) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 927836086876094508) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 13557555274) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 14764703804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 7748542345840383574084) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 85767007469592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 8265105214304626065460) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 127550597431391) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 117658683621400) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 113255335444504) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 1135030259721961548) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 9396125708) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910037) (lf 1135007172595253302) (lf 1677910037) (lf 1677910037)) (node (lf 138001260109979) (lf 1080949679992700956) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1099000913752653832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 7748542319452104507412) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 810727101253746704) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 8855446056262632734764) (lf 1630345) (lf 1630345)) (node (lf 16846250155) (lf 16375513183) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 14093746258) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8560181060790966075442) (lf 155659)) (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 9150512897748741242926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 882806688410271800) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 1135001672419213336) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1116992771199762486) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748852) (lf 107761266884616) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570207763) (lf 1008892084880695324) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1135030259721961496) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 1008923970718318676) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852565098911132447113276) (lf 76973062193164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 138549404860492) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 9150593952646429409308) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 909808494965243924) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 101166478721066) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3178841) (lf 7748515317645549535288) (lf 1597587)) (node (lf 1035927981531652258) (lf 837748701165731856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 9150404814656219037748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 107759388057668) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017453136398098436) (lf 734172510832263184) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 981883680853491736) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 8265105217603160948794) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147497) (lf 828737105475076104) (lf 8121147497) (lf 8121147497))) (node (node (lf 29139004497941) (lf 1008900885470511148) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 6715425576528734748700) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766813) (lf 9150593984532266614870) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 91269397528596) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 131954482479188) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 12819300408) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 107764488110136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3539297) (lf 990899676335603772) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1134986279256752144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1974417) (lf 1135006070465986612) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 111057922941002) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 107212852920344) (lf 1140973575) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 981886979388424216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967193) (lf 123151745450060) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284664) (lf 8117234002149041668108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733704834072708) (lf 837768497676632116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 7600896313666168111132) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843297) (lf 1004393985495842824) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 7748461254658811691028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 1135026963804553306) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 9150512896649229615148) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 14093639762) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 111063828348996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1677795335) (lf 3408241) (lf 8117513256112264724548) (lf 1677795335)) (node (lf 33538124898317) (lf 981870486713761816) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 9150593965840568942644) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 6567671468958578475016) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224988445433233416) (lf 123158389325848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025331) (lf 1135020364117164056) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 963883575726997582) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825410069) (lf 981886984287633466) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 7896134290838605381660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 1004393985764278284) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 945837292856688660) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 927820693310210064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556637982856) (lf 6862999539014284247086) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930637) (lf 122606687060006) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 134155183489116) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8117513246216660074546) (lf 1138821)) (node (lf 1400995) (lf 9150359758868735950864) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1080959575597416494) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 990893079467360312) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 927837185984806936) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 9150666024534118629430) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 6641602571436743295004) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555767837) (lf 1008926169741606996) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 8560172032700990390284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 9298275991627431346204) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 990873288258060308) (lf 15638241477) (lf 15638241477)) (node (lf 3522835) (lf 127554758180906) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 891813888537444408) (lf 1409359877)) (node (lf 3825524745) (lf 963849490866470928) (lf 3825524745) (lf 3825524745)) (node (lf 13893197967) (lf 837768492375031860) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 1004413780866187334) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 1135006070465789976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 9298167921729048674362) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 882780301003620360) (lf 8658034793) (lf 8658034793))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 810733700471226396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 9298276023513268551766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 9932603412) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 981902377450422358) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 9297996777246626889772) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 778300) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 120958627840056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 111057922768956) (lf 4765048839)) (node (lf 129204361732267) (lf 8855446040869469945872) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 9150512901047276126260) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 98966985670680) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 113254932774936) (lf 33538930286643) (lf 33538930286643)) (node (lf 1549304248956256280) (lf 981902372551442508) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056315) (lf 101164465455116) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1116991674574110772) (lf 5838675991) (lf 5838675991)) (node (lf 16644513972) (lf 8855274910680699322396) (lf 16644513972) (lf 16644513972)) (node (lf 15101304993) (lf 891787499385962504) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 882786895388966932) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 1117015865977405536) (lf 1319063) (lf 1319063)) (node (lf 13893165191) (lf 1080958476085788716) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 14967079004) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 13154222148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9739988966106397196292) (lf 3506545) (lf 9003002007648207601732) (lf 9739988966106397196292)) (node (lf 1351139265865949226) (lf 1134992876326060056) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 981902380672499858) (lf 9298276004821570879540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 7453115184498247565320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 138549404860440) (lf 9731956877) (lf 9731956877)) (node (lf 134152768102578) (lf 131948912214040) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675162) (lf 1117005965339295822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 765688906493804556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 963856087936303132) (lf 4094124077) (lf 4094124077)) (node (lf 1892547) (lf 122604942622732) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 93469628776486) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 1008885487810838544) (lf 270365) (lf 270365)) (node (lf 58829979639883) (lf 8264952088618760306734) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630956) (lf 1004413778718703654) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178821) (lf 765703200144965670) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 882806686598266936) (lf 1138823)) (node (lf 3154436103) (lf 6862999522521609830416) (lf 3154436103) (lf 3154436103)) (node (lf 59929625468997) (lf 9150548926545760272430) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 7248535612) (lf 16040714415) (lf 16040714415))) (node (node (lf 42332338626571) (lf 3359103) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174669969) (lf 1116988373152940056) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 1080966172667117626) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7453250292487068925960) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 837764099630121004) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 774704903452196892) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556749) (lf 1080987063388209236) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105000128732) (lf 8117477196528920117260) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 51131384569877) (lf 1135020366734786638) (lf 51131384569877) (lf 51131384569877)) (node (lf 175925887434784) (lf 810742496027377708) (lf 175925887434784) (lf 175925887434784)) (node (lf 7047274567) (lf 1099000914557960212) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 107764085456946) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 945857084065988664) (lf 4630683653)) (node (lf 162731479318536) (lf 927820693713305616) (lf 162731479318536) (lf 162731479318536)) (node (lf 8781650092016033906830) (lf 9150422829054728552500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1044943972181205062) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 89619862028304) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 963870381587218456) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120885333) (lf 963883575726948428) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554745) (lf 8117513223126915891208) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 95668450983982) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 8855247889082935050268) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 127553281785876) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084556) (lf 1080981571400237142) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940561512599404548) (lf 1008900880974053420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 14966882372) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 13153894460) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 1098999263142838332) (lf 13355786375)) (node (lf 129205167055019) (lf 783712100156669976) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 1008905279020630068) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1044956066809110620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 10939367448) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 123151745384472) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 1008926169741606988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 111060070252556) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 100066497495094) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446281242) (lf 85767544733724) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942181) (lf 990866691188293640) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 1269911) (lf 1269911)) (node (lf 127008023044231) (lf 8855401020266358947884) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 1564780) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 120959835799626) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1812045835) (lf 3195253) (lf 945866979670638666) (lf 1812045835)) (node (lf 11611226252) (lf 837764092583575576) (lf 11611226252) (lf 11611226252)) (node (lf 6241820755) (lf 9297996782744185028662) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028021) (lf 81372987424776) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805715085) (lf 810737553593761820) (lf 10805715085) (lf 10805715085)) (node (lf 134152768102548) (lf 1008923970718318616) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332555817045) (lf 9150548944137946316878) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 7453313345080875483148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 13086916684) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 1116978477548601372) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 747678908379611156) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 6346382602065745772560) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 927837185985052718) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623227781164) (lf 1004423674323501094) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293509) (lf 9002839861568947552294) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p36192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf828ebc2190dd61b9416951d581c6037c01843c187520f028e9c483093a12647af51d18dd214bc38d4479876e11e28e7c1f706f247360be81a2a39707e442781a30f571fd43d551c983061b8c22b84dea38f1bac1b651c584be0db28e1c4cd099212fc57f4e838c22183c2c24e7981760702739ce731cf2067c0d08e689cf33a0c0cd8e78a38316c42ea4e739d0239cc0ce8eb0a37f0174021807a9e4710542118f22a37b3d942429072a3771cd439e8716a3730ea401f813d22e20f0223cc65d08f146861a191a0a36f061c05a81b8a36b1d9c38c4479824e11e28d9caf900ea29328d8c5170a4233928d7cad306ee2a328d6c767221e46442c251ab87de10cc1f051a986f22b4a8d3c3b50bd216128d2c04721cf09f487351a3961a01d452c436f87320dba3e3c7e70f8d46861988ac4a33f047423d519da32246528cdc04302924666010807aa32f06441b8519580ba08ca8c9c5490a9611d28c8c5b90b6a1d3a8c7c25306d90ade10982b6a31b0edc08e8478a3171bac1b74ca196d20de4650510f8ece443a8c4c3b708f1437610a85b1045d1f3e86e87cea30f0344143437187320dc28c2c3990dd60dc28c1c189037d45d62f4809704d1088e107805104453ca630e86190b090ef61d483bc9e3f0fbc21c83e09e3309cc8ba4f1582e605b47634f119e223c6478a84151e513c667888f1f08263c62790c58d07813c7e20c8f119e423c7c20f8f108f1343643c450ada15a460c1998347185d460e8568ab5066a2a8a8c0c73d0e661b4a8bfc7550e1545f61cc864f0ca60dca867c3ad0bbe433c8bc50758836105c83a517b807a45da8bcc211010a093a8bbc591078545d621185910bba0ea41088081007a093c3e083c28fff21043ff479d90821e728b9c6390c6a1d3a8b8c8010f3f1f9c3cf50b58b7642d28b7c137034545b63a1873f0e7a089c19481e7053145ae30480d1050945a63aa86dd0bde1434386862d22cf225444b886ea2cb1d5c102916387220e928b0c7590745457e29f875f0aa51c8605d80b50e420184018515d8b1e1c042fe515b8c861274086813d056e1f4c3cc515981921d943a75157876615342a583e0a2ab1b04364874ea2a705b424e813ca2a30a6404880e70819453e042824c8fa7223c3e9514da29a17c42f98ce6a29b2efc2f78beaa2973ebc11b8f7ea2933f5c2c78fd8a28f049c23e514580720efc03b87858f0a1fe28a1c4bd098a2b628a0c039077d44fe1d9806301ce0f8289ec30d216944ee25e84c515f544e6046840aa26f062c0c3840aa243152c85e8031030a07ba88cc75f223244843f4913591421f3a899c8970f4d44c686e881a81931b9c3728584818b031400b80c884630854118512f811a103285ac215216944b62f2840d081200a43768584a257165436385d4a253072c07851278dd214bc38e512582fe1382891c6090c5d4486304821d050d447e046840ea23b14bc38f511b8a7e081488b85530fe2212e426884aa2330cc488bc205074d445610e8609050e073c18451138dc6060c1af511187321bcc887c60f0e9d44362a483990dea1d3a0e1c65d024e0b3a0e0c1c103aa070a885c5a900ae0f4a3c2c8910f09442602080fd01811b56375874e8da31b5439a86d0a20f1d9c38b51058dfe10942fe51038eea1fda880c5db0bf143e602090f8a1ff041403d50fd81fa01ea87dc0bf035606c40f750f981fa030a87bc3bf0bfa43d63fd88639112218a878c7010ce51f0687887c08efb1df44418672a1e71aa40b18324901f203c878c88f0fed43be0db8148a1db1244087813ea1d71aa40b184b68f3721ac3cd41518d7a1b0c3a7414b82a200640a550e7811602fa2ffc3b521cd17ee2d8831300ca08ca2aec5ff0aba17ea874d0e1028d439e2f4809708194396379836ca1bf1614310864f0e9d001e003800521bd438e045828904cd438608c811703dd425e2a6861f087d3e561388f948e4306ac0d880b503de045c84b471f8e3e1ccc3905097842a030401881ab0362425a854c21905e242a286fc643056d202e420880aa197432c3e050dd914221b2401c88f101d1dd63ba8802a1b7046c0a650d9911e1f0286bc2711f7d4356013814e90bb001c00185dd049920a63be882880130024000859f07a11dde3bb885ca1a704740a450d1804e0522402c77710090f1e1d883c6a19f0ff43c087c4a19b00e401a8edb07d23b92865c88f10c143261d88599078d205608d814e8f031e0440a47b9911e1ee2863c7d50f8722243e150c5823a053a861c1ff0a7e01d42a990c181ea42fe424879190ea1e4285ec15d02c200c285dc15f02b600c285cc6e9031613da85bc0d101e542d60348232a167072c36f83610e1a42c63f088a1112542be047828b04d51a3e176811b059d1a26347856d0d1142b619e832d06762b12581c4cb099212f458150ab88fe124c81750a98236194c16750a783ae077c0df50a595c633942628cdca147061c0c5840ea143428481d84232059428620e84172065427e211904aa13b1cec39c81ad036607ba84dc1d903c206fa786cf0d1e1e108482e4f0d8846107c7865099a132426c84e8fcca133426417282d71f55427616d8f9ca1373eb484ccfbd05be3e6a84bc06503dd425602483c6a127011c0a750918902124c7b6508fa11e424401a8ec4a12339fc847c037007639aa846c2050745) (ReplayFast.packedGroup 6 0x344078525f8e8a0a6292ec51d0eae154a92dc84910e61e44421913501a218248919187047603ca920c393248149663ac9257874a1c3492ac87b0fd5494e40d842f07e20fcc63586e92449494610080a52471493e10291bca49b072c91c524ba26a1e3a924c6e307e61382923c2570bd5491685d8326a4870354218524183ee14748de523f8dea13ea34ac21b0611182e36f817d0a3a1d5c0fc853f108621143f0913310f60d841af81a3034a1c34385914101021774321810d014617e443090d90fa61edc12682b70d2a182c42952118c0e484291ec0d1247148ee02380c0a4730e9490a80f0a46f182490c923590f218b23d7d1330f5d1eae3d5889ca467060c3718360a463060c270522f8c1a315a916c343156948ae02e8230a39347242a952298b6208c2913c759074948960c584f8a447181c217522182fe144490fc6dd09c148763f3889aa1671b7c38690b3112644d4142521b832a1bd427c46318262068a315c6310e4a18aa90cc1f7242f1d841d252158f261fc2631c51318c5484e3b183a4a37b1d8c8de521181a610ba907c8730c5d483637484f8a41711048e280f090f31fcc43c47a1a2661e823d2c7a50fe14826303862ea40f154c902c84b10ed480e40d878ea3f31834143479581e61e5431751ef90521ff28f5c6dd09bd4726386887b108947160698c56a37b0e948d6c7f12357212c2a947b58f8e1ed28d0c18b18d5430610180a52182154a8cec05900b607ba8c7c77f0f6544a689481a490ab074c42a517b81e218b43cac79510f145de00f807aa2b7164c8f5515387aa12e2426c6dd1099454606980f2a29f049c32e82d0a28b0054010814ea2831c2c2c7870ca25b08548d64721808e1c8214bc39d052d43ee02390faa24b0ed48d550f7875243da887c21523f1441610a919ca1c7084c8ad50cf8752451285bc3b522a141d68e991bc9e4300dc8a948a98b1e4412453c39923dd22962a091c891470e748e248a1883a41d244fc42322f5225e01c8f20912b1b9c8874891810a433a447c39d231d222e1a291a091130ea48bb48838752450243ac5df229d21362a0912490830ed4896483b842e438a15ac2130569092e108824a849f0844127425184220942126c211049910061d684008feb080485b45538a7e154a1e6c3ab07990f4e1d583d287fb0eb41fe42b984260ae21dfc3a9077d0eee1d483ba87870ea41e14469875e11a21e7c3ab079d0f461d583d088cb0ebc232446d875e11b2233c3af08cd13862a084e0885f151421744dd8a8213723d6c7f50f5904563fa81148fe71fd43f947df8fea1f7a3cac7f50f29074e42681d28f5321343d44821909a20823f3c84d10751e4e42687928f4b21343d240138fce004a3c6c7e70f191e1e3f387868fb31f9c3ec477f90821dfa41ac84110691e2e420878a90572104415487390ea21ca40fc875103d1f3643a87cc8f7f21d43df464b9116192a3edc88b0fb521ee44b88949073225c41c4819912e20623f1c8970fc51f2e44b87ca90a72284429478391421e0a41bc8a1106d206e450881a8fc322843f0486b90d6220a41fc86b107d20ce4358832902322244084831912220c23dbc88f0f6d1dce4478772904b223c4124731914a1cc242cc8a90e61215e451873090ab229c3984853913e1cc2325c87b0c95159e42a856690a3214c2b347b790a2159a3dac8590acd1ece42b856683a71ed40e947b18f66074a3d6c7b703a51e5e3d881d28f071eb40e941158f2e0452009c78300251dfe3bf80128ef71dec00947798ef2004a3b9c77300251e9e0fc853f0aa6211444b87a702fa068c44a86df0e16210c45087e105c20d7a900c04b078d137e2a084de885b151421644318a8a10c21fdc3ad07f50ffe1d683fe87f30eb41fc446b875e11aa848c49b2121478e10b91e2a38f0e648e35195842a465284ac3b12129469e10b91a6a3170e648c5519f876e467a89ec5bb227947fe101915ea22f1d8c88b51798bbe45e289bc3b5226d44e61da9138a28f19748a3511f876a447a897c3b5225d442e1d5910aa1cb0e6487250b98a5e42e214cc39d053110fe2a6843e84c7085c1314267842e099a132c21704c947f61da909489e715242794411876a1042205c3b5081510261da84088d1f0864347432387360c8a193c39b064d0ca61cd832888eb0edc23a437387320dca1b6c39906d90dae1cc836a84670854119422f842a08ba11ac215046909a610b8268a15f085c85742cb84320b2a167c219059d11f61db847c88ef0edc23b422d842a08b225dc54b097512e62a584b8896f152c25b432187360c82192c39b06490b4e10c82d2859b086416642d184320b42135c21704d50f861d983e0881b0ed4206440f876a103a23dc3b708f512ce2a584b2896b152c25a45598a8e156227dc54909f513de2a484f689eb152427a44f98a9213e2851c3b5214547661d991d8a3270edc8c95175842e45d2875c54b21d5070e10c81c2a1e70e6c87945fb842a17ea8fdc04b21911e8e44587a2a3f342d411985b107dd1ebe3d781d2a3ef00fc1e051f5827e47ce8b883c0a3e315d434347bd91161ef23eec88b0fb947be129836aa3db06240dc51eb8ce247a61e091e78ffe22128f2c10d2371478e145808f04cd478689a87baa3bf029486151dd8f3a22128edc05d00d20fba14bc74f052e07ba8ecc0690b76)) (q (ReplayFast.packedGroup 6 0x22c135534182060aaa99fc399073a4c9e2f4809704d54ade6d0839b073a4c9c2b4822ea14b429466c92b715b54cf63ce813ea6770e6c445533985aa0d3299bc019078d429625390a50986131c56f5327a64e368299ac10d05c24c3c8eed1dd1e414c3e2c582e1261d4cce1e9856108d14cc6234932f90522022996c4c7099e2942995ca5313f6131452c53298a8a03540e9530f8c864c3a993c39b073a0f1c00a822ca64b0e6c1ce85bb00d208d2991c39b073a4372990c5d30d954c7e00f80c0a63b30bc0d1531b8952344a98cc59f07994c5e271911ea62b0de41c98caca6271b1c1aa5311837606745bd530f8d661274338530d802e09aa985c59921294c263288684a60f0e641cd9305824e197416952f587320e7497a4baf86662eba981c65305994c061bc8c40a5ff21a405652fd810202b297dc65118dd4be60db9092a5ef2cc41bd8b42a5eb022c13152f38b3e4bc602983d2a5cf4b9c1a752ef8b2e4802976c63b05554bae328919ea5d30e6c1a652e78e760e6c3a4834d0d994b961cd839d25c7017411652e18c1218b296fc6df10a54b763b09239840248e296dc4730975195e32d8656a5b31b7c38652d7814607d40d2528d8b7e4a341f7527381aa49ca96ac1cb09c14b4e0ca86f509ed4b463b686ce81af035c06c8030a59f1db496252cda42a0e9a965c17d25931b7c1af52c78d4e0ca2962c2090ab10c261018bf882b31a5c0ac8308a58714740d252c1899e131469b52bfa17600c415e8324a57b181c316514da57a45345f352bda29a35042fa8ce2a1174af482386b521154af635986b920914aee26384cd1a1d48262e19208a573058c25d5081830a06e2834cf11114241a42119080a56f133c8524121824a04840f752b5951e17bc54552b38be62c4a958d2b10a32147453352b195ca146c53b4187837e460c0c38268a55f146428d851317014ab60fe838d0eb20cec1d152ab8eb21b742869256a5530e640c481eea54f06241b8528fa3ce19b2918c159251d1f8e3f187eaa427081490947cd8dc648c23e4c24906ee09ec3e487cd226a1fbc142872507494a960c4918aa54744d43f483a6a2df05fc285916e90db214c436512983ea1e4c3d49128a17f42fc07852a184a60dc24acc95901e14a7e02080bea53b04bc0f981a2a4bb07e492e529b8dba1c3294cc2b122254a5e158835ea52b046c165529382c612e23efc7df10b1303e06980d1181d42ce12490b2a3931d5c8e45291876e0ed427a528f8d2e0c1a411c0a122f51eb63d68822a51b01b4079528b8f521f92944c7ab0e154a1e02380be8f4f14743d3418183020d7a938c78d100149b63a1871ca4cf1bcc12d8370a4cb0e64938519d808646740185253808648be8ce807aa4070354123926ea187062c29681be98ef15ac2bd868a956b096455a4c73a40610ba637c5950d1531ae2a990bf24c1318e3f384e098af485488b4c4d83f601d40794c3f874a0694617c7a90fe12fe606980f096831b943454ab5858a00c24abc957089e255c2268c62945706140c3803092af31bc2258a2b156a31bc4ab875116820824639875518ee14c42ac495798de28ac5fc8956975719448c64957945631cc6268957175602942f9926718dd255e6378a2b12ae2fe6069926492af31bc2208957189a31cc5a08c6f041228ac62b8607245e026c861495792ae2fe41ce8c4d18e62d0463782090a8e13f4296853118d631dc2f786dd24ae0dec61f8189114e094c1b8873f0dde30bc06581ef0532047c18c82ce985f31bc5a0853118ee255c5fc852d18d61b7427e8c4d18e617bc92b837b187e062412983710dde1cfc453839d0412151c5159267013606e408d82cf185e315c07391c583de0c6414c4c2f8c0e0fcc9294957989a31cc5a08c6f145647144ab926c92b31e443d849578c1203444ac8957013602f405a917b01e217bc3c7879118ee44d43f78769224e1c748c383a718d61cf436b821b065615044298305248a30ba936cc6f168208246398c4d2187460c61f90c318ee1da42ac52538c5a44c4217522fa2f603c42f7878f24a631da40ec839103947166398a2b01a231346378b4124ca1824296853118d631dc93a85ef103621b6436862c956b07ec55a4c6f968228ac637820318c618f49178bab189a029493687630aa621243c880f10886471293cc189230949b628c850118ee449c635522f98c628ac637820316820a745fc876301a2313493c85532236210c42491350f2203cc11b9187088648ba916c60901a2210c42491350f2221cc8b5926d01e1318e6378c730ebe31349168c6322354a1639a873d0e3921a63c68868a5071b9c135827ea5031da493fc6eb0e3949f63ac837b247149ee08e814ca1871d842f786df06f6495c27e850d218549e628c850118ee31ac3b39126a4ef1a843a7527587e649ce306842ea4e31bbc1b786578cae1d3a937c60d050949b6139862ca4d700f405652698bce09aa8d0c6f306e1430e8d081be9683430c2258b40a4171ba4295871c968331cc8618a2b16823134051876103ea482c3c887ef245a0e9a905c1f52415499e8bd860724cb110462b526382fa0de40d252278726489a901d20301e1430e5158b41189a028c0fa8c6f0a36430c6398763237a0e3c2a98bab10920a7493150c38146146c3af90c31569498e5fc879124c1182e1c3860aa4c3) (q (ReplayFast.packedGroup 6 0x10841e1538f94e229bc2808a66a71b2bcc57a850514d549be06a926ea70b4e142a95171a2e204e29c5c4d3271320c43fc53878ec2181c100920fa41e0e9a9c2d2050c5d4e0e3b083a0a41f483c3f75381a4aa1c2a9bfc05d008643fa9bec11d08f94dee186834ca6f3131c63353778a9615249b653758ca2464a9b9c1b90a694db608e8476a6d70edc8a3524d8ed214c49624c3f8a4a028c0fa87550726493461f53699702140c5bc53618dea06541b847ff8ab60f02003c59310fa22143e987ff000e0f0292bc7590dba495a2fcc5910bf14cb63b586d28dab1d9c36a532ba65a4caa9aac5b11bbd20ae041841b26c11f5e41587d6a68f115427e9346a69f1ba4279534789e6136c20d8ccca6872b6499fc4cf199d4cf633685ef0b894ae62f4840ea1e30a2411840a9810610740544111875e044403f8772a1df14cc0c5853ca1db14cc29e90c5831613ea1fec0830bb60ff272dc2e921e2066c442879d21d9377e18682329ba71bac38c43fd883a0ff26e6c30d059d371e21183be9b571cf439a8da78d061c626bcc6a9257135a612c819106d532463288c7b89c6467a613c7630aa52fbe01380c2911b07dc61f488182060312432c1130c9211aa3ecc49b07811f5600782b88f371fcc446414f910236ac6dd8d690faa1e6c0a78d79093636d416e8dbb1b420e641cd839d0fb2369c1ad8bef043a309a3eccdb505ba043463d414f910236ec6b487d50f3636d43ec83751b76053c6da874307321cec1c5838d16a232b40db871c829f011c24084931b9a374c08e81b7029d1f661cc8db5110236ac6dd8d690faa1e6c9b48da706b60e6c6138da1073a08745f7479b9b6a36bc6d582d50f3635e41798de50b26190c64887d91b4e4cfc97a93431b8e09b46ef85d7082a1c048ae867310d621923eccdaf05e637946488593008e0b546da874307321cec1ad87d90212396c0a481b70e3632b272dc3990e06374c0db839316a11f661ad864305721f4c43e87d89923011c246849f1b9a374c08e90ee8fb319cc3808dde8f370b546da8dab0fb2066401f810d093604fc3cc879b0fa61ff463d8da706b60ae463fc55f078131ee97a826d18f51f6624d87d898fb1d741d347d99b6a0e643ec92f51b4e0d6c63e838f16a131f61cc8bb298f30e4c5db47d9821a0b543ec85630abe18fc3248dcd1bbe36d4136933d083e10546e98dc70206138c9b7847a8fb336d416a810d04da31ec6d3835b007e0ae43ec8c7898f74cfc9a18dc71bbe175c20a8591267931e64008ddf0b220f025a3c41f11112d16219808d09c6102a3eacd6918f61f546d58da106060cac1cc839b1b6a31e417a93691b4e0d6c63f8b45036e374c3828dde8fab1f546d58da106060cac1cc839b1b6a31e417a82f7168e19fc6e68c7d090e0de46e981b7169531e616b8da106060e641cd8c2706b60ddc6d3827d17352d1e6d582f5168e0bda3eacdab268e0d1c3568e5b008e36ac6d08303065632446ef8b471b9a19240898487056e374c3ea81b710c631e46da8b4506b6369c9a18c8f8ad615ec3424b4587320e6c63f8393168931e61cc839b0df236d463c8c8f1b4d31e62c8933f25ea4d0c6e3826d0bae10542fe4b479bbe1d0c39d81e3023a194423d8b471ba613e499f8da70e3a0e641cd8db50e0a0d6c63f4b478ca2047423d8ddf036e138c6e384151b6a0e641cd8b4706f231e272dcdab1b420c0c1958399073635e424784a51b9a37943288db505ea309c345835b0ad64d0c6d34c919bca123424f8dcd1ba606dc17b90c4991f0d6c55c4c7b9b563684181839907364d1c72d8c2b18f60d1c647934f0cfe36d41bd8c90a69f36ac9a3839b1b420c0c615930786560bda72dcda10606396a94ac0d124fb080493e4e5b87362af2440c39907364c1c9b98dbb1ad2373494a82d511023794178865326da35e41698e5b091e00640138d791b5e00fc8f9813f027a06640b580c101fa352299ec03f078620043fd879f10c604fc1c985fc91034c1c9b98d69252a0b546dd888126aa35e46e6848d0c824cf49a78670a67b00fc24691e8910322046ef4dc18ee61e62440c57b2686369c9838dcd091a19042ee8881000a4dac6e048818af64d0c6d385dd260e3734246864105aa36d438082710ce63704440882b10c611ac9ba915ca52b4c1c1cc839b05964a5416681090ca64cf26e0c3a91b42083c3d985a90b4237041f28dd8a6eb136420a911f1b8d4cf66f28dcd1b7635e46da9375267a377a9bac7430e761c6299ec4a5007e0e64174870121e23104442837926794dce6dd85911bbd4dc600f80c2a6df006401380c08bf30f0c87a85f89cb7042472d536d87320e6c32982ef059943c6248864121e12a4e19a834715254dae3ff83c0a6870e641ce9342a2f717bc8bd536984fa4bd29b3c019004e4d9608180c0a6c70e7415548a98bba22a29b0c4db07fd446606a9118a6bf0e6c1aa534f8d5a4d3a95bc651231136866d09323256d4d763288584a6b715ec1354e5b821e0e641cd930705a6194c72d53599b564c1c6e647858f0a0f02992c7c1077d1e5e3ee8796a56f368495b9324a6af044c3b9535587320e6c9a9c11b05a54d461988c8ea69f0e6c44583551b5d4d362718474a6971cec3a486d2a64b4c9497283eea69315ec343534785ae36d29a2c01500420532973c39b25cd08d60108234a687) (ReplayFast.packedGroup 6 0x1fe43bb85a11bda131c2e286230a8e153408284529bdb37b46df848b0912163401f83c10ff21ddc0b487f70eea16841e683d300aa16342d085470a9615249d28d0d1a1e17143af86070aa6210c40d842f07e6332a6f6cd6f1b7e122c2c6803f07821ff4419854b0a924e946f684d11a1a14046654ded89fa122c09580ad0912151c0ee81e5098a12a473193111ae535be24483c90b7e0fba343c6530d0d353e9b48b7a87970cc461540fd80020f02056c3cb1be616340568df70912152c2a48d4f1ade03f46ff849308260eec3fe886b1bda37ec25484db1a1937b62a58549076e451c9bb93751bda37bc6be4d4f879637cc2c684890b7e02b46fb854b0a92013c01d8463082e122c3fe886b1a9e37ec1db914726ea37b46f7d30f1c05353e2548cca81fb0f2c6f9858d09120f242df83ef0b42151c2a4854d01fa114c29a8623033206dc6be848b007e0f0440087f90f3e1ddc2e28e27274a4dd409c810f1bf50f2e1e58d6f1a9e37fc6f5d30b2741353e1e58d6f009202b46fb8e0108321ce43a385bf078e15b42cc91930d96380c7138dfb0906334a1e5c1dd03ca16fc04d804f0256122c1e58dff03760fac0ce8d4f02da29aa1e5c5bf009e04ac1e540ad8b7e02b4700858927324e7c6f58e010bba4ea46b78273009e00ec7058df2815b16fc9d48d6f009e37fc9cf8deb091639946f9858d007e0f049d488011ade1e342108081015a37ba732c12b1bfe151c0ee81e50a924ea46b781bb033a0fac6a7816d271d389e3598e028917122c251c4a30936127471944a3890a122c9ba849b1c4d122e251856d232616649d0848a8947152c2a484a3266e11da251c4851ba1122e2458e6509223952245c4a30916397278cc379027d12262a5854d0911398e02e8e4b808243f2721c30d059e00846ef4e3d98be131462d4e3785e638ae0db814a9c474ddc6be4da985da436a6ccc11b1b0f011c0a645a18a9615342d04d818116099a454c787101914de29b9379156114de26184cf155902b613781a10159013e0278ddd1bc622a46c3939f1b0216249cc8d8b007a108c29b83be9b0f37746f188a9009e4e7c6c08d991b0e4e646c54d87884a17741398589007a361c87b48a99bc6013c9cf8ddd1b52388c6eb88a9273236fa454c4250bba09cc0408589075200f44548de926ee3744243889f1e321fdc40087fb06b220943c68863275602b42fe8dad0a222192711d39f1b5217741398589273236fc01e8e0b8846382a2f6c5ed0b89382e87b86f9273514de2ee82730102108c01e853691530ea424f88a921ea227a68dc2d5029925ee04d827e90cf017487f478b878649c405645378a8e152429b404f809e15242a3897b1bc6372c20e8d1b0106176c6ee85891c161be42fe88670f1602b40cc85349c174e6c0274d91820a359e0219199029914de40087fb0f1a218c05685fd033214da68dc035007a36fc1f58d4c92f7378c13a8db88b4316842cf84899b4a47646e24463882e0efa230d271077d0fde3b984630f6d0f2e0ee81e5013606e42a385490a69013e04d81dd03ca013c1e58d990376367c6ee87390a8e1d1c36586b3092a1184690850516fd0f2e02783cb07ee12244bd841b26ee1ce43a385490d96359c26d847f1a35359e72e849519a525ee1e5804f07ee12249bb85470a9615246b38e5d08fe25ea6b3c6b31bb912266ee8e511ace1acc2444d678e721d1c36544899ca24ddc723848926ee391c2a583e3263638da415c6ff19a91eb63d6842e87ef0f2c0278ddd0e721d1c36583f71c4638cc359849508c2136c2ced3771c4d11862a48d1a87ef1d1c02787390d960f2c6ee83f70d6611821fbcddd07ee16842cf882a87ef377401e858d09264e443fb88031ca216743ba83a90e8e1ce4365854b0a9211846c88d67076e451c1e48e0b04261edc1fb8e0326fe0fba1fbc5470a92442c02b84c3098e0fdc5834d679bba20ac72183e70476359a6c8c5470a96152472e897b89b6345c2618d0c9057152c2a68e0323b2390a230c4611ca2124c9bb85491cba136c68d459d8a9615242b1863f10564df472e44618e821ce42a38549093e346c69085030e3634a222fc11b05a10f2e0278e4b26ee3954731841d1cca377439c87470d96120c3598cd2809f36448fd91571c7a38ac20b803d1bba16349ba8e5501060eb42a585490a9a4d1c6658ccd197a25ec1e1845f08c20fdc3fb87730f6e013c1e5859ca68f4dd42408e549c7b455c9a384930836026c71e534788364dd404d87410a8e07740f285491c4e136c9a38cdf0a2e06fc5b15157a6ea026c7238e4b1c4610842438e3d8a8e07740f28549199a333c28281bf16bd36469ba809b03ba07942a48d991b2206ec6ca84db1c7a11fc5bc4e3d9c7a36626c3c7051b0d38f60d08d868b3b16748ab8e3ca757194c08d82f105a14ea62a4854d22714e9e3ba882508d2119c2b083f307994e962a3854b25754dce985854703ba07942a491fb26e50f462658cee80af015c2d483d099ff133c67f53a399ee131c677477b90521dea3bcc77910220ff295dc4cf25754e863a087390a8e152438c85328efb1df43fe48a984e622a29cfc5490a9a025c2f48410a73b194c16845378df214da9cdc5470a9214ca9ccc5490a9a102c20480170ad60f1a9cbc3f315cd4e5692a8708a71b151c2a4938ca727152c2a4936aa723)))) (q (q (ReplayFast.packedGroup 6 0x1d3439f874b0e8a3a0c89682170432506258cc38b06ea2c62a1dd2df0fd150e6192832302be08c2a13c19104cd5066a1c83288f57148c3d54bd9a8322a345ec8be8a8335064a138bd4a873077c1b9543787aa12caa1ac18928670aec1b75431842a08641914d818bc6360242bc73f0e6e1c6241cc83910ad50be2d585d49bdf186c6f74f0fa0ae3c3c8284f6f9ede12047b1542d808e0522a15c3b7076612ca5d7c347175d50a610c83b70cba1612a13d41917b22a12469c8d111a61612498c92f12621612a12c2bf0649508e875834ca8430f840338328a83f05b47974fcf9f9e29ec542813714b9507685e84b8a8373ce479d84151e81506626684c91511505e328868aa82b062c23d5413814e1682a08c0e903dd503e2898515178950361f987aca7df12e49f784b2a817023c133481da492207493a540989f6077c25d4b29826604c459446658cc6199455547ab8e161eac0d15407868e0cf453d53df87262c823a9c7530cc64f7aa02c131034d500e29792248f431e840ba5401804e008407453ff857643ca9fec16306514fee9fe93fb167d4ff6097813118c14fee0998b7ca7f31cdc3a286ca9f9f4fe47e78b16a7f304bc0988ba2a397472c2a94c2b965e04c461553f79e7e3fcc9fac2e11f511f7e34b87df02b14fce0978dfaa7e30aec17e4c97868e0ccc64b40dd840e03729f7c15d08f54fb615d918aa7d70aec8c593e983be0ca2183c155060d4f9e27c84f3031e4622846c763235a42329f2c4c51a214f8e8708164a7c31d343a5874506520d8c0f753df8a3e1c429eecbdb0a322eea5ecc4cb099e2f629edc12303dd2e6e19d833317354f668508f071dfa105477f53d78e0a1c048224ec38df6214a75dcec31d76107473d53d5882a22229e9c195031a11ea9e8c163064d4ede9db8be0a79f07dc9e6c39322c14f2e41c87ea835304bc0ba41a7834e07140d44da78e7e1cdc6d343818eae0e02000c001077d34ce69f8b11098a34ca9e4c06504654f1e8a78328a78b3f5c77384171fc54f0e66885f119a94ef69de8b111a4a132c69f53c1832a0dca057c0af1fc63f5c2098feca77f01a411853b380ca4eca9ded3bd1616132457b53bd899e133468f46678266199c17553bb80ba016c19453b99512130c54353b7899e131c5ee4be1951a2fa42628be0a76b105444153b3862608ca9d8c41d085d4ebe19a8a7ca75b00dc7474fcf82662c7a057c0af1fa610647e740af882a107c7ef40ab815e000c05553a585da06e2785c18906dd0a5614a8620976f0e341ba8bb69e133c2c20a8f089dbf3b7c7e7841d1db53b7e21184151dbd3c3e20b8f0ea743022c0614dc1978a0dec5d8413f9b8204fa796d07b2106105c796539f8082030a9cdc20703714e4621a912ea71f190c8ad538d85e6052a9bec01f04cd4b962b68569061a377c01082d28e4308543904b618eb22d8287bc59121ed498e350926288c700f423152c3807a371a72dc58f1cb548f60fc92c2a46f1d8491b47a7840248f21c0c3810f4d44169729104a1c70b8487150b7873a42da8e1c499261d2c0e8e18b02a6f316348fb46d587321b529b4c2f325d149d606a9274a493060c9245261840249828dec20323794c461399310a68f0e3c90c52db8d424b6a965c3872595489e0fb9226a187082486148a38de6228a44fc3a9113d225e1d4889690eb084443a483b84fa20ea846c763211942e62a490b8a66f4cdc4bb8379122d4cde1bd839312054c6e2c68882a62302042ee824ca61f164c1e0529389c6103a931c5830b0242f401883db0971464e021814ca2af1aa494951478b5616b43a7511b8ca60bbc34550f18b6243c2183c693060d43d61299360a0ab009c00c8101036a0302825c18b09ed39960ef81d7037539562f084109c4f018c0f74e0b869608ba701c65705a103762a680dd03dd23a610a83b30b760322473c8e711d216124eac1f7040207f44f049c1938213144ea4e01840a07f45864dff9bfe107c20a90549bff413c20c904a9bf729d40998b7e9bef0dd41bc8b3c96730dd41bc8b3896072c0c5868b03098234ba6f9c5e9012e14bc2074def8c2e16126f6c763223535d62f887550c5935be06986070861358632986849abb0254275840e99af022c1344c638e6e1cfc38b4b838eca1b2a5b0c50d0dba4a6c955889b038a318a536c075142522a60fc81a28b4307dc931448b866a0ccc58641dd88ee15b499b40ad85c236b202ac05526ea122c05693731ca902b62458489015a01542d084a90a9607740f2937323f635f40dd8b6111520fac6b0816d14d92d866be854b07d635840b68ada915335d401d80a311520fac6b048a980a605b41e988a900ed122e24480ad00aa151c2a581dd03ca152427e848b095247ec0dd8b61170633642878d2a9707152c2a48cd696c3151c2a5854916c22e0c2808b84891713f4056805526ea07740f285bf1ae6013c095848b03760fac6ae816d271902b698580558b7e0154244804f015a0f241f78e631ad91fe617782ce80ab1fe46b7806d1b7e122c244858d007e0f043fe883310021e7c3fb8775020a01542548867a6ea374202ac48b091216842a5854907a61354269800d00aa1adc09c81f910ce335e28d850519ad219e2a5855310921e4407989f28ff302b46b7854b0a921fe4328847d0032219a3fccd6f1b7e122c2c6803f0782) (q (ReplayFast.packedGroup 6 0x4e4296dc15d25b50fde1d783f68f5b15143d651c5873a471278fd4a91e3d4ee61988345190d4ede1a1834515f12f865f093b727715486a908ce8a5770d1495d552199c6133c570545384723e1a95dc34315c5344e58192bb1a2634824e0d453138223caa29d45311da131c4dd5453899e130c47352bba576514aa8eced51f955466a3b827e97a72a145ea84c517a5543625e84cb150d24c62c288d31262131449554ed9db609cc7c954e58f7a1fb264fcc9f06f22d9aa6ac9bf1396115c4d74ed59daa5352a5cc5e108112c6ea5c8b1a9dab09d41388ed4a9ab546476c5449a89243aa986c09306c6048c0cb45ab8b5618828e9c3d522ad41d683a91d32619481e9038d1e8f4b1e941cf549b8a1e146c68b4265820a09929f2cbfd06f22cb2986d4e51e8547a62c9803f094a47a433a42658c6e099286fc345161932ee0fb94d08e970de464e4295aa063a5a132c2651b4e1cfc39b87190cfe50bc0818445052a1d2c14d85b529e51d2e6d3873f0e6e1c6433f942f295219ec3a2943119761d2c0af94ed29e50a561328da70e7e1cdc38c867f285e040c3a2835504fe178c14d829529364fac98683c68b6b16d4117474b8e9a1d2c39b874528620c9c6f785b521be09fa903d20715ee2c0625e8b00a40f132c9f247b58bbe1ed443a462d8ebe481c31654d1aa1a52da843c2bb238d0a562da82949cf75344a8a4e6d9cf608e4736426584ca535484394f31b4e50baa8dc4fd0e39545e7dd8e9b046e3e2a132c2650e7e1cdca8d95172a3a1d14a6b951f889a2f62a8ec1032a2a5354a6855178e7e1cdca8d951684cb0a34132551b8b5644ac38c42658e7e1cdc132551984e609d47c854d19eee09cca825427884643da132c5e304ca5344a135517a9aa544aa8ace6b04e63a1aa89d4fb1d3554462d984390c41543e90b950d90f252d2a85c485092e42127b6c49d092a120c7b65509846e3e32a83ce6b04de3a1aa82cee504763b4aa81cfeb04763e1aa80c4811fd153fe1128354a9eb53d41aa54fd9fc208ec7c154fb9f1608ec7f84f8180a2014c7c054f99e9a3d542468f4ea71f00e49c754b385fe52cc17b549b87de1114a4d54f785fe53d618682fca9e753c474c8e8504723a2aa78d4f1047a08dc7c454f19ef608ec7dc54ef8b2216347f854ed8b6a08c2a75c16d15e953a601c915aa9cf539c252848f2081539e81a8491205d53962478fe8a9c7011c86944a1894205b456c54e19faa3dfc11d8e8ea9bf190433954dd9d1a3f2411d8f7ca9b706548c554d98e7e1cdc38c8da70cf63a0aa42c37929094e163af9384a9af19fc5c154d585220a927bbcf9704763dda843c7370e8a52ba83dd08720f6120c83850878902126484354d3807e12948ad54d185de1c62a47c65d291d533e2c89148a99b1a0c2cd54cb8bc61882a64c73f0e6e1c72a63c505199952160be888ca75f14d438e4baf975e4ebc5464b4ba90a2d2aa5fd4bf19c953162f994b4a9872f0c2678a80a98307f41a394b6a97f2b7c2668ccea97b2d7ca5dc4cb14cd52e61bc838f176152161a39484818f006c01480c6992707f4476448b8916324c1a38ac0a96f1d841d354b58ec218b2902d2050c5552ce08d8148a95752ac5aa8377164152c60b68f4a9a27344c2628af8a95f19fc36754ad90f2485aa55c38f06f22ed2a29d45315e9509e8e39427231552a61d983b107dd529e10281fd03ee29c2a52d4a506f60e4c5aa54a5996e0de45c854a384a64a9a945c6dd02fe144426f4b4b96960ccc53a4cbb8e7e1cdc38c8da70cf63ca2649c48b19252d6665d837b07262d6265dcb9706f232ea8b7c37f22264a2c8b754a18bc210d420450698e9a1d2c2f1826b28fe023c0f74f118a4a28e2450cf1120d22284212842120d518c62918630a93f17bc96c549d83ae1562a4dc5b30c41526627e881ca92f14b49125021a03e40a420a9020a92b034c0688c0ca92701040604a0386f60e4c501549190f61c1aa47c12708f5512e15d944b06dd5236a46838d07262802a46ca0d071628b286fc5e321bd522e1ee806a983f131460f4c1d899e131c60e5489803600a4060531f802a4c7a615cb491855521e0a181b8a81b1514a0654098e7e1d14a045485866a298aa41c2bb1ad14e960c493a506dd520612c8098a8ff024ca3b547d86f62d32652c379194934ce699947f28fa2c2a844c5ef211151fe26784c71a5951f62618b00a8f7105c7b153f38ca60b3a6fdd3f31bf5036606c806aa8f30cd456154778bc609aaa3ac02705a151ce06c815f00d5402e16e900aa8e340ac7a582e120114fce9f9813715f151be33d91b4a83b50aca0e4b5b86ea0e2c1c68b5aa8db50fc8b0546b803e09aa78fcf1f0b660fbaa34c7591a8532c60bf817d1961519e292851119bd51961c5838d172d518e1c5837516b130f6a318b3f06f230f2a31c38b06ea2d5aa30c38b071a2e52a2fc5e108195176044808703dd516e00a801701d151662f18266a8af0ac49185455812607baa29c4c315e1514653881371561513e1579112a89b0aec8c5944b83be0c92a24c16328520ca2a23c1530651311e28c8503188d09962f18264969304bc0998b48a88b17c42f98c4ea88708641945441871645baa1fc8210fe1197e08d92f888df11bc32f543d8aea15ec31048398a8a49243718838a8330cec4ab4b1996322c5c1bc8b9ca25b) (ReplayFast.packedGroup 6 0x14c254882d0aca15841e9880d0f3e1e1c0098139013a01da416c16d021e00ec02984a908d240444164fa7883a10948078019004e0f1c2b590151f4e4a4c7d15015a01e0064b0683c70b2e0f8c80c84851f49403e80a900f2c1a0fa41f19019a0323ea2997c5990d19406601d816d1f423e9402984a925e6043c40690118f3e1e1c09c80a300ed403e80c900f083a404280cc4251f4d4056807841d084a12147d290139f4e4046b048fa2a01f1074212856d078e005c807849d090a404c80886512029404e2bd840f1f4a1944271901ca01f15b41e380170af618fcb06841d084a4cbc1f483e32036404c8079293081a103c02990190856136408784a92b3611aa997d60d0ada0f1c00b857b0c7e10742128fa71f46103c1f184d91f424cbc9498fa4a65f043c235932f2b8558361f58e88ac171944b04c4e308f5581e28b8dec8f2f4854077430782aa1e5c18350cb86f248622fec2710bfa432c8bc55a582fa0e1c0d246338eca18ccad256058ad615ec3465603a61606e297bcb5b25ed4026023808d036e4d92158c2b1201149de2a59276ac03195c169517b8eaa45eaaffc28f04612c4625883e0838f325c58840ef81de071c07a55fd83be0dbaafdc75902fe144444652dd81a64b72afcc6a3064e0ca415f8356a93f1d54a4f55f78ad215d4346537d845e08b42b9937ca40b48148ff5131a26249d28d5c75f23555156131808f28a957d6374871cabe708740688609230e492c07955f18cfe1b42a7cc69f0da5539ea7394f8abdf15cc2bd82d128710cfe19f83498692255aaf6d48f1af157ae176835691c3238446f8030abd357a4a0c8ae2abd30cf41a38aa6856f044c15b53e3a7c607baaf3c21704fd579613a8ed69b8337041c883771945578ea4792eb05ed578634285750ba93c9e24084991e4d577e1a18b10abbb577425f84cd1609577668a84c715f52d861f98b60abb70d0c58a55d98be617d46934cddabb2576c66e84c115c5576e25f84cd15b5576656c8ccb098e334aaebc5730ad61752aeac5790ae21752ae9cbc3068e2a02aa2c2172a89574687590b4ab9f455c9df93d0a7b70e6c0ad93db2b9b1a7c19255cba9da3f5aae4c39907360bb41654f6f9ede126c2429070ab8f07f410089f6ab8b2d7c66a851d199d570e25492f2ab830414153555b8eb217c4aad8140ab7f012406055bd8316082429681bc914b14244524d99a54a06248c18d99037956ee34e84b2ab730e7430e874e8327081c05d81be831f064c0c755878082561aadbc091081956d6ad68708ab6743cca4790eaab6304bc62f55af832a1bd41b755ad913a1fcc1d24e2f9cb2123c7174631872618c23cdc69d22a51aee3cd86baa51315c42c186848c63148c9448630ab5712746cd418f831e00c2ad4cc0d05362f32ad3cc2f07455536aa68584ab4b54ac3a755a383ce12eaad0c1e109f548fe0ca923eab3f51bc722559d8dda1bc42c2559ba65e0f3aac5c5932b15434600b90d0ab3316b43508584ab2f151429f8cf2ab2b0a249df558185364efa1fdc5450a820fea43fd5812b1120c601e9579101e0efa2efc671106221fa042c5450a8202142ef8400ab271dacac8c69d0d95563e0108148ab1b3964a378d9c87f7201c3ba88110fee0fec00183beaaf315142a095788a4f150429f8526ab1712341e091ef2b1315042a1864108c9561e04680308a4f1bfc29355858eea0f3aac1c5430a7e05b424284d32aea5606412882eaaff20cc40443f98a8a15042ed83f8aafb05b426953198a8a150c98c557b9066134aabcc08307f555de01f848f077a47bcaba4529833a14a2abac5410a86043c233483d87f6200c41e552780a60f3a15bc649056d0ffe2ed83fe81ab0354a9347b584221ed2846c205211955ce33b867d1bdd55c61cd869f0e9d55be2f88fbaa573025c95c45cd8b9a171c2c24bef80322fbaab6c01b0052030a7b8c6a509713d8e7b88f6308263daaab5c6590caa1d3aab4c5b10465559e0f981f513d942c68588360aacb193c326874eaac71b742848706a2c708048b1482383ea208aab0c7612aa9557e0a1814523a947e606a91f8a26744cc3f5839eaabb1a6c34c8584aab71ca438452cd84024b32aacc4fd1bd9555e2e9932caaab080403a92cda59a03caaa8c5cb2aa1554e37486e50e7a2e0c33e93ef07b20322202c405087d55462e880c8aa9f1d9438b554d8052103aaa5c6771705552634e84b8aa8f16dc3a75545842a0a6292fd25f0651550e10083a4aa4f18349399527050d550696680f0aa7f194423a4bb3aa7e2e8c1ba8bb2aa7f0e241bb8c36aa7b181ca87553b8c0e0502a9cc5c3270d54de32982d2aa6b07840de4b9d973a0dec5d6553383b2078405d939b290e051406b5531871a1d649c092ac8b9f179420445c98b92173c06453c782c6455c87593bf278d54be1ab90f2aa5b19fc38f552b8b9a171c0645529a4de49cca93c8210fa148d602a8ddc82831d8491a83a082770504002813aaa4b0fcc30387550bde143436e862710ee1f9c41084e12a47072c21754e3a1de4e6c29e54a9886a17fa560c34306622b025cac37b17291f6601b87d888c7163423152c38b224b0a72dc03b1cb5465e12c9196a8df06dca7154258dca51ba19bc6a328490c1e19b8306a487183492151c38072470aa01c6e928054f4635493d0a77f16ec9df53918bc2))) (q (ReplayFast.packedGroup 6 0x238cb2488e107e6034c3039223103e1cc436e88f9060e0abc41c49a19356599c4de964113ae1334477499b8eb24b324b6c7610c5d233e4d085ef13351ebe1d883b3076a0edc832460b8896113422088cf02ae13042a184fd076a0edc4bf89af20fe23044c981f501a6181c4e289a7247e182c4b689b502fa1ebcb2149c582fe5032467c44d088200bc012802b003a0ed41db88ad11c2238c47289c5249a182c46788eb0146115c4edc3f31e3927164728025003a00bc01588e111e2129c1d883b711f23c942f781491edd2676b36966a92c326744df896111dd26fe26689be933b275c4ce88f4937f58d44d549b9876650ac3a283b5076e12d40f3843f03be1cf427d96410b0215bc4d38993135e26d434283f32a4a17bc3599082932b16042b783b1076e133434289df2be6276a46ed24d119e24241d983b7096a077c1da942b0e7a13ec465853a90730ecca158745076a0edc25a81e7087e077c39e84fb0d22590427e88f511d6238c478875b0c0e20e41b788dc9307132447a48c393464a744de84dd9186242c225924d138a58ec4dc86dd130613f42c0856f0afa0ec42bb83b5076e26fc2f7875520f61984ab1889b11ce1f9ca6a84dd090241aa461d29d137a112c4df844d1186260cb378441132959be0fa80a30c0e034c8bd80f1138a1e3c305881b13720fcc911529d934616042b7857d0aee4c72617c393253a30bc95655f38bde41ea82cd0590902414aa6ac4cb137a58ec22089b913060fcc4ca507d83f601d4af950718eb21c1a792d63b0896110483e88eb07620edc1f989931336115c2f78f25082e41c283ec3b1076a0edc83e85ef29aa3c742119066a0fb0ecc1da83b720f941fe1d983b5076e1304484963b249a269c225897f088226d44d789930bde0fcc83ed07f095241f2b36c4c7097e2392b35c9b1098223d2b33d667135659a6b1a88e4accf12f426088eea63b132c4735065a0ce12a483249cda63a550a4cec4cb2c69258626488e4922b00bc012802b003a2382426c3f310990c1e1d983b7096a079c1da942b0e8a10fc0ef873d09f6054cb20802f004a00ac00e8307119623ac47a88e3099223bc225924d089a23c446788e1115a181c0bf83f303ea034c3d648cb87660edc25a81e7076a50ac3a2843f03be1cf427d9641005e007426684cb139a26744eb924d089a052448a898d119604c405183f31d950c1e1d983b7096a077c1da942b0e7a13ec0f396411af225844d888e5134e58d42a089ab249a113448488c103e605fc4a18306accb1d641d0566383ee05fc0d156618dba1d6438555318dba54c2b2fc69f25a11f8e3f192caacbb07943a7414785e6051ab2dc2f3029945e634f83228573044c1ad82b9218e45e2b2cc18906d511b62a1854108d94bde009881708012d6e97b8b5aabfb0aec19183210e7a57f29dac5912769595e88183c0acab1cf439986cea95f1d94a57565383fa0d0ca5b56518e7a1c62b27c501103942fe10190bf0aa542ce1c290b28c1714ac30547958eb6034c30385c30f29593618a8232ac97080c31656498a8a238a96cc5f125b1591ea8982950e0a5372b22cfab1f95182e1da83b7269d0e0692e83810c15590e05195a4ac831a74a15563f85760bdab1dc52d2c7558f60ef81d703793e567e38f951fd958ee0c59290ac730ecc1da86010c0e10fc4c9494387660ed406880d3128558de3b792c4ac6b133c262963513621a744d1563187660edc0aa81572c6158d6262942b1345425e0739096ac670aecae6563192c235e44d149439326425c4a1562f830a050c0de562d8cb211d2b15c5d32b254f162f7862ca6033b7c9e252f787264bda5add2f716b64c02b14c52316c911ae8f7846aac4f1ba423d4fab9f563d0c16f8f329f570b741748faaac4b1d3c2768776a9030aec1ab419183225202b11c37b25b15886280851b0a262de28e4c51d03f247229aec3b307b24d7480c5411a8ba5042a24c3d90d525122b0fc6510d1958769fd8a73026e2acab0dc2f306ad586634f96178eca1b4a65ccb8306ad2e56340859a96af2e545ab839319712e561bc8b94a987530c5df53498ad64d22b0acfa52c27049c8754d1195ee131c6885611899634b2b07c15d20315836328847aaba3023c04885eaab371d1439b86d2a9df53bc7eb85891fa955ee33b867d0b094ff69fe8f5709323d6a9fec49b093a414a99ec15d096d47ce34e86a906a5459e817848320693d967b284951ec13dd624d84991ee940762f3836ea03716dc34e83e0a0331a7425b4d619ac20bd2239c3b307b2057425b84730b09405e7dc86b31f7940560b183e0a02702d486847d586b61f541275011a29e43ca807c7650e321cf45c14fa78be6146c31646298e0e459c314413ba3e604ea7d2c6a927f93e8612d86f306e5216eae891d8813b121404e485185320aaa416c5e509d2103a3c3c36f264d1ddeab5847a8cdb55ec40445ed812210dc20540118022108c7cf456589d2173a2b0c4eb035a14d2008c41d1f463e9c79983e90aca107421291fb0096158480e901b0b1e004480b811d078e15b48094561a3f60fa490085870ada31ec7d485651f4a3eac008c4a90b3e0eac35984830c821584008800d07a620243ba880510d6216c42885ed0cd915961f18fa08ac319042cf858f09521acc2348827104a1ddc43e933c813b05b408783af0076) (q (ReplayFast.packedGroup 6 0x120429589c908f6276a1c2c385119224cc4ee80a50bea3b9a1c2c6e3113a1a4c10c8217116622f446686070eaa35d443b886f0fce21ec42688af2cb222fc45c851f070a4b62426c7550a4a21341cb92d9118a23ac45c48b3814a3b9a44ec6e30d26160c2b8857f0af222c4493893701a61d5495e88770f263134469482386f6550a371c5f30bde24da19ac44d117603d419a94890dc61d8448280f50d2625e430380d3042e579c4918ed510450cd645d8693066a14c44c7844b13121d5446f869312f2215606987518686555219ac3350dc7112c4c4469381ce187caa24335917600a42bf840d12f2151430380d3066a1a4c44e95448d27086410a8fa5130200b40118029042e006c0f081e706521a4439e869f292e0dcc4c588e1130a25a43ad815703f61b8c0c18854866b25e43038545041222ec10c8215042e257c44e829903c2156492692cf0ea21ccc4c7898b06e61a4c1008335074e50ec4b4489d8e6e4b123d0c607040a543a07ac0f505461e8410b80f51232040ca8e47a181ea24641bb8391127a26e44a643b38136579a07ac3b301ea112c4a340f581ea13f41d9893f0a3214044a689450ece57d207ac3b3054222cc22589472bce026c10087630aa621243c883b3042a37b407a832b0c7653c21d9c89d0f4223f41d9924d128d0ece1d9893b127237b249dc219129524e61d9889d0f4223f449f89410a26141c4a389450ed247423d0c89d137224f41d989490ec208640fb87a106f20bf417b812b065626d23d0c9390f4222744dc893d12720e2c0fb89490ec224ec4dac3a30fe21ea48e784fd113a0ecc49f8f230a1e251c4a2876911ab1ba438d489d8766253444e88fd072626f449c8f250fe21fa43d487e111aa2514475893d259626d44e2c2e11f9923560bf8511185e23524dec94d113a23f41c981f7076608644de93cd0fe21ea417e812b136a24f447589450a22598a4dac9b5239d26f61d98219260d22761d98219113a252e19589bd12770cec46a489d929a277c49e86df06f625243b089c511aa25040fe91610fd621ec386851f127d0ece4a5894d07660e4c1bd88fd13be24f21d9c949129625343308761076623f44ef893d138a1b7c384889d0fe64e0c10c821506562354944833322f224ea1d9c94b129a19841d989451ebe3cb21d9c94912962534330876111d624f436f89b507653d7e44e87f3244d3d3e2c185710d193cb628896609e4b4ab446a49df8432085cb2c494b93be23f44a582ab127e3c8c22689469e47146c92749df8556275e10b89d1817609fa4a5c219042e471c49e8375127219fc4a549cb80f653724e2c5ef127d26f617b89389297252c4de88d4938707ec03a8174937f18ec2ea47a1825e2352017c1f30f4200ba4dec4cd128123ae0ca88ea9373086410b91c6936b148c4a049b18c320a624d7c9af090212147a649af9e9e126c81749ab8eba4b32391c5c3134d1c4645686d10d3e0d32387c7110e461c3a319c01d0c65001e32180070ce1269e10289a38c0e230a4d0c2890549267655985f1156d26560db8993811a48ea4c6c69b0b79260e01f810f22e20f024bfc1d92a6925863ac93810741250e1c68b6a922b14746f6490b84763e12484c04104fd173600e86ef0de6173247cc03921ed23d624c848320dd23c624a849308fe41ca477c50b0a46145c69e48eb8432085c37a837291cf09fc15148e589f613d4374853c919f233c471c38d07162e02467cc6507262cda465c9d5073d230e3b0920e9183144c6f648ad8ed64c8241cc609226252d23d7d5151d351eb63fa924b230d182e34f83268b031bac8da457d9e5a3c8c836841d1e3515de0e290b08adf0de41d243b79bfe415c828841320b90ed60fe94b687674e0491343b185760bd2183c8210fce0fcca91921e805f0e1c8e6402ba922211200ec02b2cd200ac00e96410f5900ae1d983b7003a12d40eb830728561cd42ac964111de26fc4eb40258eda156200ec3070b0215bc2be85770c16009447389bd003a4b3c456401d804a242c2be85770ade16044738307005e0ec400e83b71346052409890911ec211fc7af4025860e00bc00e87af133a599c0a4876d089a112c220855913aa07540ec9291004a13040ab8909135e269c46089932c72250c4e2897e804b00bc012802b003a23ac47288e3076a23823d7c99d060e4b3cb334457a35621da183c8cb1186599c22588391196230c183802b003a11340608199036e58ec926907f088223941d883b71ede233c1da89d10bde272a1dac3b5076e115c1f987af09363d9a41cc8cb118620e40cc907f122923761c995fa91970c1c2c0856f07620edcb208839036e232c926844b0d0a41d44d889b912fd232eb208960907320e418348ad938613344d14839805600749b2481f8726493a398d1670932120482042b98c920ae2183c3070e6259a43d6c4cb13051cc618396410c17153c2c0856f0afa15dcb33931d1345137626b938907790c1e4d0860b060e590426e89a2860f0ecc1da83b7060e268c47289b1285612d4b18873d0e8a077c0f3844d09f6112c21f88c1134e26bc4c9897f03f6250cb1c83f313721eb40bf88dc860f0c1c4e188f51196112c4ca898c860f160401780250ade00ac2be8577003a0ecc1da83b7099a239ca1584b508961a4439e874503be079c478844d09f610fc3ad88ad11d6) (ReplayFast.packedGroup 6 0x882127c9770a0625ba106c76300460a841068519119a03443a888f6841b263c1bd896882f7085c0bd82a104fe1d8c1028023013608341bd8c6b117108360118c6b119905ee01182810556275c99b4135826a0cbc0bd8977122e276492792130fd213f41d9820c8443273c27f89b2841b1d8c29f80230432085410b820d214e3bb477b8ef9043a0a0c1ae89671282214a106c763004602ec3d388cc82f704d4197820d2bce026c11080bb02f6146428a897c82f7008c0bd89708443244428a8906843f0e949098c92841b04d41978023042e09fc04d924f12e2244405d817ba52a231a09ac32f004608340cc933706b21a4c446842f039605f40bd8179115625c4913851d0fda1fc43f487eb0fb61ea489a887b11521ca436d86d9050e0a1410e8221043e093c4ae87c50f86191c3da877f0ace0cac4a78669026a0baa454c7590432085c385866104fe026c0d3812b115110be1ac842f0fe2489a217c32f03324cdc1ac86930f52223410b842f12e225ec91e48a985fa253c448c9c51f3910be217851d0a4626a2446c219123e24bc3ac92270dbe05f428e87f10fd21fac3d487e110f622a444692ca8d27008c14086930e1a1144151488d8e1604ac170866105fa246a386c02305020a92349c1990b83113407a442f8eb205f410b842e86b30cbc0cc9337126e25dc1ac924f13b2112c0be821713ba1d84217c97b11190d664c7852113650cbe1978217126e09fc10c821706d60624014801b26c90cbe10c821706d606241d58023065e0d6410e842f0432085c1b5818911d6170429d82151f0d17062e0890c885f0e4c197435987262402197c02306b2087419743598432085c1b58189075623ac48e8963085e2402197c21507560d6416a832f069a3ff2217c97b2bf50d661ac88eb0432085c1b686d706d6062410a8ff702ee008c2b8842f11fe24343ac833107421fc43f487eb0fce44d443d91f90b822584386921f0cc2224420a82fd240240022e0c509120d10be475842f0a4614444d2442f842a400c4758219042e0dac0c4853a8757086410a821706da0dac39e93e8866b596448b429f842e3e4207ac217005b522413f4023875609b407a85c1053e55b4464802d0046085407a85c1053e231c1008693132e034c31d83ab066a085c73d806d07d64544a76878f130e105440d842f24a123260168023042a03d42e0829f0c760eac1368693005215fca8983eb081a261cab693008b8300b401189d3119204140818c930ec200b407a86930046265c30383ab066a085410b92172a1e1fbc73d88730b8123261d5826d05590eae19a802d01ea1a4c01189970a8a24bc14d88c701a6080414e89d30ec2485c3f887e90fde1e4c410887307550cd6011802d01ea1a4c19a897106ee24bc14d889d853a114a011c0f50046036c14d9545113a0cd4464837707220e244bb8265129d232648f837b06ea24dc132891a913b03d401180db2a8a1804081810505360a7c46489330ebe0814909924f2a1e1fbc439862f0b7e227421289229193008c0818105119203d401192130fde21cc927876301b655143008103020a0a7c34988f30c5e00a42bf840d1312140428d85191392244ca0189dc91e7085410b85bf047639ec7c548d9842a085c44e950704de3dda3dac583043215c42bf82150af23e94323834b1381191e10c82151f4a160c2b8857f0af245e44e0464586560d0c1a2833111b245e4479402381ea191401686930432008c2b88215042e006c2298615053a18f431d8299120a55b40f081d903ce426c0dc84fd240237b4195832100f6222c1f7901b0da5191601680f50d26251422945c18b7e18ba1d5c0f30432085410b86071ade4af4911862f075616fc2c485c104763ddc7bc87b50c8a191c4294945a4261fc43c9924f040a03d410a82170c2a0a7431d8299019655b44a3894501e5251e07a84fd0d2600a42bf88b1128a23241f5840d114222ea4a2c06d042a085ca829513084a39ec49149418d220ca249fc75922c524f606992cc9277181ca684939840a18b248cc1fd0686230a482c33511fb23f447d8379123d23f61bb88e1871e240a464c2170f5d22fe06989aa91670804a5b48af868a170c46143358432085c1b5836d03c21cfcaa2402d81ea0cd4225802c885f1c94217489d842a21dea828e6a870b181c65d402d870a113434995e7013652244ef924d005a23244cc897313ba034c93e402da9120864016887705ee0bd40db92cf251121dea4486930432008c10a857900360cac44e82fd225601ec43b85ef2a25227619582090a8e1a4c1ce85710af206dc0d5925310ee227496785d4913b0854b234877919a267c47b886f81a65582426c1e7053100b610c802d003621344378f4f029a3eaa437c95b06f6253a426d4890afe1a4c014840d0b0600b42b88215109a21bca79951707d237fc2f781b70a5a26cc346847b20e921be011801b00f5213634994890046085400d89cb0ae215e400d85bf0baa44ac3b683c7258a06dc29693fd134a2644a9289b28dc70804a9e4385889a15fc3498029081a55b41c286e3109a493443b889d11f60294437489d8d26028c0fa886f124e24b430380d307e631ca43bc8b1115e029c437c5f31dcd21362b8801b0a560f1c45046e38afe55b4014840d1192266449980a50b0600b42b8821700360f1c4d688a12b96))))) (q (q (q (ReplayFast.packedGroup 6 0x7600e957a916b0074ac348b1803a5672455c01d2b31063e00e818e91530074515488d803a54ca418c01d2aa1208e00e9552903b0074a9547e5803a55723efc01d2abd1f2600e92448f870074ab945c9803a17223dac01d29b11e9e00e8ab48f0700746f7477f803a44b206bc01d01ad1c9600e92be8e4700747944721803a4672387c01d1d051c3600e87208e0f00748ac46db803a4482064c01d01911b6600e90ba8d27007485e4031803a00c22c2c01d0b0919a61c993cf24aa1c3a183c50d0c0e17bc3aa86dd060e226c38345378a6e255a333cf771d0d19167d283548b8336846ec82391b5d15fe2e9869d265915de0f1965c8acf1d644114531868a1c8a228c3912cc9112624a88f487671d64b1143ab8c1225b21c1c41710610d761a59632868316dc5884335840a571a197c08d2b7d0c5e34c954a8607046cae442b1803a0a0401191d4854307e48e542498a861f7a10fc3410ccd04d6290949a818f1274a8540bf830a521a016c1f7288100a610b8029018e09b41ae40298492110c12480c7005a04d401180290afe085c206940305620a8413f809b017e0c5c10f83031175087e063821e862f008c46283038ec61e9a05fc249026a00b42bf8029081a500c1818317017e112c4e343178492112c4cb43038492112c4c340bf817e008c1f99499018e415c2b8801b078e37fa158c135005a15fc014840d2806092405f80231246249c496964f125e082429884512ada0ac2124c70d005a275c1d940bf8432085c09a91c7017e086410b8135238e092422689708493008c10c8217026a471c12489730c1225a40168207018e15fc102924f2a1e13f42f982b10176247a124c219042e04d48e38969018e00b4014857f08a211244b8840d280625bc10fc501249d031e10f8249124615fc10c8217026a471c48f802d018e081c0118303056213f4297892d103a111449343038206031a124c0c700460c0c1248103042e3b541c143038606031c10c8217026a471c4b485f302060e0c1378ee68607031c081821f018e0c0c4c481050c7623644914303803a160c2bc85710afe04d401680c7040e0ac4297954d00360f1c98042b1838206fc85188a123f61c7a10fc0c713ae00b207ac52f0325031e10c82150c8a03d40118281042e031c88b87f10f26498404d88e6818f03d401183b30502085c063821f043a0a8c13f809b24c208043c78791226a1fbc8c38725074d087e2258964818f0ecc06380f5089604d43b3802d224e087c0c189c6843f086410a8fa50562008c14082a30402008c068821704fe026c10f8959043208547d289bb02ae23b210fc02301a200b409a8219042a14c4942944712b103d600e80c7026a0ecc3b3802d0046160c2b8857f0af20dd445a91272a9a22ec46280f5043a22dc18188c7088e087c45e835b07e654a2181c54f0f69087e10c8443117a0fcc7d140f59176086410a821f06b603d47fd421f9176085410b8ff901eb0fcc22188bc818f086410b8135238e02fe05f897511720ecc01182810546008c09a8767005a086410b91c7065e449c4b4878f0f2225bc40d87ef018e445c4b8844724ea25aa063c219042a0cac198917912b902fe10c8217026a471c46d802d0432085c09a91c7099e49344b8402d817e0c0c10f844d01ea00b447d8217018e5472181c219042e04d48e383aa805b02fc07a802c850b0c5c1aa40bf889a087a016c21f005a1144386402d805a086410b8135238e008c014801b116222e405f8334805b00b40758219042e04d48e38029003603d405f82852a3a247a142c0eb01ea159c016857702fe150401181f501a2086410b8135238e17043c181d3050a1fa43e887e5123a550c1cf91130e4a0c0c8c345c1843208542e0891d1f4a24ac0ab88d08b830554468457781d600a400d826d017e15da2b3c0eb043e00a400d80f5017e04d42b38577085e24b22bbc1f50046034410b80a11daa1f222b3c1350432085c8e3842f12dd0a1601180d1043208543c181d30fd21f44aa1839f0e4a1d74195828522f225d41248934885f1da4905433584920cd21d9c02305020aaa1d5c0f511f908860eb8328805b086410b8135238e23f410b80eb0059087e110821f125e160c2b8857f0af224a426588d2853f07e48af421f843e0a7c01182490052006c1d58103017d0eae10c8217026a471c4818ed9014e25a214fc219042e04d48e380230492238210fc21f044300a410b801b26ca09fa10fc29f0432085c09a91c700460a0449782a3054a23f43b1821f0fd244d4110429f8432085c09a91c704da23f414f4383842e3e6219ac21707063bdc05080a7117504d609a833504da085c1aed51d020655b21acc6df0eb2588c2bb9258866b0cd41c88134866b04d410c821706b20ddc1c7833512ed0d6609a802306b208744b383ab12ee092414f4359842a3df2197c023042e25ec930428386ea0a0a158c5430a8226da141c32d0561093e08294dc82f7040c13f4135826a05ec127821713a21702127c0230502083622582aa82f704d40118281054611441524135865e008c1408135126e247c497837b24261fa489a870d054605ec8fc820c844349bc106c449124d05ee00e8219042a008c10e891d1f4a160c2b8857f0af224c209ac32f026a05ec4ec837b12e105ee99b8023050205ec27e820d0556064c0c5824f06f6) (ReplayFast.packedGroup 6 0x2446488817302da3cd2488ce8b02de39fa027c04f1221272e027922e928f013c4a348b9809e22e245bc04f116d18ce02786329393013ca0849c7809e58923bbc04f0eed271602793e29383013ca2a49bf809e58024dec04f2b7126ee02793da936b013c70149ad809e51724c8c04f2ad52626027956492f3013cab84977809e451a4b1c04f22e51b5602786d48caf013c32b495b809e4aa2090c04f02411c860278720912b013c9294867809e47123a7c04f24c90a5e02782968e8f013c87d4741809e225239cc04f23211c3602791048e0f013c386459d809e45522a6c04f0e0d054602781508a97013c8884547809e43a2251c04f21c11226027874e83df013c0f743d183ee0de4ad391ce805b07dc1c59133005907963f286ce80ab1db4ac8404f80aa0fb40f2804f09521ce42a3854b0e8e219c4b141e59b8a0f9c02a404f80aa0f4402784a307da151c2a584892752079468744898912151c2a5854d26ea391c2408d0e8a9b377439c85470a961d1c3658e510d6634ba251c5470a96344c02a87390e8e128c3a045498eea1fdc96140d5843a0352251c32b12b637b21e8c5470a96153467e83d115d1013e2a3854b009e344a0f2c4890772167424084a326ea25da027c5490a96332c02784890772167424084a326ea36541798e1b03ca3852027c04f0a8e152c4c889b512e3132c63345498a9615241f98afd0a9615242a38d2b09963432244c4890e72151c2a5874712c60fb402a474187da1b4a0f2c7410a9607941a1899105e219fc1b78b0506f62b32244c9ad1b7d015602a832b0e821ce42a3854b03ca1d1c6a68173091235f44c489711a2626446dc86d3295e0bc41b789a5090225e24d2cafb06f62b2a4b8c05506562692244cd4d00aa05cc195854b12e23744242823709122bc202acd4d00aa36ca4b2c28904fd015602a8964936f15b42ea49899c46374202ac6ad00aa1b1c4c4459d894616747198d9f09024ddc72e459d89461264241859d1b1526d602785470a96317c62d84c5132126260278de9131226d46be93771ba2120ca7492ef1b7d26d64c4804f29a625e61f48dbe80ab1ce43a38ddd0d9625e402a49b38986255a4b8c7390a8e152c3a3937512e1269639c85470a961d1c4b84991809e151c2a5834f95562ac425e8aac83d7470419440ada4520a748e0404f809e0d3c16a81eb134a02b491a8991135b256c9b98dd69323374424283e71ba237146f18dbf131e164401f965692cb151c2a58d12869f35340f58ddd12ca013a0f5c04f069e07ac3638595223636b2027cde91b7207ac16a895b1bae0ba46d68d7d0236264402792f91ad926464d689b31b7e12341748d7d03d636b41a789b70fee1dd44c88da526aa00544da49b78b2607ac6d682d512b6375c8e18d4d008620540db8d6d007a0f024c8c9ad136a00544c8898f1b8926d61748d7d03d636b408d8d1a93670ba46be895b1bae37ac6b692ef009d26b66e880ad88aa4dd49bb80ac9353009c134434f867236ca0f5c33905aa36e416f82dd1bd236cc4d285950d8e07ac4be8da483d70abc3a381eb04360ca4363834e934b256c6eb8d7d009e38ac6b6499f93ee27cc26189fa93331b1c2ca8c6f0aea26fa4cbc32d13d112266e884a9091124ae495851d0a062cea4c8c54b0a9a16bc1f0413b807e04ea4c7c4a9221502b62a4854b015a4dac6e849898c82190c4c48dd0931719cc2b1915c93134e4c6d64985868a4d424c0c0152b1d25f631d91c092f72dec5bb84c316fd25e611d8d4c92ef013c6b949718d9e344a4b7c96d12de337a4adc95b12e2152c4bad14315b6132c6654973899a33924b8c54715be152c66c84c1199d25be6738509199d25b64b6851509fe33824b6ccd50a0633324b5c5050a3a33824b4c92d189d02b66be80ad1bd1259e4b38517298d259e5b184ff16bd259611d923492c71b2c689495b92b6372c20c8de292bf00549b8488980a622224aec27d2741256e2a4854d22724e644ad8e31084a35c24adc41f084235da4acc47b0ca2253e372871a929b14646f6461b8e8a1cdc30d8617128a1b3a4a5c39306f629924a4c01722ed251e020922e928b1a0433c8584926f24dc4a0ca99099e306249bc4c909962a7a49ad3bf22ad24ce4998aed09862ba2499c4c519fd24c608d82f102992226254816d021e134c4178775104a4cca3eac6430b1e1c042ee867310fa43643e987d4893f164c24f841f0dfe1df4444492fa6c20b4a46cc8d902ba12d2496cc4718921434634492b967a144463449298a32493a493c7550bde4b82491c69d0d9d247e36e851112c118be3af862e923b17bca6848e18a22238248dc1f50a4a590a48bc5950d19244e5e9950d151213045ee491180ce389a486c5d10b961612483c0a3225124160ca86f52865240e0ca86f525a611e41b749018a32457a47fc0a1247123f620785e50e3923ee30385f32a1d1c462e98710890f40948118487203d23de3b191ad222d23d6072803091e70e3c92748ed84b636ac2c248eb817a02d434948e78ca24f4c8c548e182fe47ac9e593ce91b7165432886c705e61a2a46cc4b322ae1a8416748d3a25e15ac8fe45798af216c42d7806b00612336374871891931d542f7929a918f07e47d348c58e8a1cdc36648bd8a324f1245dc04b24f522e62d882150b2a1b0c0a895650bce161245bc5b32a8d)) (q (ReplayFast.packedGroup 6 0x4ea600f8230a7430d141a18a9ea1bf0d0c86f539997220e2c63847c9a8621f229cac33d06762be29c9c6a109654e3e1998c8ca70336cc00e8ccaa073105481c42c980520b241b85377824607ba87dc343129643ea434c2c306d902a6054886922014dd61988abaa6e70d0c1988abca6e300a406b4ea99d52108c7575355883a40e287dc3431bef43ec56a4b5596aa37dc1c58c3a96ab37dc5aa53518a421494691534385820daa905d20b06d94cde691837b195145863ac939522c14cce38f88cd0a690b2612d82c906dd4cae1b282fca6431a4c25b507f8e1e41fa75ec029103a1b1c8da4e7d903a46d273bcebd1cee105473e4ebd8846105c75e5307812609aa957c54f255e4c1a98ec1210eed4c1e98395c4a1f70de487d53078a2a145c5b5402b8eae00ac2a952f9a9c639e2970c5190a2633e296dc69d2c2d2a36a03941915194b66544834717d14b3694e90a69e4b3c942444b17962e2eb25cecbb7173949de544926524ed4b2e3b3871ca57f2284959c09508154ab655a8230a553194417e529d816202dc018529ba4262f5294ac4e50a654a461a1833114f949de93b908ca51307dc1d34bed931231ba592cb2507262fb263cc37918f149f69df94f2962f0e4c58b5277951e14645405265951e0dec53f5263a7be2faa930c37b1769494e0a181450061494602e898ca4972a3c1c98a5c964f0e341c58b26a48b3a3411b8f7ca47b3eb47e4823d1d1948d67d68f7d04723f221d0c75d074122ae39e88aaa45f36846d782371a91452e8a58ea8918b0d141a18a8c8c1f183c308894511892e9610d822f0e73368439c49b3974e26cc5d252239f4a4efc6bc521f950248765df84cb177524d649a8fa4a427503c9ee4bbd95022ef42628bbea41f1d6438492552559482e16182c7069947de1c48391168547ae1bb838f1699475617e91cf88f241d2598c377071e2cc28e6c371031a324c1b651cb87361b6401881ef02460ca28e2c4a3029146b610e91f8a357259c66f8ccf0a162d924b3d62112cd46763ae9484a32300fc762517786720d144ab4eff8d4a3bfa7bfc2391efd45ce1cc81eea2e30af459d51678052007438c4b8b89fe2e2a8b1d34319a5457619394810651456674382711d194556251942ca28f1b641aa5143a9fa3a4a7ccd51d1dce09bc7cc513f8ad215d4342513389324e3a0cac1950a69427e8ab8d12a0a3179c24440d587e60352784d09f1e113e5e1cc836320a109ce11e8ff11dca09cc7cb5131a26e4e6a84fc41d213d44b629a88cd0a7944ae8148efb0846407a894cfbb1dae09cc7c75121a9ba544c13a8876a223146c6f6510582c61aa415d8328a1f7252c53b50e980d622a2870c9890cae0bf285ec69d02c942ee685927318493b266f68cce9cd339a476450b1899e317a841ce47065141fe2f58584a0e7024c1344473a4c611cc96d506f8de61bbc486506d953a30746114b299652297c09b8a90a0d7164ca678ff49ee739447b95065811a10fa831c7450e6e1b3a830d61321e53ca61cc84890a963ca282ec74903d212e2455c5eb1155415e3f286caa0a307bc08f8c92a0831bd49e0502f8b7a1612713c01f1c4d408e4c89188a0234fecb0e8af6a00347647fdd01121d53fe655a822c9fef274c4504235846a0b3a7d3ce4709113e8e39983729f0b25d46674f77873a12243548ef69ed71d944bc4f5f8e7208ca7a7c31509113cb61058355062607ba46cc1c311b104a609480309e531bbc2c24f25a4ee1a942c24a1d93ce0ccc50e4f158af609a277fc3d90b793be622191d89def0e7445b913e9cd33c540b78e689da33c1c77f84191e0511be458846e9d9704848c44ec99e2a39c2741d47b1ed53a067648ed1082a3b2a73dc5f5256534866908d290a3a2dfa72ecb970a2a2e3a728c49b093a125c83b4e478d4e1a8c2c2499fa656267a27cc18f09f138ce2f284889c63432436846ab8af61aaa715c6bf0d8a1222713c02702c91a3e32b868e9c0705cc7014e1b9c361ae435a906297f72fec1998a9e945728ac8144e238ed625143f286cc9c3740ac35990269c2b16e4b264e0382de3a026ffd4b11d4d28ae51590609bdf1aa40b189ad0e49239647285349bd719fc6f4c7650e31378e11988a90db207ba6eec73d0e661b326ebc1b5035e07ba6e8c6d5221a14ca6e5c391071e2e026e2d4f506ad36fe16080309b7301249d042c9859216126d9c7e50a9936b621f84529b4b01240614d9f931216126cac2e71f99362e4d680c29afb02340614d7781fe03dc0f74d738b32587a6b8cd711ae6279c09b89e09ae704c40998a009ae327c4512812f140d35b60c784f69a9b02640184c97823e05920e3cc9728f2071a697c6930969346eabf84d099ff20cc2684ccb8e921cec3674cbb86c609fa649c657059d10462f2841098e71c142ae45fd8bba17f2635c8b109f10da61b4826a98d31ba40cb4c4787321734244492b92562eb2617cee304e63fb25e9c18d00612d8e1998347190d2cee0ad812896234d84a47489191223cda57ec4030de2568421f4af1a53648748f54adb8e462b361588298956b019403081ee945708f47594747892e29aa03cc05b00f201643a349dfa7a211e24eec59323ed276e013814c8a8f151c0d581ee93b3010c2a349d7812607ba0d4c1f7067606a24e9c40d0816179427b49d18d3a1b4a4e7c3e70971) (q (ReplayFast.packedGroup 6 0x14cc6f690f5266e348ca4f8ca89a1b041415583e707d6466483a91cf277601ec0208453212e54947b28f7522c2394424984231d9d22567b98f6483e304141f5832b00da0d2c686812b05e60bb48cd955f139609fc9678f291f0a22842ff85e92572428c22195af112a07c458094b70fda1e8cae48f0d9e1a3efa794c3eb1e52124c24a8fd89e533fbc7e94d0d820a0fac1f68b9506960f9c8cc894900520cac87086bf0d8a4adcb0e82ab25c6110c2258637131a1bc471588b11e5214cc8b083b721224cdc4d28ded098a3432848d0911fa6125c79c50e1869604141f5919907da0cac9fc82fd23aa43841559611048e09f412989bf0eda3e14580835909fa2cc40e0947886b337b46918ca90bde0d62870c2fd08f20fb4082948727f20fac5ca834b233225240148443089618f445694d329ea43844df869b1206096c205907eac3b19e43918e2b2c22179c1449613931a2512b08d47b04fd5826082919907da010c17991bf05624fe414c558f8e46563a7f7c4991fdd2dae651837916d51c6e8eb871aac032d5c2e18b58a4bf0d540208e6304fa451c92f55fb84a60a3414489b5065140be145902ea8f701047318acca62b4c54a3d4a45948a27c42638a4cabf332741bd8ce69a2357e42e18d10abf3349467b9545149957d6241849d1e7957ce73182ab055a46644a48029008209f436c82b12bf21c8c14c540f85560ab41aa8029237e503caf982571c8d40be391829904ae391c81755f3a33225240148043237e0bb436c925f8562497aaf3d4931141534e8cc89490a7a14cc22186ed0bfe534a376d0c5247e1bb416955df897a132c58255cb9a62130458755c9a66e269426281752b8f055464549cb808606cc0d689caab731a74132876510461222ad3c13516f506460c88030ab431b2c4c8890c9f3337b45ea4ed59daa3e62acecbd7178e269c5ea55998ae646544d840578eea015aac8ccc7197e131c56b4ca587263292ac7cf2b0a99561e09b813314cd45868b08f849287250c5998393189d55fe37b8e2a946f27b451c84c5146d3e7e7ec82df1f3d55eeabd8fd8a4c34994265926117d53c4e2418f12aaf7120c7e84fab8932120c82648919f5622424a1c38b128545864ba8cd909822b7a7acc49b09023d6289dc33522c234526e5cdcb17b60e4c58f4d159a4644ec68a55739e6e126c7df5571814e09ea686cd150a063432a06c1df281955b60208949018555ae368869d2b76585c6b9556598b6317c2628aaaaac7541c135556184b64a9a9bbc7490e761b2a8f8c56923e147d601f91f4823f047c9bb4eff9dfe1ddc4588488aabf01040d581b11395557630885bcaab7128c0a6402f96662a9c627802f186553e63b687690d11481e3b694f8a0f31a7c3654e83898a304a740ce811d0610742118f5c96032c049034bdf898a2f7a795c22713193c5e7f08f17082a105c7954f179fc241e420e8f16aaa30ce4aa855559c661022949d2930af65822aa9c34314f555461a18aa6a7e74fcc32991738246047c8b982ccaa9b38cc2074cdb95c2336c2638ce8aa970d341cd84410de25412aa3ca3519a232f4aa2c761127954d630094d08bc317842f2859d2bad1b363b286ccaa670d0c555552b8d1a50f6a1e89889c671784719552988e24062a6ad45f29a954962718476aa47081c8f64297937a4ecc14b551d9ed60d32a8ac713290d54364bc8f5e9807300c2628c0492e313044b8550b8f46270aa83c5e70bc638aaa82d3f90eda1b44a4394fd92f20d32a7acb9520ad49663949258a9e31db43654fa787363e9a563c34306622b1aa6dc2bb29b553b69f78d12a9b356bc95c54d590821222378d45f081a102c3788e2aa9a71034205857b125d533e3b68452a98f14bc0e0535b86c64d6c16954b186862b62a4dc69f0e492afe55f9372a9330d14aef5491928a418a55fcac106860cc425e8abea657179c9958268960352445808b0aa9231304b08402f826200ba8c8c03d232152260c49306a90f1cf439986caa90b4ae4ad79326a90312e4259815d2c1526de2ba89b6a4a300a403d92510b0951ee5a8837b170151e65bd8b77098a29aaa2ec1db03714e4e34293092725457639e915ca8ab334c2e18cd0a893391c3e45447a1d6523c49a544199da0e4c5b4543b96ce0e4c675543393da28ec2638a36a33300648cc4f679942170c64f4ecd8936120476684171ecd50ae3ac893ca8333e7c79c82dd1f7d4e9e9d38798a8230aec1b6540f9292010c03d87c92bd64eeaa06c1d70371311e3b58c4680f3007c03c48ff871e23fa3eac2df0fa9260e2478982a6a31b94b134b318a364d4258ccb3116312c9e1c48b2696630e24598496b8a3625aa464c50d1191501e329892e904720c441148698dde21a257ec61715f91fe632987f88683019c1a053fd89c615ac20780270ada11ea9fdc0290b091ce610d8738a5ef0eb497b49cd83ea27329aed35d2a914fa63aa86288c631d6431853e38722556a49cc607127148263ad920886b30dec1ac53dfa892455a9e3c6a9278d1e9e10c87a68e4b50c439247b580521ed29eec1b5035e251a9edc51f17214f36957935116f54f16879822728510b260c682c89ee7124c7b94f659ca23d9283fc02920fd3dce24c8f72a6eb0d0c9ba5399a7320e341c98b3c90cb0ce43ebc34315610ade43287d7056d4f0619294310db1) (ReplayFast.packedGroup 6 0x56435e8551245e19dc01487bb0a9915460ac8913122e19441f295ba82b301bc76685d30b7e05645d38ba9134e0ab42228ba082b3418c2a8806f1d9a48bc2e585d30ba216fc31788d115122a2c53e8205296e269c3f687e915061f7489a869527021534348869d222a2a1c53c945702b2039c53f821b04be0a6234ac5d315163b345448205296e1fc44258a8f12022a02317c06f0c5e1d9436786478d3a244a317c06f1d9a174c2df82ad088a56742658beb0cd63ef230bcbdf17cd15460378617122509ce13987ae816f2ad4914406f80de02dc2bf955708a31a7c55f40b780de02dcacd91810c5e0d0c1988aa31ed62adc1c8923c816f01bc91780b70c5e0d0c55883311546154422840b78b7e01bcb2a90630c5e0d0c5588ab306622a8c7b58ab7016e4592317c33900dd185e1f2915688a32ab425e8aaa80df48bc0378073889e555c2e9876b0e7a1a7ca798f5f05460a24317406f88a201cc91786611eae01bc46b8ab31eea2adc3b286770cfa2aac25e8aad13a21a742df85cb121a15344d38617155115462e8864727a2573c879906121d64f149ce861920de0542228c073245e3d5c558887118e211443f687eb0fba21ec2a88c6d0afe555c2e98c670d221a7ca7981570d2a30b2438c9530eca19dc33e8c5f12e2274441181510f771c8c15145518cc24f8c638426fa16a4f24aa440b78fde21cc7b240739eae1b442e98fbd1d160ab40398ab104de37b2039c6d11f7a3d5c66580730d9e1a7434c85511c7901ce2e9876500e626747dd4073855a0a8c06d8e8b122201cc0a58207094605340258faf093202dc2628c5e8c5f005400f80c32251169e36186bd1ee51546241849d1f6a463479a426f81d60fa41f281031f5e3ec476b859300a61084867406f855a01bc3688e8b02e201cc7de89110b7e332c15180db04de052c10384a3029a012c7d78499088a347c4d18cf2877b45347dd426f8da23ef426284cb016f0fa41f281031f5e3ec498791290fee26843ba910b1ef501be03782ad29e62684081912880df00a4745806f00ea01cc488922f0ba21af42e583bd016e0a9c13786770e461532137ca572ade296a05bc551016e052c7db81b7205e3eb476b815104de0a8c1468f8e8aa3036c15140b78296081c251814d009602dc7d78ed70926108466743bd898a132c1de8fb7205e052c7d68151035a2ecc151828d06e10ef62a882ad07ca3ec41f48faf0b7e36c40818ed708420ef43fb8775079e0f4c88585a70b463dec12087bb0f7a44d4429887123f21b5c31781510522301a817c64f0e26245a7f7d0eb216a12cc25a85b927913dd688b925527c53dce2a68989122d3dc61ce82a29ecb17c43154f59ab9e08b49df822f02c23dc27abc3891f593bfe08f82d09d9b0ce4aa94d11a6c2447a651c44d08960ab261dcb7b06f232a25c5d4b7074e1d7469f48ef91de14545c549cf98760dec638490986ea0e346514359a0de0db2152d48317a60daa151c2a3089e0a92017c02f07360d341aa835905e619fc33c8105073a25248cc82ab07d6076c22581e903c61d240a7809b037214f44e7844323123fdc8b04359805e0e6c1aa81050e920e7445682aa805f041401782ad06b20f9c1aa91571147112c689435987da04141f3802f055a18dc1f584430896252487c83590c7a262437888a3069a455c37886bf12263b548b0950704d2374445048a39c561afc151802911463b5448984b327de1394450921e91470a24a83961286b3041401782ad0e220fb4a438deb115a1a641f580290c7a53d431b89792b26252487c844b08860a8c8cc918906b20bf4451919b2c1245d44e588a122c10d668cc82ed239e26fca698f851206097c95f8370805f04141f383eb2332252401483ed065601b4017835506ae455c766844108960aac1ac961b05de4adc92f827f0bfe2424aa38d111e2d24267b78f6519b90d6608283eb06ae0f9c1aa82ab121200a41f694f705fa0afc2cd95f306b13b3601783e71ca3427c1aa490986ae04141f583ed0b36503a1acd02f04fd00be082802f0d3a0fb41f39157069a00a44a4941d008612e40ef84b306b20414017869d07da0f9c8ab834d005212cc8cc86c50d02242431b829d25c63bfa484c681020a0f9c8cc802907da58741554359ac56521c15592a1260a0bf2017c10507ce252401483ed005e0c5c0f8834d0d3e2e0c33e8359055618dc36a87412ac6242492843598d3e563a0f8c67f290e37aa017c10507d625241f6832b00da07c41ac802f1d9a1104225954b2a8e394496795e69ca30414225832b00da1104aa3894907da552c1f58e5126013b36330810507ce0cac0368f851a2a25343ac8c5f15ea29241c68751127a03446798c150886425c21a8b011c5617bc36b913a9a1b0e34691402f83e20d640829199256e1b141a6869f23260fac4a483ed065601b484884fd1a1a112caa58e51055609fcafd825302a650340178ecd1d0212145ad904c805f00bc4a195871eb23d5a686c10507d646640f8919306b24adc8488f6f07ce25248b08d0d1ca2110c3788f659d9a3a04794cedb090a10748334ecf8d8a2624abf4e51929201049ee80c09a1b0aac2299097086a20b47154359869a1a7c082919923260fb419593f92a0a1c441558d0d16020cd4a5b87eb10f63e147289611048e09f412981c106b22cc4a3c4e5189fa)))) (q (q (ReplayFast.packedGroup 6 0x29d23a5c74b16c91bce3799410a7af255c1a38aa8a78b06c46c54f1d836a06bc4e4448f891e10542118f1c98d308bc39c86eb04363684117822d1ff21ce400f802118d14eee11e8fea9353179c1b289a9137d4e6645884faa6fb37b45df5263a6fa498a9c0ca1501462c829bec391071e2e42806d2af2c52339a7adc2a30c6e0a627a4c33d14b129e653c82e705b63d2253ccf5b05b240323a7c74f208e29e29a9c4030a694cf6064871893af0e64811923e811f023c4eb4a798e9e29e297ac11b136949461c79250a57f2be419e8aaa932f265c50e52918ca645e2943d11f082549de21b81eea4bf4624a7350499bba46d2381d3d720921c0c82152558eb256d2928c39114ed2ae61a1833115711bde1b286f6a47356bc29946478d36191a8acd1591d35311e3b58029188e26d2832ce33223d3c1e0b08f06a0a3021c83245f9884617e281cc1b724753c1e072948a9d534bd48288cd69ce33aa473845f9807a17e277ecefd1e0e108421190429e0f3c1c20f8f02a0674a9c9b085cea05b46149b092b29e8f0b7c1748f468827104c816841f2071104e8199043082640ea8eac0391d152c165828b0f09862c528e7d163297e132c2648ae29b7f465c6df836ca327464c31d806f07de46ce14e93bea35f4dbc84951a385a64c1499e51938c7653ca8b2c0bd016a1f22816d031083240b28a5c9ad01813bf68199031084a3bf289dd17902b1445606093d8a1c32d7c1bc8c9aa19f264423a509f86860d144fd504da0020302823c25b0b0940d617b935305fd40be0a18706a003023412e85ea9fdf255c7b9c4c9099a2ac27b2d4a51bee133c5ac4df7929637da700c0211c013d3622682ac80df328c03746f78bce1bda77cc739255912be2578eca96ef131c5bb4ef7851253ca779c5992611251610b8a87128a169a736c2250545191e39e869920fd0efe1ed806a877b0f94035426184c20a62039c48912ee1882037c07300de3bcc1df86d1122619fc1de929121e60aec91e82f1122249921dec06f0c8e01cc1df8ef30da2244c01494f32696566c8c082ad0546036c7ba8fef1cda1a7433c867f020e0f8c09083bd22ae4fbc909940720823e6426592769cdb19e41f7810707b212b40f78121128a11ec27785ea8c8f0efc0398ef30c8e4cb25d4d1d91dee26c235bc0e524510efe1f483be87a72ea47a6849d20690efe77980730b960efc1f283d300e6244c9e89290877f3bcc73683e5077e0f942e5807307a729fc48943bf80e6545c8a585910d6e3b5c211803d077e3a2c7bd8fb10fee3e042d4877507a6129c4894ef380e62f62736c0730ba62f626f7c9770b09165e2cb91c0985b4ffc8ec4a7d8c3e039c14c4a79a342161252bca7d1cda08f411b8ef284e7133c533407380e609cc68948d39df20fba139cf7311a6400413982892b9e38f2139c2732251234e7b88f7300e629e4227802900de30b402494f31fde3d94a378a57088606ac0d895e311a648f455a8def2436500c4458f0507220ddc745807514653d96616806f0092432417f4c2da0023dc453c844f005201bc6168047205e573c1128def0362082a616d02f22ae01bc9ff8f7300e648f461689111ec940be8008f73216a0fba800cf7329e53dd614482a288a301d451c407380e629e47b9932d0d3a1142039cf7100e629e27b9c63b14f13d961a291ae9eaf4ac49274f0587220ddc56a4eeb896e344a71ec28926f91a5634a83ee9c03007c0cb8ab49a63391c1914cffa7a2344a53cc6b714f23b544d09517248a09d473582371da5332ea1c90dc80ef00e403b4c2da9e648f47dd959504e23e3a5f1c1031b712f7e2c68591208d2ea624c849b1ea92afe57085f115c92ab62ca85d495472434543c5e30bce05424efc9df260929fe8ab826e94fb3c14738823b1dd529e635b887094af50b48688119022e35dc943487190e23eea07fc1e1053103de07b80ff094526761b1819691af0ab446b82a292a74d8495385349257127457a479580ea07ec3ca48d781f20a62468c7fd0d6633fa438d5e51f591eee6a184c71a611ade08182ac8ceb040c76a466f81165072184d4af0e7a37aa0b8c6750abe19ba037c06f17b201bc8bb806f02e2113c3dd8443061218ec35b94f310e218f431b922f202e3eec46880a51dae4c2c1f78faf10b642d48ec84ab082a400488695551f6523462648ad890e313244f846b780de05c422787bb08860c2431d8ab113ee2bac069844f13ee2b7c0528fb90d6e0e2491c4309889e2c344fd8ae315da029462b83088f7701bc19f87bb10e205c23ddc171089e01bc3dd4871899a133c2278e8b00ea29223ddce8b2346132c8d9417180de2f6403781710f762ac44ab84c915551eee037817112ae133c2668c5e82e305c403793bc82e301bc8bb81708a6347641f7417182e21eec1568fbb0be62b7c298844515ad1eee0b8806f055a38041c48ae311f61114576417182e213342678fbb0be6333a3d7c3d508a51a5622283e082e33a2c0b8806f055a1a542658fbb0be6334a34ac389088a339447d8d088c5f097c1514551851a516222bc4570c55056619c834306622a8a037c06f02b253cc2a890b507de55ac4894617898a185c2f78be28aa3056436894f300de566c8c08ecd1ed60a8c144891321e641849ce923d254e4d845939399125637b2153c723054d05662e585d100de) (q (ReplayFast.packedGroup 6 0x31b2b24cce52412330a4cec0931339448676a8e3d224155c62fa95709f073e0c7c5841d1da5231e30488c6ac871d0c38c52fd83de047c97e4ec38c4a3b0a8a2d01b228a06b40274315a21a0c44ad74261873655542058409062a0982a55cded29555906277840a84e3544c333827129b93da614a8877084a544a75bc41522853ad620f84151ed139d675b8eb5083a39d246cd15711b1362e06281b51b153e7e7cf8fbea3ef0e3c8fb515d83fa08044f84c93a2ba324a909d2130a3e2faab1dcd230a1a345a9e2c0c5008e4f1227ac9d309e92ece5d994dcac730e24a8756359fca242e4858e94ac67021c07449bd8d4e26f2b18d0410622443267ec53f0a86151467e562d8a3a146c51e4a0d9412281428c8a0cac5319e4486430b82aa0c2a79ec4811e79589e4968cacac4b0c8c8564129915204a2a10d0eb284132be65784c115a135a689f9309273123be4b588ee97a70dac6b48bd2ac4742346245563aac6317c638851f1891558eab18c450a2a313aab1c5130a323192a94cdf700ea280a6b0cd6105fd548e3b686d2a7774eec74b54f5899253d2a4dcdf7262a132ca52535b9f7e12047e2492d939e132c56a4503925a140a82cc04b2965347628085191a39141e28985070a3e34f2444c485111122d698f88b4953f00a482c496b92d62a7a819c5ff206540b62ff902ca5fb024c9ad40f5831603d2795c61d1e552ede1a5949a8fab09c43ea4a3387122eda352c6a514654be63b689d084c3037c130525b8176548a907c15d2a51482e27e88a0a2cf1d7c92d4de3842a378a4dcc0bb25f111ce2b6847291571d1445546ef8dde482a2a3c0470a8d23f604688fc91db26e447640078b26001a318c1fd0c61353e3b2916697230e3490748ef9a9e23bc5c845038a06317a4d4c55113513b1e5738cf3099e33da635cc6b0ada4632426d56326291e2615f8e47064e1c8c426409983be079c04c419f9e9606840cf8ec68103020497e8789049947ae45481bea1ab005c86a4f4b9e9640940ce8efa963747ac58d552fa49a114aa80c4992a0112c625881eea30b2fbc062927905a526a64d48488859b54bc1a84123859e0b340919184ac431da429588d4ac3f011c5f7814ca1d3426c85390e9037d58762ba86a32871537e24694de8e0f086c6d08706a0a7313c1bd8c329b2b414c1728d951e6d0b9617282e31e85414e7d68fbd05d23cd27f7c9571fde414aa08c735282149f693e83eea8e30f9421f4a7994f251c2afac32306421cd4a4e42c9859e0b24166546787de11041f046278eb6189a54fd467153d0b7e16f94dc94670f642594a03940628cc1bc8a0ca8cb51944ab550b8ec20e9c3a887ed039e542a54bc6070c122a5a7f4d5f51fd212147a14c39a12e0aaa2dad0b5212e16d259ccb39187133861f191568a17142c67055e780520f8caf3845298d74db40c58c6aac270f8c6d64dcd9b9a15d46ef515d87320b2a45ac02926de22d24b3c96716b541b615d915d06d9307e5bb8a6a983b12fc4f94a9f99ce143c69e44c3a0da30742618a9e983b41b460e8c1ea63741bc1b750598fbe291a72ec7290c5934866908e5d0a2e148c6a14a9b88ea41d2261c4c3099e2a6a7d5cfab20b149c6938931aac231db482b51af841206fc8c19306a35700e401f8e7e91e311e447882fca12702d405e8030a05f086c6d0902e92cf011c849881502320daa07bd09301ee46ba290c9670a4246aa678cbf506ea2ff2635d18d26da15d46354a4783c207640dc46e399e2291c3718d18ac1310ec1f74f79a6c235a42074367861e0c441b3857703dd0b7e7c682df297e3de411d8fa8abf73f24af9c6b31f9914c6220853095ab0dd41c68ad48b6b4efc11685b500c210faaf3c8f5087d579658a851d14e923d607088f4ab93047c4df55c583363cfa93bcd5d24ed56d63048140ab4f504425b528fa61e164c947559d9f523de411d8e88ab1f06cc0d681eea9a73e94a6990ea93b7005c4ed557f940e0de4517409981321a4a6a4c23b1a9155be58a839314e942c665a8379171d35361eb843b08663532829d0b11555413e829904e8cb7196c953436783de0d9c77f4ebf96fa281c3718b6c9d731b641944ea3966e31142878c5c9d431ba4b1648f19322463215ccebf1d463ac475082b91d7111264788448aac737dc2668b5883d7391c0f5450398ca140c62e4cb78c0e33e2656c38d06ea32b24e7c9cf071a0dd465b487990f252daaafc5c310f146ae4b395a72355554e66a837b1935414e249849520a553d625f8b84a9cf53d41ba927919514f4e39a94e6a10b37b462f507786aa417e8758d12954b2a941bd8ab68cb34d84a4786588893112483b84812109413e82f8499209d19661b6836b0cb24f4aaa5c60929a1551e2e1862aa247170c8914521a356141c2908b88aa4b062c0c95505831613d25c8cb910a122e22434c02910d20dac39180fe95b721a41608adaa79b4f34ae254f587162deaa73c73d0e8a3c92a69d4d3291d25a68e98452925b25a4496851318e1534e9b0914e9f1b3a747f9823b1f1952fe74e82df1d11522e05180eea2f7181c8bd487990f218aaa2cc1050555515ea4790f5229d2dfe79f82e91fe52dde5bb8b7ea8231cf43a287491e4945ce8b982cea81f12d46894b1196224c12a03cfc71e6e067476c52a9a91e4aa423d4c6798ce130455853e3868a) (ReplayFast.packedGroup 6 0x2ec2d69363249a06f40ecc0290d7a1d9422988310f8612220dec63b01ea02ec05e85ad26c6165405a80292bae50bc2ea91c127ba58f41f68f63037a0764428c27d10a116be39a96508b5b447407a863b194e575c88f863b01ea02ec926845307ca30e22bcc35727da0d5207ac0f50b2a16bc2bc85ad223a09fc14d856d0ad649341f288a904d6276c6d594ec9153447492686eb0e321cd4a7645ad81ea18ec2ca83e50b5916be07a856b0b5e18ec2ca911d04fe4ae442b924d148e0f946d645afa736496c80e45798ba203d61f6863b01ea4d8c13f8a870baa16bc45482ab051609542bc85ada23a09fc95c85ac8af350bc2ea95d7005255ec9ee81450286429c2bc45ad8556425ca9740f58c762a1c2ea85af0b5a26dc92680f529d92a1e3b288a9005209fc645829b194e19fc33b934513b643c4543839904b61bac6f74a878d8e4eac135913b1b5e2a1a653c02924d5322e31d93631b6609fa141cc8b0506329a454d45d11524cf4082967304fd4cf61f4804d11521d94a2e940d148e00a413f9675040e4e6c92d91b7210240742bc8a87267959d613f88a928ba59ce31d8db380520aac12b828d0b9636ca454d40d148e531c1f4863b005249342ea91c1285e16bc13f83ed2572013421f806b11524e6c229545d83c65172b38c7150e2619fc4bb85d4a98300a44188deaa7bb1c5438989891bdd412605e83c69f4f0a749144a9ba7de2a6a7c2cfb3082a3eea7b1c1e1030a15e23a1c6370e853d862278f848e8718ec3b391270052493414e87430ad215ac2cd801d1ec61bac3898f6111fa45dc20991ce9ec700a43a1859b0ad215ac00e8767249a17042448f630d52344a7b1d24d0ece00a43a1859b0ad215ac00e871d0b82113c856919327ba3d7613f8df316834f648e747438ece00a47ae8743168231dc3458fa7131242b46d74b418e863d745a047438ece113c014871f267a16048da85730e863d8c7c2c1b5035e251c8c94f63853a113c13f826b1292464a7aed0490ece0a74893844f249a19dc7ae87131ed62e948c98f6304fe37cc9a584891f0a1a6c1644f8589121a7423a89cb22764f644d78f849ec7026c0da81af029e251a7b0c1c104fe276c1354f5d8ece4a143694eb59ec63ad47b084191eb9514e89b8103037d253e975894f233d43a601490e8a763045c6bb51df84d2098c2b985e3073a1532590c607164112be25781eea3133edca298feaa02f405c35c86b51fe545ce8c48448a17b41e41a64fd1820a01ba79ec31d2b91390e0a2804c86cf0d9c8b947578ada15a4721446b8eae14648ef43c38786126c79e43c39fa2121479c40038c82003c001848d08d60f0a58fc9792179206e272931c8f1f0fcc3c7881b242129762f7954693ff29744ff8b1e96470d0c1d34b1d8eaa17bc95e49ff88962c8c22689ff08822c7406987610ea12476303891c9643034c0fd8347298203c6a6887f10f2620849d880f0963f2c842658b1eacdf49340a5566b9daa2f62b05cba7099629ea2a4c549221550c6a1883230ca61612039ce3300e549ae4188de8a27744ec8bb4461807a118493547e38fc6489aa56d4ad075552ae10281fd15bd42ae56f833b189130a6199833b185140f68559031090240f2a0fc1212c1541de29692c48e371c6c17e4f2780b203a278dd23b20724b12789cf271e263c6a0c3c209030d2c9e11d941e933b2ad470a40d9a16a3fe40ef95488127024c1038103273642040c5844d255241da049c09305460d5406c871f089a036c0818b2705fa0af41878ed5020e07bc4ce84e720ed2c9e049951e81b30bf4226802901260cac22783550ee253dc15f82bb061e0c44151810301f2041c0f78b270b361c8c06c4b2799c2429443b94dd2a261094a5540d991ae12242f39072812700a422681032cd60d5407c81072cda0c34187831104fe01340f78093164e0364689566d853611341aa8935926a344ab35c44d06aa33846895669840a07f45585371840e06fc0a1814526e12e5e5ec8693122503661ed80d8964b2c9492884cd172d2c9659284cd2495599e74c816d1e7d57b60338164abb357649e14b9f974e2e7c4a68bac9e2b0c3c78a81ee9cf7330c9378c04957f113c73d844f157d423646c8c968d271a745c146178c2e453206cc69301b11bde32b86f709113a968468bbe9cdf15dc0b68e80802339bc0088ea4aaf726dc637540b9892558c9275239a54a48e29b8d3712b1d140e2818294a03b0a6caf649c1a81640744e055018dd6532e3b487189e273c9c789468d8da2585c346529b922e1c4c0a85213a4264a6a6cfc5990d8a541c6cf4e77aa0255ea73ac5cb2996167203bc05100ed15de73b8e7489e30254278857687970ce41e556658dd637a21b4c0930aee179c1b443ff81060ffaaf6d30704fd510e23c82faa82357b487951498e2a1c4c2bb506ba0d645229f3c21500d200c29ddc2751d1949b604a840ca3ef4eec7db44f189e2103a8e5c6e927cd0a8628b82a09e9f0a447a74f1581260d8c78a8efea0b7166488d5003a82212ea593d44323952c5e39d926c8bfb10542fe4785964e2c5a03bc07700721e1258bd1f7162d13ae27592b29d63416c758823b200559765ad94dc9e1f2e9c1c78b3c9e133c24787477d8b261df2b27c5f32a252e5e5928391071e2e5a2c5c58b1fe2163c7f9458b8b1616247fa564d9bda))) (q (ReplayFast.packedGroup 6 0x3eea0c3c043020a01ec02f8949237e1c0c853909b07d601b464f82a3030e097c9d583211935061e84d8c9f055a110c8538269030e062449883212b5e0dbc975873d09763fdc9ba88711779327e7ad82ac9937426c2a8917504d210fc45085e7055a4dd443892cb14222ee4a158bc49883486c93492248e071c0c082936313951c0e227894913960e743a483991ee2070c13f826b0ad615ecaab86848dc31c0c81590250dfe40a20c0c6e1056606023c5c03d0f152eb646c8478973b335c83981b886ef28cc5ce8bad06ee31025cec6f907222e72642c0e7055514066648d050a02342a603c41d2202020c97f45cd8b9a46022d5cf7f1f5d12c614685aa847f12c424441e9ab4e07a4792421d980e3314642821d047e47848fc43678cae0d9a0c7c18f08f50dc60f783711e7a1222619cd9512ad2dae30485f121652da61a1834515a52cce28f949e96570afcb0e4b1b9c4e023a3a5c7350622324a139c27306f22b243a58b1b06aa3d1c5b58f5d16652c6e3a5827316660d2c6508379099a326a3a5cf6316663d1c1848b6a84e709cc502874b089a2d923a5d4bb21c109ce58d8c9f0e9632841398b651866080453383471ece230a3a5c74b1e8e2dac5998ebd06111d2e7a38b6b166619fca9685af0e9657c258dcb331e8e2dac58d8b690cfe37a4a968e7d0b5e37743a5c4fd29e20cac6f6874a96372c6c3ae829d165603443a88a669cfb00a433f8e7c9d7b16fc1958b331e8e2dac75e8c9f270e2d74220874b298209ca75ec32b1e8e2dac75e8ca1200e299a805c4fd0aa5401e3ae8075127a133c5ae844116c930ce303844116b909ce1398ca0969b1d949994b3398662d341ba8b3298670de41c58c329ec7328426690e09ebb19fc7aacca703e13d1e1c9947c9dd74604acd950c9cf309f47ba4def92be3c740624db3a7a612ca4eec4a513b936b614d806e98cf066c4ff47c190ea1f049da46cd8d3e1b323a7d02f28591d0e1a595cc8c9b138c95c42c982da126c09d42838bba176c80341d9aa9a009c3bb41c383860f5c0ec804501ea00a49268c67013602ec05e80b5050623ac96d82c909fa14bc8e78c771fde447c81083750c9a1d246eb8743277a114c1ea960911b201b49528ded1a9a28c2326c045249a454c3a18452859300a4942941d26420b2423891cf18ee4a1a164c3db00610a0e6d6924d250a1d2463380bb008a0a0c7b08452850736b439a8745038649349428d130cfa319c0d780290d361d3c39e864d03b23dac16487e507ae449ca9f8045036e26bc05d809b01ea0a0c13e85ea8507110c5438b0100da55946a68283149213144f84dad81ea4934b0b8d129a9b1e5c4594cb988a61d042064c6787ae011407a924d18ce4a14b0b8cb59dfa473a633c1c307ae076402280f5249a13f43898cb52c2e19f433b959b1ed61a7434d82c922c24a949ec912b1be637b465c8c67210932e61ba8caf29cd32d61eb8045249a3d720e1c3d703b2011407a924d0e3e44742d784fd0d9a344c7f791cf1872070c9ec912b1be60dd493c8ded29ce32d42668ad0838700a405e80b5036e4c840e18a7919173d1c8058f54987356cc6894b1793b646da1ebc3d703b20562543c43307dd22a63739246913b459485383268b5b02ec78e43d781ea58640ec917686934afc9ca834883b3076417a83d70a5e523c0ec80f505aa01140cc85ad29de3cd47d78fb5135e043c8fa4725896e1c8601488eb281916b61eb852f03b203d4af88045276e523c1e143d783b258f494280f52be249341eb8767224e0bd4a478eea87af07640e080b5017a4a1407a95f1249a0f5c95d888b21be4edc8b287250a2601748fb43d783b20bd473c924d08a6070438f867b12fe532407a80450b5a104c21983d723320fba2d6d24d01ea57c48e743d7817a00a405a803104fa21441559279044a0b4a0ecc045005249340a2814303b2532458b83d7017602d481781b103561c848c988a887af076438f82f1250a429c19280f52be2222c0228efd249a473a0ecc3d70af614bc07a95f1249a076408285ac83b3493407a80452be206dc1eb827f0bd2095c0ec43d78a5e03d4af88045249a0f5c2279425232616b64e583e70e9253b21ebc3d7020a0f9c2d6905d139516b607a95f1249a344a1ebd24d01ea0114af881b7035a050c0a280290b5a114c1f78d4d08660f5c018825503b116b60db852f01ea57c4022924d088a0a6c20481d987de4efc68991cf27a2222c9ec40458b5a01142cc9048808b16b444e81c104fe16641e380170052291c6f98a870032011400a83e3281a51740e0871504fe30e4a63960d1be61c4c014924d096a322c2448cb903b203d4926826b0ae608c468986bf29e532e60e087130e2a5174244827f0052493412d87e51a25322e387872308a6496ca3b4c398ca62624952828d28ed2a1e2cc83e3087e425c3c194770ca64a9244ed1fb0b5b03d4926911d0b5e16b4900856d233e0f8c5c184b31a25076614d81d890631c7cac7909d2c8516b62d68d9505aa16bc07a8cb88b5b16bc418940d223a03d492685ad17063fba2d6c2fd291e16bc1f184bb0b5920c605a80bd0b5e03d4014924d07c650742d6cb831a25076684b889c837b0cd41d340f581ea06f431d80bb017a16b49b1924d036e53240ec88310b2a4704454c453005223d44284831828655ea0dec63b01ea) (q (ReplayFast.packedGroup 6 0x12260a7848883df053c0f74f718516516a7b1c3eb00dd326e0a781ab24a606c40274aa3829e085c5514c4786fe3cda047c14f011e09aa4e0c227054503c6100860701a603c445946198c3252423a5d449111503a60a7934501d2556a37bc14f193504660a78118887b2524a494315829e078414589c081bb57ac18a80dd051a0a8a06ec14f2bd60c5408d82ed0e96311c25886c91ec610f40ea81d7055603740a5443d829e57ac18a811b05da1d2c62384b10bc61b247b19511087a236437b92fd05da4d1464b4315829e1b24176859d25ea1bac18a46f7861e0c349f09068862b053c176811b0e960c0c97a83150ded311e0a78635188d3d8e0a78253051a4bd270cc37b1591379633082fc9bb319ec341858495772a9c1968aba9b7706646dd8ad92b0e2a9a6ddc12f026231126dac019058a4f026d7c14f2a55368624c849b1e8535462c88415264a21d25f6c14f17d93526148922885c71a7ca5742d785ae0b8c7994d37956e0e4c5304d11949e292c2f78a349997053c024914a877b0fb41de4779a68209fa3a4cd1104fd17068ab93bf22090e76226853c873741849f34399875a020c3bc41e38952332a0edc4c11a6d053e0a783e907d636840ed934b2676386411d8d5083b71d240a783e903b6078c1cd839d06aa0d34a6b937705e6580c1cc844d04190e661cc949b1b69053e0a78dd90b8235246d045c1805e17040a7cdaf029e174c7b1922e9b5f053c99d8dae829f36ec0a7803d07364ba41aa82d50d5a1b1c6f2849922b6190432193589ec70e74a2c40b7a64602da790d14921dd332e99892f096ef2ddc26084cd170d31f638987150e712d3e2d88cca8da725dc3694af98ec24a22358c6b11fad0ebe1d7810f027d262ea6c917492db10cc89745fd8b2217f2497c423125d024e9af8092925f09d42c7489f96ea0dec5a747b782ae571a3ccc1f718f9163e380858f13151df63be930e83b3138ca5081d88ee71264339c58f0ce6479c44f4757820a252237dc3131ff11ac686b8f9282d74f642bb816b1d0119c62c1896c8cdf39ac9dd8e9a8bbf04142d4c32b00dd168e13682a28b0f0d2c30545718ece4cca26ad1bb17050fd6064871c85cf4ff41e3801700324a4a048c09111ea1032124c27d0189084e98f90fc82330464a1641ed809204741e385690ada4ecc8c68f5122ae1c1c98f8232824f3f8420c8feb1fc210547ea812707d63a62093cfe1083a3b94024812703da3d8a093cfe11e7e049c1f18fda827b583c87582ce824f1074772930b1ee23fcc24e806d0ae215b42c38049079204f47f282130c863ea40938479291e177c670892f0d3a19ba109c06d2cce3fcc24e82e70656014c1e480370bb60eb426a86ad0d62177c9fa8fa9042604348718f210f321e743ba87b70ee622142d485a307ea19cc1e786fb0491177eb3382e71bb23fcc024812708f2523c67088d9125e024c0458fc91b720304380804515f5135624e867108f2129c46c84d505aa177a338c49d27ea3ea4338810d23b90b9e368901715f104f67f9849d021e190409e82d527ee0b9c7dc84a908d2209c402898f0eae3e227b8c41d212a3b9209ec10f006e05b425493a702793d9e2aa87150a79260e0b689829ec706dc0a4811982324ec49b74f5b8206257255fc1b721a240e2347cabf089e4ad2239c57b08e5151e0f6854686070c0c347473b875e1cea258c5e30961000e2c98002964707f4591499d8e9226727a8c1ed278934761cb95708b07144c68e446f8b0611ba03cc1ed00f11d2e3a2874a9e970184aff43d786560f5a202c0e1080906360c69342812b0254b204f478406459a3c4c2190f113cf682680c49717445c5c545a78b2a169a56dc21915b536fe0148dbe9e4b0e648e644738b0611ca782c02923d53c0e014931a9d7b43947bc40f783da03da237c57508dd0d660148358928b16544a24e27a4a2492a484c90920a50df61be9232920714b44814ddda48a3eb20cfc19f1e963c0c0cd8f5096d709cca6e47a58eaa2daa0d4c1fd07161e940d44d7d8382372a682d00d279933ae3b0875919d533168c0959b0bd532d698b84e30af617b423d9055024102a620e80a899430b541ab4c9b8b3a01ba620c0411af92a96a0490c5087e1cf4ad148a995aa2a923a6c21b1b424c7c03080651bad11be350846e8e77084c9ab47039e0a49922fcc1b70e3d175e30c88a88b9b4704aeb8d3083db040c9b1863b03da17342eb92e70b81175e39d87490d960e6c1aa82f68b9b0c0c2e041eda6d217041cd931303da041491741ed873a07b436382ab0e92555a0f6c1ed2c36097a0f6d61b2616368410d874d03da01bc8c9885084bf466c0c3c043020a01ec12f8f7100f2061a12fc25f04fe06c40d5894707da170212fc04304fa1c0c08290a7237e097c498832084bf42a413e83eb0e0604148df894907ce097c85380290bae0aac135844308960624ad7836f081a4bac2e688a1096a42922ebc27d07d61c0c08291bf1292097c14e8253020a2524135828d0e06429c8df93ab06420f9c84d83ed07d6175c220843f257217e45d5879b111632d22fcd04b096a46044458efd2149175e38190a7020a46fc9d5832112920fb41f5840d08a6228496790c326ea4bac81e94551f71097e13e90a704da175c12b85e904b60aac62088a12756188c975832126ea40f476b8faf0bf2) (ReplayFast.packedGroup 6 0x11341f4941121de45cc45094b0812f040c2d4827f06560a6c5958029111a0f5c305820717fa025c0c4930706d215ac34f8684812f081c081860b0b520a6c014888d04fe2ad40f7904d2736494c0b185692402025c5fa8c01889a45821b4c29b03be0624a3f8369064a4eac0e085551e412ff691e93bf29ee0bdcb1f814506324c9c0f7808f204a062c2b591f728224db41e3920b0892554a5fac577047a3c5a305c32b0052040c2d48bfd2a2e0f5c5fa860b0536503413f92ef1802554476f84450bfd3006305815f1656494c12e890c97eb0cac5fa951697fb0caca794bf5889e526495d85ef068a576a561c44f06860cc45614b999f5e108c7dd4b2d9d3e1a220eec1dd08e91aae88f8573223e1aac8064b23995a30dc1bd8c64953309f4a4481b8943722cca1f8d6e934f15f420e84230906419a4a0c2012a8124de13f83768f2b43842d5442d8a3e42220fdca99068607ec220844b1816250460b42a988860aa20fdcc150f2a008c49b8c1303f6306c3b288232ab21c720fdc1fb085924de2628a98885b24a460041fb85c6286c3ca89370fe2212c0fd8bf519e20e241c5838d17322cb460d81890eca493495286eb0386499c6f4912724fe3054329948f1a9e38ac27e813d0c2247fc58041fb83f630542168c170882302c4a0c2e3143603c460041fb885a305c49b87f110960b8c50d8a9903f61e548ff84fd2a5a2c8a216ca9905c6286c216844310aa302a216c7950ec61d6460a8c1b085a19fc2c0493785c6286c54c81fb0f2a0e9c88b8759182a306c926842d165a1bac1c58deb17e91e8684a83ee8f2b1e544a0844b18291e5660b8a990f2a24dc60a47958f2a1104605479585c6286c3ca8c18885b2ff49f2837b249a306a171c2e3085a113460a87a1069a041454c8343089e305c2628c131eb2111460589a70b7e53ca216c2e3085a4efc54c844d22ae3a0c60a442d8f42113c1718a990686305c1da87f11042113460a8ded098a13f460991d31f4a455c9e390eb18160f24a478607085a0fc490d47a185c61e842268c148f43113c1718a990686305c1da87f1109607f43d08b239836240460047a185c624dc1718a9900463fac74142e385360b8a38bcaf52b622dea171cb232292113488e82e30e2e348c1c885f1088a54f4679471785c62c8c8a4844d1d8e447422287a1072232dc38b47a1a49e1e849708cbc9d8f113c8a54717889e0e4457d834322965342171cec700462c8c8a4844d223a041438b85f322a60b8c222915485c70cac19c937306860b8c5555155a23a53443038cef19e6131457351538eca1a74411806f09120caca9a47179d8e1d94011844d020a333c6008ad906863b2427e89751766208c38b4ec796464524226911d089e4edc5c587ef10e61114763860724125314669514b8be64f0a8a4c44d089e305c57b8343020a008c68f8ded277a2c0427e91491a4e2ecc411954ea293113c4a68cd088e300c42388d6ca27708941df511d840a07f457a4b2380462e6488e844d089e2f5c3b08a8516461fc442581fd06862f548a4913b17b54526227844517aa2f5c5e389a7228b16fc5cb511d889e2f5c3b08a8516461fc442581fd223a2f6c2268bd5227724045dd511d820a547c5d9c6770cfa1c8c33f806f0d8e1afc715834d0a9a1bac1138bb2a2274ef45ec85f3239d2d7e6dd8b5ea2034e3c57a4fd789121ba47eb50058be218b24e3c69d0c3e454c1ea909702ba271cadd4f458eba1aec3cc4e9faaf61d9c5f642838bb617741418f451d3e222480250fda50a16f41fa4f6d90e2067c4ff40c7818e3db47a150e59cd6067474b435fa2260d7c0be8b78a1c7054c0f74fd5944a318496e8c509da73b4c76b45ab8b563f52870d0e11da6108c7c5cff104723e2a769cee504723b4a870cfbb08463b5a0eccee52b8a3f220a7c14f03b11bee0a786fa8da7053c3694cb5829e32d21b8c14f06e108fe0a7823ea1af053caad50cf829e471258dc14f163516b60a785ac9ec3053c7b044af829e12ba6f7c14f1bdd206e0a7881aa167053c9ee509d829e59c26d9c14f1b653bae0a78eea9973053c65c4073829e01ca839c14f26e13c560a78f1486cf053c1b340d9829e0362834c14f283d41960a79154a0bb053c94d4d9f829e367a73ac14f1ce93d3e0a78f4ea0a7053c8a24d8b829e362a826c14f255926a60a789a8a093053c8a548f1829e23c2812c14f2b1d408e0a795c8a03b053c93b5017829e433a806c14f20c93c760a78f1c9baf053c6eb4ef9829e3be2767c14f1d9d169e0a785a6a00f053c8114eff829e3bfa4e5c14f139538060a78e00928b053c4a24ff9829e553208fc14f023d3fae0a795b88bc3053c2f04fe1829e541a765c14f1d953f6e0a794d49c67053c7194fd7829e55527d4c14f28791bc60a786f09f27053ca864f89829e56827bfc14f26393cb60a78f2c9ebf053c7af4e2b829e38aa7bcc14f1ff12ad60a78ab49bc7053c6f14d77829e35da4ecc14f13b1013e0a7804e928f053c4a348b9829e22e245bc14f116d18ce0a786329393053c4e449c7829e271a3bbc14f0eed27160a789c4937f053c4df49b5829e26d24d6c14f135926460a789909313053c4c44977829e25da4b1c14f12c5195e0a786568243053c0904741829e1d022cec14f0b3915360a7854c8db7053c36d4151829e0542251c14f0945)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc60981d1086607b46488b07003635aca4095bb0e6a1cf401481e90846473a0f4c435003607b42a0853f1cb233ec2ca848103d2100c68b41d182562c1c0f68c91047e07442ff85452b763b5413f8bc7179e1334541423f83a215942758c990aae15541b985ed294208fa64cc01b1ad6151429f8cc307ca108c67d437383da13ac2ff856506e6006c6b586610e5615140e681c90e4e14b429583e519f6108c65e8b5d1932332467ec3870f5533ee6b5801b007a39647048e67022612048f7887e83a335ac2a285410a8633ec67e852d03a12c1e00d8d6b03da150c29f90a905e24eac5838c9121b6005c5f28433088235e4609ccd91a1e108c2408e5897cb13ac20685ff23412c1e0f690a9275624c400b82f10ca62f948c686a918262c1c6098d2b8842151429f8cc2982707b4854865327562f948e9918c8843006c6b58423084239825f2c5410a8614fc9698be5086611046bc8d2a97cb15142a0854321d633ea583c40d29f238ca520c00b2b0914a66ea85291b91193e0518a5489cf34ec2668b068037006c6de41d18a8a150c226844116de32fc0518a40837714b40c582090375006e3248c1303da16646a983e921920f8c00a80170036139c3278be503a2302e220852d0815074632481d095ff36ccadd8c8e83a3074439385430a7e5034a7184b515fe1d445284be58df237cc92680451daa2f92327c5410a8614fc3279403249a503425a8d2a8c9f07b42a285410a86355c3428c8f0c9e36cc87690c51815355e2a285410a8656ec6ab8c0b0a65355eadd81ed0a5a062c862939919fa1cf439f91810b7a57dc84b834b0459139e0f690c9003600641f185992c1a4adc17384e70a5e35a4a0695489aa70704609cd7b182607b48648019002a0fa41f1853f1bb6370c3368889092e373c6ea960d256e3d9c2728ce104763d7c6d14cf1892e19b2609c3eb1a95302e2208cfa97eb27241f68d548c9336f48fd81ec88db4c644e48d6282271924089846c90ff16341e0483f97ea4de2293c5650aaa12220f6cc131ad6379c0f68527093a35ea293c1ed0a4e0fa46f383eb07c621fc41f8d631816355a43fcd9b1816363241fcdc30cdb150c29f816d0cda27220f6c1030a4e0fa41f581ed1bce20fc22a848310fd20fe1f185268d6b51bc71d41ed9b9e149c1f583e91bce0f8c35a852707c60fa46ed823d047636c40f68da28d6b358c6ab8c0b092a51bc6af45279b7a379c24c86b51baa37846f38593083e149c41f87fd0775149e20f85268d6b1ad46de4bfd811a022c5fe4be58a8214fc5f2852f17d532de13e8880968b06dc08c49959a8e36746c789c9082a0fea35ace3f196e379c4ca86b528de352c01c958b1b9d1ad672b8de711a21ad46ac8dc71b1d234601c803f1a8d1ad62278de70932150c29f88d12b164c3c3fe883309a21ad46a98dc719e2364c6c285e1262d265671f8cb71cae2d146ac89951aa7351c6f38499007e23446b185430a7e2774ac587fd1ab620cc271931709a244e435a8d53088617825a2cde70072470c6e387f72b161dd44e48e4d1cbe363c5a28d929cbf2654acf4e579bce12646a580391b8e346cac5958c9c9b38d44ca8d8c9c7f379c24c83ed07ce370c6058dda9b8f12942a1853f238605b49c54d1b87f2203c9ea4cb7982635aa60bc0fb116920f62a1853f19b114a604185450a82106c41e85289817150c29f86b31a364c6243fc5450a86305c404887f181638fa43fc5430a7e1acc98c84d110fe38e260bc5430a7e20a4419958909a21acc72b4c139bc2304c6f385450a86305c65b8dbd07d20fac71f8d6300a60f3c4048807105220cc40883fd1c9a33c46e38483092a480472b93fd1cbd371e1f495891cae0b9c60d84251cbd33c62a1853f1b3656acabe4cb787c60f947164c179826305c1f18dbc982f379c6098dc30d6615142a1853f263220244038833102213441fe849d0906125460b83eb020a36247148c659396466a60bc5bf07de37246ea82e71b9d304e6f3803d1826379c24c8c17007a379c98787f70eea306c2118e671c820fb44e48d64983714fc60c8441199d30662a28cbc982f305c6f38593070600f42a2854107ca31949878c1b0ffa399c726883f0846149c2198c191cbd319624c8de69837379c01e88d09833138c6604c179bce00f4ac58e5915321fdc3ba8c171c720f946098e56982f4c644e48c159cae0fb46ad4c1389322342605c3cf00a6358a5fece05010a3882468c5430a7e2342294c5410a7e106c2944bf5a2064c62468c8d1261d248e3b689228ef71bd4a4b410faaea043c3bd4a998b22371a4e4c5450a86549a1fcc41507f126ee3a2873d0e6a0fbc80d8f7706aa01ba446c29d1391182e0ac95cd22ed0da61f6836907d60cac2d4879506563d847c585ab083e46222d4c32b25764dd434f955686d30aac047c105011e16a414d8369045e15a41168015040e3de486e8103088a44dc9ba83c717e90da62d4808f15860f5c563832b26ea17bca8b40979cd63a3c2118e9a811f025c8bb869f0b520a6c3058103040e0cac07c89bb011e16c41b4408f840e41340ef81892bde023c13f43698206182c2d4829b012e554407c82070ad215cc13f9489153248040f78bf50632521204bc207020616a4195829b165602fc30593bf07ae113c13f80970b6202dc0c4818b260e51fc99395d7128a) (ReplayFast.packedGroup 6 0x2ad20e4c03913921dd43fb83c1001607b40e887d903d232d40e441e993921dd43fb87d903da26546fa88db046e38420e8c9c90eea1fdc006800b03da394c6fc87d9046e364c71b8e128393365c6fe88db046e08fa07ec00b1ab6357c65a8d58813f32d4a37899480a7011c08e923b0e0e030a000c5450a86164420a83f907f6200c1e787f70001006e0f68599212a002a006c00d001607b404f847f090a014c07e811323f638a400d8e06813f003404f8827100a03f40e48d890cda355498c83ed1c59072604f8827100a0fa41f5846c81fb209c402800d03da47ec98c8bf51c59027e00685410a8655d408984670212027a070c23b1afd027e00581ed00a6011c0a682f123f6381a029c00b03da4c2c6c4400d8a8a15042a1848100a6119c23280050019014e2a28543104e20a440287fd079a0f3c2ad80fc80370bc432f400b801607a40e48d6b003600f42a285410a861204029846708ca0036006855f2cae0f3a029c01b03d2072400584811ad600f42a28543104e20a440287fd0ffe0f32005c1e9039207b4029809f0016155c0e880e10036364c24d866d107e30520f4c1ed00a6027c005855703a2038400d8d6b0a8a10cc1f381e91b26356c72c816d08462b5a0f4c0530866038400d8d6b0a8a12040f48d9d084632f20f4c3e7003635acabb9583084635920e8c4e30bda41a20e4c01b01c2363424d800b1ad6110472084231831027e04f800b0a8a11042108cbc813f0384087801a80a7038400d8053013e043e24d84931b2d027e6b5805301c214a46bd40538016043c29584fd003635ac02984172af2200c3fb84630392126c04f41c99ad6006c20b800b007a07b4330872f0e56151468d8cbd19aa4fa42238cd080a7002c00d8d6b0a8a014c72784230343110465e410f803635ac08783730a823332087c00b1ad6006c2a2854100a6105c2208cc080a7038400d849b1b1d002e2a0853f0016014c5c485451a0635ac222864f19bd027e070801b1ad6363c6ce85910705014e0d085450a7e014c6618445088628e4671809f09c614fc2a18cd90a8a330c1ea9097180a2b7c29f85451986150c66c91d320fa320a04fc5430a7e33642a28cc307aa2b7cadd8973199d014e6b580530036108c0708d9d0336387a029c00b0a8a14fc5b88053088a2822029cd6b003614fc0058b65084615145b8890f0a862e140d080e1007a0ee41d4809f080a0f542718d9d1cb23904717810f107e014c73383ed1ac906860d0800b0a7e10840e48b64839b4e045df41a1801635ac00d853f08462d940d081cd033a38720e6c0e11e6d06860708d6b033606846cb41c981c235ac6ce819d1cc1002e07081c101c2006c6b585410a7e002c66f84231b3a126c68b400b8392110c27e8199003635ac0f686610e5e1cac2a1853f0a5e002c2028cd919c6339c1ea81cd1c9e4fa42c68382839b35ac00d803d0a8a150c2c88a990be20e0c3fb8461148238d2005c52f0392110c27e819901c235ac00d803d0a8a150c29f843309c607342c88423153245343fb826d0eea118400583cf1b1a55dc71c41cd81c2006c1dc81ed0cc21cbc39587270a7e36747208e2f107e347c3148d228393038400d83b91ad615142a0853f1a06072466184231a56138c6798e2f1b39072629f854501c2006c6b58cc3082e363c24d8cf281c3006c6b581d106e607b427d8651231a139c0f481d10a8a14fc661898709ca03849069403039219443c18683029507260f085450a7e330c1ea843e81c307a429f84e703a2139490d8c9d199e04ac0f686610e5607340e4872719ce13dc0f684fb0ca213940f4853f130e1514661918d09ce0744912873f0aaa038421f455583da13ec328918d03d2151429f83d5198513960f4853f130e151466181ed09f619448c684e50a7a03840f684fb0ca246340f485450a7e330c4c384e709ca14f467384fd03a240942568163212e10fc8548c050f06184cad791cf19c6327434087a513b654645df40e183ce0394070843b24a6552434444e589f6139c27281e90a7e261c2a28cc303da19448c681d10e2a500c2aa84890d3a473a2aac7831b4e052a27dc4e703d2074409581ed0a7e20f466785550c621c4c27d81df0a7e151466183d5096918c609581d103d2139c29f8ccf0aaa1514661883d0a7a0f545524555a47e14fc64e81ed0cc21cac0e681c90e4e4d3ca828ce709ef33f45b244e78a8214fc0f481d1080a337a0f4c1d10a8a150422084051982139c90d90c303d1139e2a28cbd0a82330456b81ed0cc21cac0e6852b0a5a139c6644405803635ac1b9c4170846393a0f4c2731b6d07460f4844103d20dcc86181d086e715142a092b91daa09fc5e541d183d20dcc0f682f3160e151421795af080a43cc0e88ae7262a32241998e0c83a32c1cad781e9085e04ac0e881ed0cc21cac2a281cd03921c9c5348aef1bee1eaa0e8c1e903a210842178545199207b40e884210cc21cac2a281cd09cf18c45ae440583da19843958545039a150c6778b6f15d218c46804373829607b40f4924d2c0a276c20641e983a210842a2853f03d2330a11fc4931c2d07a6219843503a2108441e801b077207b429f81e925d613b42028987239e1a740a8941d00862a1a0f4c43303a2108441e85410a7e12ccadd84b50e7a077c27b84e71a2d07460e8844103da324400d8d6b0a86)) (q (ReplayFast.packedGroup 6 0x1ee0f4924d0ca601ec2b586830b320c748a782d12172009c1b881c304d2103c5f78ed5151a4f6490f437180f61a0c0f48356863b062493c807b0b321a0c0f486530af249340e18d13055a0a8c144919327a24664167407b83d2493432983830ece0c741b8911b0d1601ec93c82bb1be6070c445887129863d8c9ec407b83d2194c1c1911b00f60b4c3b3912703d2493461c407b80320084864807b23250ea618d85b9046600844df4371a4fe4eac0e0431d87061d9c18e92cb24fe0dc498191d705de070c8cc806e86e30c741c1876724fe4eacb1e865304324a141fa81e90d160bbc19381c313810c76329821907061c3c3b381e90e2606d484a911b0d1612241b8831d057a375c4d6919300b201040184371836a06bc3b39193008225748c28371053a02d42218f26870707a4329868b05de070c156437380521c3a18ad0c900324ada153c04f203508de14080230e4507a60f492790dd608dc13e808b21f21544715806e846f1d9489381e9254a523c33f8677027a49e437580290cfa08dc85490db268a48047b5877f00861f0c2588f1e846f07a433b81890dd600a433e924d273608dc71587c30e1e114a11bc1e903124e6c3b2867f0cee49fc93c86eb005219f40e182a72c2e18bc3f241e983d2070c11b806e854f1af44b182a720b908de1b981e90eca19fc11b8315281a07040e184fd224e49348cc960d273a182c1f589af10e23e621b9c1e9020a08fa18ac2370cfa00a418a83730cfe276c8ef8ed50eca449c92692011ff24c0490f431586e64eac3b29127005219f433f873d0e8a1a743f292850d3e06b40d99345138a079c18a85ed0bd50dce0f481c2846f08dc73181e9047d08de0f48237047f070c0374237846e07a40e180fb21f2021c64f423783d209f404590f900dd07b61a6822711ad07a635f8765224e00a433e867f249a07a4a9f81ed0e7e1c4c0648237005e0d34113823f008a0dcc47e805286e7070485393ab065108fe36386bf00521d944898bb32a260a54a6e827108fe09d47548ee0846f07b436387130cfe0a8c11b82ab001a07044ed9282846f19fc10380bb162e4a0a0f6c765224e07a4a9f86c70d7e00a433b867d0cfe38ac3e187230e1e0a8c155802f069a011410380f91dfe0fbc8ec88b7284107a635f8765224e00a433b867d0cfe0d349f78163278e43ac391948f091223a4194400180023b0a0e9c00110d9074600092de839300043d841138002074a087c00110b10406000885281fb05445f640e19fc2353a04fc7650cfe0d2c38d40859e9e0d5200dc4cf13c50036227867f010a587c227867d005219dc387801b010a38aca8a800d12fe0312006c67d0cee006c35f80850cfe113c014870f0ed6153436a8ea9001a16ec64f400d801a1532042c67d005219dc387801b1c561dac33f86bf0daa0a741a693c7005e1ba4806951508961e841f18053815e458200dd1810ed619f422780290cee1c3c24487e50036014c2f5827d011636e494f919280a7113c8fe88b52325006e3b580290e1e122434d801b20fe070c2278c4100dd006e227827d1b72022c87c9192801b0a8c795834c801716544c48584800303f400d8001001605b46a5400b8002021424d803f0a8614fc9c5887e80030004005800d1b120f8c6c6400d8c92002e005800d00a6011c0708101013e002c0f68651231a00a408e804700624d14080946f21a6156464d87352839027e00581ed0ca24634000809f1359040610490d281c3002c023810101c206c48694101801600a408e80470002021c47a80312b2e018c24986b481c3002c02380e10356434a070c1ed0ca2463400081ef013f12b46e14053801a027c6a38d9d020213f40708052820304046ce8441021e365c20f8c188203367400685450a7e0404acb849300a610546614101800236342a1853f08660f546c7841519b103869da880f07f1027e00083e71b190036000800d1b1a0f9c00680011b1a027c1f28d9a813f00346a388d11b26120404f80e102e63612070c1ed0a82150c44b87f7104a119c08981091b061fe418680e0813f150c29f8481013e134a006c00d01fb00046ed83e51b85027e2a08543105e20cc41287fd18fe1192006c00d003700041f38dc2801b352c2c685430a7e00e400683c10fee1ff4412883309a605cc00581ed0a82150c6e78db108ce0bcc0848d86801b002c2408493168a394a000c00100360f241f780011bb600346e7808526322024419809f01fa35ec00585430a7e36c4a3786b91baa124c26840fd801601040f68d7b023a596a04fc0850002126c41f8dda810b006c6de40019bc20fb400040538016363c65a8d96800307b42ca801b001a002c0008e251aaa19444e488071022014c7148cb51c4202147028aa326121a2c31d909c80a7006c00589c9100e20445fe800d1c4a13f40298cf108323624710939103da19442ca83c90016011c8c692eb09da05449848029250a5072029c00b03da306c24b81031b12014c46d8df1046e383a000c00d0002027c07e8493083e306a04fc0010b2200341e4800b03da00e44e487750fee220c1e0841f0392085404f8e451ca61f640469391105a364c81c8151008e11346978b02813f07242d8821513921dd43fb81ed0b2a002c32885850fb2027c0f68651042a002c7248d97011a1794023918d25d6014c23884ef0202) (q (ReplayFast.packedGroup 6 0x380411944e7855a095c15544d38d7a38cc005403d807a00e4735419f833e11b2255c32b09560f5c01484d109a618cc272c69f02b1134e19584ab03d20f5c26886cd02b1134673e95f087af134419583d71fa113461eb82ac895712ac926832b0a5e30e444544aba2ee12ac014888b06560f5c94282a3055a1d9c38f807b0d060c8c11383f4895745dc445832b07ae4934255852f187112b63898715091112ae01482072c5e1c7c942944d09560c9c19293ab038239b494e44ab8052057c96644a195262fea240c51515b111fe2918ad888f746c4669446da97a2d942258b6514ce0d0c2268a0500ea11045028b670ec224f45ae4421ab5e2eb491f436584a60ab20f1c59f03c50c76aaf94b6845f2a9c53d85f31565031e9c8842080a756ec32893ee801b1dac063863b001a42f4006863b00a64c2c01783ee801b0c7413e863b265a4604063869f0c6e1dac792869b053a08bc368800d04e20d945ad923486cb08bc7b081591f5a24248c48fbb083e16aa18ec63b0ed6031c029831d00de0a9c85e431d889e55b2153c3ef04cf16643d040c7818e09c4133844f2ada464a138c04907d238c2133c0c70c76099c0248e3084cf031c8c9863b172a110c13e8637018e555c34d91810afe01043b5844f0052388c6628f3d22723d848259199200d051e21f90970d6d031e31d8147005e1dac06382f30232404c0d58143036e40bc2fc959327f24b14221900709ea11fc14a850722c1031e31d802f00a6031c34087a0818f051c13e863b053a00bc1a582fd1622099c2b4856b1c1607c4ac994870886112c89790ed018e11fa133d0950c7600bc02983ee82bb0b0c17e41478c76113c5f7895f005e014c3b583ef009236e431b82a3159a3e4c864948681ab06c42a3406180c258ca04fc69f174902363ae894080cf014c22783e707ca112c0a38067018a18f48d9829d06ae0d54046933305de24d2046d4dd1eca4414689406780ce051c225805306aa46cc0468fa51a2502360338053028e0d5c1aa844b00520af484983db1a25019e31e8067089e257c1f1844307ca0f9c4b6808d226e11942b9834107c212ac4e98def1376375a033c63d0c6e113c5f783e3028e019c225844307ca0f9c02982a301aa0d5487586a902ba3aa41aa816304920a3c6eb809e82bb2644886847a81ab113c4af88d307c215cc2db88b701aa06d40ae81e7053237445ce42639d6e53820aecdd723c6057206ad63d01aa0d545f08357258e09c4177932a849309c45ec415d84e22f8206ac0171b1603520a3c3e307ce464a04fc0af239d019e1f183e72326112c22183e300a6046403382f313b6027a06ac0af2149027e17981b1008e113c04f40678362011c227806713b6027e061829d01d1019e0d881b70052326c04689ad00ce1124057916280cf12b46354053889e014c023844300ce4c7c9b7901b115a051caab40678886014c02381b103560a9c02788ad2aae0bcc03381e721ad019e227888d1ea1014e029806707ce113c010801907c61dac31d895d172a027c36595930d364494323409f8ed60f8c029802707ce113c5f791b323261afc23286371c56019c195936f003225740c6863b03e20a740108bb70886112c04f815d241e16b414a964729ba19c42808c25192a57e406a8d3c813f027c27e929529ba37b41e19336813f458475a82952c8e125c68a4067889e00841f38bef07c61dac014863b2366464c1a69079063a5854afb844307c1014e31d83e70492110c0298067203622b400695f707c20f8c01490932aae1dac232844b013e18dc244834d21d64a54b06921b06ee3cdc1db921f0d6245642508f948493113c062805300ce027c221901b115a555c00695f707c246cca69834c813f113c1248029011600c43b580bd0886406c4569557001a5814afb8cd704ce0f8430a8289069a12241b28fa480cf014c1f1876b089e00a41f383e50886112c80d932d0d96535c1a586790d0242d43878e2b00ce14cc29e8dd1116206d41ec95ed1e3a375c4d6829d04c609c4489406789020f64458877720324244b1e93cd0529014e1f1876b089e00a4033806300be01a44af931f1bae464c029809f06964b141ed83e5172a11b4240d2b7212211feb238d1488db0bf49fc948720ae55844df4053889e1dac033806300be4c7c6eb9193258a0f6c38886bf08ca014a233c63709111196719896c88c73d64a794447832e07ba210c48911623fe220bcec51e82107479d44059f0a3eba1fdc20b13b10d9e05e804c86c72834b168f1114b50b1633e86770e463daa0f0d48f11cd048e09780e187163cda06dc2ef06ae0bbc07086530cfa1afc0bd80da81c30bbc329867d0d7e036c1a6830d053607a40a5876501c200bc10c8fe104fa16140268123273a1bac3d388b728e5048e01382c504d5036e3b2821902460c34151823701b625e414c86eb28ea477a091c2cf0246009c4d440e185de266482d8765069a0bbc2cc8653043203840ea81e11dfe0d9c1b1872305460fe684a827e81c3416c226830d061e0c442cc8653043235dc1fc84890e460a8c10c86530b321e0c0f482ef299209fc07085b3175a17fc47243f98b32086439f871307c643f21e7c3ef116e0f3608283ef020e03e4222804f202a07ba1c1d5c100dd0dc681f90371d5e22247a9431d801a1a7c31942698e7208c2131c28b04c5) (ReplayFast.packedGroup 6 0x2b249b090f50882091c54a926f15ad038656c80e10e1e2b8421882db021d10c60168ae511be0cac04792bb2aa24dd438d89ed0eda19e490392cf20ee243455184fd15ba1bcc70c86d4821f00b4572870f15c203841048755021e11344f68201116622bc46187f10fd62b8c3c9882110f61db435892cf20ee110455384fd15ba2b5c340966101a610c41bd894107922b2404d928d240247b2087c10f040211344f6410f8e1e2b840168ae50eaa22bca5b88c315c61fcc2df876d0d9641dc3488add0dba043a070c70f15c200b457287550cc2198c571876d089a27b4220820115ae181c38d88b3118653443f480018b7e0384000471b865611a2358c02d15ca0e343b692cf20ee2b6427e8add0cd61ac2388c02d15ca0dec1c98ac908da062415d88a6838b495c0e28af081c31a44365402d81c200b4540870f15c2493423693470fde21cc3b08441089a2b5c38d89ec87a31c44236402d87a219843878ae1005a2b8c2e192bb239e493423681f71e8a1cb445743d1805a4aec38f84fd07a237b456f43d18e561c7c27e802d25761c3c5708761249a5884a80846d15ba2b241398af907a21fa409587e1289e0bf2395c02d25760d5c0e1864788da052c3234727848e45ac54a44ff8eb6448a16dc6070543110456b40e1a39e00b6016924d05b500b60168ac901c2540427f40e188da19fc553814b1b760382016c02d054113fe1508ac9169a1bac0f48de885430a8416dc1e909562b7c3b28ad923a22b7427f8dec85431c3c5708adf0ebe11b40be8b4d0cfe2a9c6dd8ad906fe0a82016c7272c422b74236844d2ace00b47aa8aa6805b2b6423682d52b0e45bc0a58f4305b600b2393c46d0cfe2a9c0a58dbb188d1c460a587108e474a94227807b0b011c3e2d4844b239e112c56f91170fe2212c4ba844b15be1d8c31d844f13da080446f83170e46154a18bc69d2c561dac41183170cfa1c3c244472389022b9238dc60701a635d447f8ae5249a11b22f1c1051b59009622583e907d60094a79806f214a0a747ac45978096433a012c27107d21b442cc83c7002e165c97c8315089a00a4a9187e50882112c2f1802503aa274c2738cc48bc7178c1f486d123f6566c2cb84410eda4be490395f10b320f1c00b80190aae0bd44df8be523da275c29d45e387d2165ca918699240e1b448fd932f03d2178c23645978b2e4584391857f0e351c8e1f4916107d6118c14d8f628b2f0fa41f583e30b2e458238dc3e92be20fac36891fb2b360f8c8b0869d2a92079cb099481038234148fb45e38bc6191e6dd8f34887b009c0458acc81f703ec21e464189363cd230dd2b904fd184e29185111999179e59893db2799178e6148aba8b8f1ebc8b044a98bc6179c2ce4469a576597c9ba43fd862607ba154cb4f22f1078e5ad825304fd002e31a800a806b1a6c2e3955c80671daca674009a09626046b6400580660aa401e90c900123ba400482a9007a00d41fe8ee10c824334002848303c60f8c76e43fd806a002430982a90c36110401e8033023a4fe4a43844507fa3b9c1738ee32a9e125437f8071149d0ff622184452bcd00d61548e6b0013184c21582a90c3600f400280351d3a3a641f194871d223a6c0048809100e20a440883fd1d2611a474a82e70c8d11a63208483095211a2323ce9b1d3a3a5caa78495084a20aa30dd2ef007b00f474780351db50aa6154843f820a4662154c71b005e191c1f682a926fe184a154c105005200cc154919911e90aa634080290cf20f9c017861b131a161421f85e904fe0a64154471b8c2600cc0a64613a11e46441f58edb00763ce2308c6150c22184c9d4945e8e2336ec79b47078d1247ec2cc8d608dab080435846cd8d3e0aecafe944b05362d3c8c046b786862b7a07fd2a104a603fa1cdd3d10736507235acbc1089e2842358c7592b5a59821fac68307e915d62ba856d0462420a338c17d252d19b62ff85e920390aa608282a88c9f0bfc327465f9ac21a2232dd5151bd1193e70d86d1186519264c4932e8c8f0fb436846339e6e3eb416c8f9c8c6331f489f462f814602944ff462998a624ec636460b9f9e052c79a4597aad60fba1a7c7350e7a1d1495389b485f7019c1f740ad80ca02b4ab442f993e22bdc9c38ae6815b0c640ad81630c5e0be41a780ad0c52182c2fd8597136e497c17d8aab18b6131c4ab434f80ca3e9a17cc0ad0c5201942fd85b104660c7c18c92d105f216c4032823302c6182c1a789712ac902b6032956900ca35242ca862f00ca18c436180ac8c6318c410a815b0c5e18a40329093281918c62ca82150b620c7c24480c90016077c18c862f1f4218a42fd82f516b63eb2317c5fb07da01ba314c5fb26fe01bc03290f1022e079c0eb821504fe424c83245278882149a305c2d500ca48a414885bb0b6208cc18c85fb213116ee2d882150b4e2cb206ac0d504fd06e689b82092b7a44e40dc45b9807e4eb22dbc8412566102ca5c95d103dd16b6572891f15b915e657288e115b9157e0a58f368ab71d743ac8d448aab03ec4a345519a0e47e461044f389e6412c1974547861a2cea092c12528291516165865b059d150e18988d68a830bfc17e811f061e0b4a29fc295276647da294c2e91e8112869df8294891712845d78b4b038e231c2454501aa3a0d5a27dc977116e0fba27bc8ab096513d63a68dde89df)))) (q (q (ReplayFast.packedGroup 6 0x349c1bc838b1a4a32ac630867f2a011ebe525807501dd1e5e03a83431a3e1e5c88b47ab86862bda3d3ca6d1509136e05c928b09b6495a068c0d113351dfe0b68e728e9b02c40a5473396321bac3c24639a0ea0b8a005c639001513ce0f480f5201d08360a58d711e6907fe1b28a7c83430684106833903fe113c171844519a2333c88b87f1104232f488c924319020f248ab897483ff083419c81a1199e445c3f88793000207fc16a8a350e9a01d427e87330efe334432a84f31a9a25d40958b5f013639943cd477f800206843bf420d988a00040fe83430342333c88b87f10f26083451a80750e661d3427e87a706a6110c668865509e625d4095963d0f351e9ea9684f28e9b00040fe834311ee333a106c0010686068466791170fe2212c3b181fd0f4e31148b1820d201654b2106cec909fa0d4ca92896e83431d34075820d000201d40fe87a7053a3344b2987f10f2645440d047a785460a0417182ad08961e96000828105c61dfe51a8075068607f466791170fe21e4c22187328e9b113451a4733946a454465e412d817a02d45db40a9825a4504054472f83ee1414613472b949a0d1c4f84727802a007c11287c8839303cc3c881c8858f15ec163826a8e2353d45c784bd170d1aee8cd806e831f4adca21412183de04840c746ab9c0637fa2f3cd0d18bd13e62e585a68917113c24593b889e74cfc669448185562594156443b95163d345f384cb17ad0b961728a7886a74abc2f38d04862357645eb95d917b617bc5dd4303965207ea16fc3450b8622bc1d3872d0d7507ae3f990ca8173489c9e59220816702cc0f58105089a14f47b491ce81670b7c05c80b303d64d9216fc10503d653745928dca83d71134082844f03d62f649de964f239d07ae226829b137207ac67f835704930bb449a41eb820a0d54a7940e5abae07aa063d28503d22e0a058c103036e0924058963706ae0d543888d12816309240588029036e06c402380c3018e15641ab83550e6a36a48178eb8818f031c05881b103561554014804708a603941f796091936435a072c3e301ca011c0588029283a092468940e58162011c061804523f6114c12480c7036206ac2aa8029036e1cd439e8745133a0b7c1a983030286494c07284812bce3c1c27986aa85bf06ac0d8899d0e7a02c402380c3008a47ec22980c700521b6418881ef01cb06c40d58555005206dc02388f501ca10dc0a184f905bd09260d881ab0aaa031c0db92cf001a092422980b1008e0fbc8fd80c327f2321415086a2849302c401481ab0362011c64d804f1b52361c86b927b022e10ecb0783e110b64b1c1a640c784921b2436081b7259e0fa40588029008e0f942e885cb283a458406380ae849302c40d881ab0052011c1ab9147028607bc15892ec816306c44d682490bf602c404580b50c761ccc6518452849302c4124800d0e55092605a81b1135a022c0d585550e4e1cbc03387a10ad24ecc124473394fa0a8a397c0b10e5702d41564727816a328a388c0290362455c0b189ad19351c3e7d2834c8bfb0a3c9df45039e823cc479b8f331e760d6c2fe42df85be140a385c23b047a3ffa241c4832c691c1630a8acc84eb09d463346fb89b20ffa379d48f05f91b560a58d711e6e19c4507838f140119c61c5838913fd19561a18654852f267414b437f86fe19c21d4c73507510efe0b083be8da70e3c63c46b183be1bea350c69b0da516b639985ac85cb0b9464544f19c6613c2239c6a108e510f600b843c8ab71d842ad43d78c760f5a353c0271b6918d62cc9416896318d4258446f8ada11ba351c85105591a5608286948d230b54496466985aa589a2e6d5d50b99198e58f848884c352e4130465583fa542a152c2bb05490a5e14b8ef88c273e5c81141a9867606a22d6c73f103515e62ca90b28a1741cc9cd44af842e367a248c02917a5120632a84ae88ff18bc50b80a7141511a62f7851f08634964a87436ba89a421c35386a311d90b6e0b1913a821f1454927402d88da184c2858cd4800300b4572800115be043c23692b1103d043e0168ae505b60e44540810f06f62b241298a9506d60004a558adf0e1e2b846f6915f1e8e023c4f642db86d600049278ade821f000456f802d15ca120416d810f000252ac56f802d15ca1c3c57089ed06d646f43168ded071a0e443048aa715022a54388937486d700b4572800109022b7a087c02d15ca000456f8481021e0b6e0008adf011e37b2087c02d15ca000456f810f071a0dec3828aa7159237b40c4836b05764dd2087c00113da00b4572810f15bd0a8605e902f0362435a087c481237903861cb81f90a3a17c4802872923910006387844d055a00b457280e108da489c3f5887b0fd244d41c9844d13da043c000832b0e1e2b843aa84690cc21b543858add0dbe0b6c564410f805a2b94070847f08d9000656c802d15ca038423692270fe21ea41c9852300022b742bc85ad0922598a000c02d15ca03842368523244e1fa489a87f10f521134ab389ed0e1e0004ad28ac905b60ab2000c02d15ca03842368523244e1fac43d87e9226a0e4c087844d13da1db43878ae101422a0416d8ac90dbe0ecc4b08001270e0a82000c6610eaa000216dc70f15c24d8487a8726821f0384236802d15b22b9457186630a461c3c5709227072619a43f489610b5a17c489a86df1502) (q (ReplayFast.packedGroup 6 0x12c20cac0e50705022601186bd01ca172ca1c8653005b2a8c3bc82a280470fa414080230b961654072819506ca0544458850d07aa120422386bd0e4e392c03786c30632178c04484f90032011c05e92a90a76114c016855886cb08dc14892908113065422380e50d7a1c9c725806f04fa165414080230b960c641ea85e302a21434458848109f22edc096853b004e4344044808725520bd44338453005b0d94139802d1f8d0d961db8365262912060739470888f06541f680e500de111c3298aa304fd111e072806f0d7a0c8c14888b904fd0f5614080230d7a1b0c072859509a638cc1489430832b0a0401180e50b2a178c0ca906f02a20a4c11b8291051a187c223865122fa06240a5815907da0f520cac3ed01ca1b0c0378195052222e4ab4898900420b4c2dd827f0e9e0bd21b2c3e90aae42420cac5950d7a0a0401185cb0d86039424081e701ce038c06f828b052605444c485a711620d9425b91a303290d9607285e300de09fc14080232a7e0fa41b293730a220f0a1b2c0e50b7e3a2c1b28511a4a60462240c0e500de165435e82810046172c18c85e3088e169c0ac828d090209fa1b2cf35135e0d92240c0e5122e194403783e91f5a2d6c59180b5135e40e481e44478502008c33c9629154626c21eac0e50b7e3cd4745816d05f20fa44d7436582da0be2192c5c925950bc61788686863319dc11b854c86171c444bd42e18c76575a072c6c70b2a0b8422595e105c2112c3638595223600a43b4899906aa4274a4e80e485c30f943638e5084f74c2457f4243a866336c9c384412b21002e07a8595227e323c00585d4842b3ea434241c78b723ce20cfcefd033d065697582f4828f113c5d785f3038d04769428740818345cc224811d112902de38f8857016e15b42d880f51e9603040a382f7206a0bfc18c863b032a0a6c144827f1326011c82494710aae114a0cac147018203d491480152965051e060871f016e15ac07a92e505fa17ec31d814705360a2413f8047032a41220a3d22928d61de2060c0b70ad6051c0609229003e18ec1358778828f15b405b85b11e961c7c0a382d11dfe0084878905504fd051e2d780f5169e0a6c144827f028e4c7cab440c185361c7c07a80c1032b155c10540c18bf60a2413f80b70b623d2c07a80c1135a07bc42b81970dd214020a3c56d0ad6085419280ad121a45da060c019004e008491490f10536030413f40b78b021c7c42b950101ea0f940a384810536041c0ca80b6828f15ac081883b08a61d240a341bd95960de453541a985fa150415e89ad088d05fe014881d02a105560568324826b04d40aa84f3055905560d48ca91492348c2b387f10f262bd412181bd149206a46548d230ace1fa43f086df266e04d410080ef25920abc0aa817f0cc20bf405882f682ff09dc92a4155835232a469193371492159c3f487e125920abc0de87ed0f4604d4077827b025605fc57a90a70e8632348808155138505fe65485670fd621ec27e817e84f729242b387e90fc24b2415787eb10f61b7c07781c109fa37948bf41bd95ea06f452480ef025619520decc5f149206a46548d23266e03bc2b387e90fc21fc43c986df1e6e06f417092c90487072c62641bd84ee2e4209ac0ef14922dec09a8c5f15ea04bc32a413596f606a465480ef1492432c09a8d230fe21ea448d81a0826b03bc0d48ca914922dec86587f10f5205f461d87650cfe068496b84fd11aa04d20d4c1a9037a09ec1218d2284f72dec52480ef187e06820dec1a915ea292407782431a4609ec1c88bd52ca606842f787610fda1fa43f787dd226a21cc0de8927257a52d4b2c81fb19e61cb415782bb14fa323410d830a84f72bd40d482431a46292410080ef242e1fac43d827b034223242f78d170dea50d4880902884f729241218d23005e01d475982778bde0682121c6eb1bd506f6123825322d607ea0d4c2ab01de1d845248af504ee2bd462f833b035209ec0ab80ef0ec229240de87ed0f7a1e8c1b28a7d0436089415689c300ea090c095812f0b7e2dec0c494a30cb2229c8c085471b9909ee57a8d0f23a614420d4c0ef0ec2292457a8c5f067606f43f587cb0352343c1ea824704a62f541c48511138e1d940d0914d014a09ea1eac1a91a1e2bd4288879b138e0f540ef8161211a3e8a288c0ef0ec2292413bc85519e506a657a8c8d02aa03bc3b08a4918be0cec0de87eb10f61f2c3f687dd246209dc5bd8075035109de15792a51a46179c2888d1721ea09dc82045119192068213bc24717aa17c413b450da0de460226dc1e9194e196a0bfd49f034103be0bf80ee834737a438f8ca72a2905fe0bf81a10f56068c5eb844d1a3e253428693bc83470b8c14085a282ff1eac5be81a1089a444468f40a98dba1d640fe817f0726144405c88dd09b602a40d140ef95ee292c1a181a10f322df40778d1f0f2e02944a693bd17ae14362798d2681df1e645be8a4b00ea0d0c100924d1a4e1d641d387f10f26143407747998342292c05187988a1b292c3d887af19ea0d0c1008b7d249a349c3ac83a70fda1e8c104809b00ea00a40d090c31a3214341bd838d195631848f68189017e04ac0a288f521c6270a286c2010eb20e9c3f887e70a1a1b74955841d25aa266a3d8ca4b014606823d7c075040245423ccc343149608043cb87af0f221fbc913839f0f32) (ReplayFast.packedGroup 6 0x41c081800107c611141f48105089e03ac10e85c302a633946638c87223230220a9c4a72a9203640a988771d0a3a4488594b7101a1fb43c687a3015605d40cc853d21c915268a6854789960682168cbbd089e0b422a0c4c5197d14061f4810519c20d546d6846289b711342278ded161630846838d4103fa51b4939448b889a113c0008ce3099603ba223c445089a111c00089190c0e330c2658cbc888f0fa4029948727f21b4408185f30bde3b94212832b088a11346f6842112320f5458744218c0e1824ad443d59eba14020a3c44717b1014e226814705360f8c1f480531ca21134082821588c6344a029c103028e09fc8648017002a014c02283e9089a04143b282151dd653ca10ac7650536036c7f0826b0dd656bc9d74147828e041c07c810323f6014ca0681ef031606140f483e3089a5834a07414780a60f8c222844d028e085433f87650e662c6438e902d084214d210ac44d02060fa40828bd91a2633848904147828e47ec2268105042a27fc1ea84fd1e6e1aac098832b1f310f5610a89ff028e040c8fd81050efe3cda10ac147020647ec0828f3702da19ba0a3c44d294e11140008215028e13f492741478002014c08191fb07c60fa42268105089e4a1426d8a2b07aa585c0a391570915136e8fd8f3700a6113422294a7000208541f184db0cfe14441aa44db889e3f3c80888fb1e4629a210ac44f15122c2c47d8aea80a7113426d853d042a040c8fd83e9020a014c2a092631c4e132c6be454194561aac1964053842a136c2cc83e307d211341a9853d00a61e147e34053889a014c288d1570696344a029c2a30206113408283550d7e19e411b8e2b0a22014c37a949b1f8d14468908912842b136c2cc844507d21134082844f0536144410a86c521920d4c29e8daf002a0d2c11682948a23136c1f4844d020a13e61a9853d23ed13de34e8052842b0a6c2cc8445089a113c3b8821489b7040c8fd844d29c6040c8fd81c089a7481c34f800b25a1007e2b284eb081652842f681ef003e009c33144b79e26269c83d44b38c122462258c5ef0861031e26d80c6891734cc2f98be085a3185c34742c7858e411c16841919b7e4d840c685cf0321111eaa4891282ab0554191433d867a2bb21ebcda11e7212747ec43b78a4a10c2196c68f00010c667ef8fed083a3b8a178c3392a6509ee021898121fd090ea848fbc832b3a3473f82e91d3905962f489b080ef01dc5308333165d01de19d832d14c5015e60e89fa806f2ba425f8aec8047008c2268d1301ca1654011863b23824f44222844d020606541f4802907ca09ec8e7803704fe222c2ff8364806f2f6443883d70915002e02b82f1001600dc1f483ed01ca090c648816500ed090e12180230c7612da03bc05701ca1654011863b2382090c9e884a7006e32449dc807680af0bc42ca8023006e0fa4980805725d64c2421791ce80af0bc41f48037260203942ca80230c76470412193d100ae0f9485484b503be12cc39e836f034209cc9ad42f18486015c01b802907ca1654081804721ce264c86984f68487015c005803707d20fb401180e50232337404b8173036f2e6476b4165812e05cc77e4057801600dc1f480230c760f942ca91c101ca16fc02b8d13036e0fa4011863b07ca16548e080e5094e05947d78f7b1f763ec42a48ed682cb1654011802907ca05920dbc5bf0b2a0394011863b23820f941f480370016015c01481b71a26129c03b816587ae09ea03bc3e907da008c31d83e50b2a47040728e8b1f5e3dec7dd8fb11f6e00e4885849322062d1a02bd24d089a110425882f12612015c0db81ab2bea059405a89d3015e2d8c1214057a49a430c6478cdd08124c02005c02907da008c072806f001618ec02b82ab050203941f6806f04da008c2ca942f006e0fa401491c100ee09f4023843d1326111c7d98e8b1f5e3eec3e08f8e80ef015c4ea863b055603941f6806f04da008caeb8595285e00dc1f480290b7e09fc12993ab076e3a2c7d78fbb1f5a3b5c6fb894b17324b0c2bc88f90ff63edc2ec8863118631ca02bc0e507da01bc1f4863b032a040c2228779000217fc980403787da008c31d8595238200dc18c9244806f0fa41f680230c760f942ca91c101ca16fc7458f3502da00dc7d78f7b1f763ec43208591078201dc07787f7270e015a18cc3ed0b2a008c31d91c101ca244432f8319250a134c17a962489a7039401185950cbe12ac1f4863b2382194c63784d32122523c4ef94db1115134e4c295fd03790c6607280230b2a0c6432f44b78d4a2ab2121c44d048512c6926939282cb2fbc4af81651ea10c6631d8318888f18ec01180e50b2a575c8e0874a87ab07047b643b78c76008c07285950b9a222a1c1c4c1099a294a18cc7130e2a25dc556419581ca178a011c63b004502260a586aa80e751440988133167900b654b93848047008c01685cb0e7e25140ca402d80460aac072802d011207a4a60864707d201ca044c0e500460aac082802d1d160c64044838323f63cd40b688a91f590e0e01182ab063200b404480e500e624247d640738d7a1b0c0728103088a01cc9ec408981ca113401486bd0d8658a471983e901120d9608193d8811300040d084cb2bf23eb2016c0230112056433c802c832b1de40ca43198052008c155819520de054418c865315461de218cc36d088a))) (q (ReplayFast.packedGroup 6 0x5da0f9c217098a39d206cc0a9089e023ca4c80d903e624542678b9283e7133c6a240d9889e29cc48a8b1281af39ec3e79648815302ec14d844d01ae02a458796530fde21cc3f491350fe220840298105184a0eac2228d0b2176339c8fc83f1020608ec2bb40d78152023c22694a70176035c06c834314e200041c983b681b31134a6886070c120a6c2228c0c81af1114054808f0bde0004b2987e9226a0d0c06b844d294e02ec082846d19860e4c30388c3053630148d691f9190608ec06c40eb8bde000206bc08f015202ec06b844d21be529ca5b87ef10e603aca6885ef088a5922075c44d294e437ca5b86070c1203ac14d8c2281d71fbc43980d7089a111452e8cc281af1134a538d43115e181c2228d0a8153113c2268b0b0686113422780bb04da03ac585808f171a35049e787f10fce1fac43d87a9015234e43f49135088a341c67180d7196643d49b092031841035e29293cf0fd621ec3f887a9072616841d9841d0536136a05dc08f089a113c05d80d7087635045c68b0b072e07cc3ac83a50fe21fac3d487cb088a341c8a68ce316c2149468e94131a72091c9b08cb281b30d2c75340d78176023c226844f088a4534a53926301b2087435b80d708d90876931821d229a10c447d852516e1087668588fb19cd03665448bcd068654ea06bc385198502ee06c80d7011e02ea06cc08f01b229dc2658b8081b3023c06c8e271ead036606b84cb0342146c47940d7811e27fc06b8a8f068637b428d8bc481af023c92089fe81770e44059d24f0a3a1464236408f8166023c7e840ad8d921b042548f88811f02cc047810305460a04171820721024e6c0c592a900a60f0a047c0bb0166081c02980b105e60a8c14082e3011e1c7c8c18dc1209d023e0a280290286035c2269025011e0d2c0b18d12811f0514014814301ae06b427e80b3020a0a8c14082e305da0bcc05d808f040e014c1aa80ad01b239dc33a85ad051a1bda06cc44d1e06329c6e08ea4815b02c41aa80ad01660414151828105c60bcc103844d29ba4484a438b97274a4982056c0b3020a0a8c14082e3028a00a40a180d7011e081c029844d1eea19d406c9025015a092206cc2f3028a02c40df8f050892062c112822926da09bc1aa40bb8176041405880b305da014c06c9301131619d4179844d043a09265ec891307de0f641a5826e843b1134082844f2a26235c9fc832c81b302ec22780b301620a8c14082e300a60bcc176808f040e4c042f0898b214606fc28580ad14fa10242718e768177040c0299301088a44c2059c053017602cc9cd818b01b2186c9804191958e0dec55c40d9817602cc9cd818b040e46dc92d8053017e0a6c22689b901b2068413f92a924d241d46f580db06aa488c85240b3820a02ec14d805301d602cc0c8821d011e092210ec26d03320bb413f825d1db23f247df821d1d190976a428f08849306440598105017609b40cc805301d6409c7538efb203e08742119028843b49c405541918b7e02cc05d829b00a608747848190843b111405d85ff04fd0646226844f03420004a5584cb19c652b460241539f563c240d040c7820a53ca059c0bb04fe054cac083e5053611340c880c7038609240594191888a17fc082815307ca02ec103829b00a6113493e930105da152410e4153888a00a408280530176390c07c8207017e0a6c226844f0322002c07a87790bfe122c8ab90dd077e43a436d853302a6097423782f7260a1bb2237c2ed06aa11bc486421d800208740d0448b888a02ec103829b089e1de42ff81910052014c226808f0a02122a2a4d239230514062278d130a2239d458d84c5a0de49a2245d3d922c110866578ca887ab45e42e64191820a014c1f741578ef24c9c98040b381660d540e14153805209640c840d9838626e2029c3d507d2014c0a9815719c20f8c280954903ae131422286d10656521c082854908420a6c06c951288431134082844f2a262684245860708422ee22a4c10504da19d471e9512898b0414227951301b20a6c14486750875055e1f4805302a61404368832b290e11142268105089e544c0ab89a11602113433a8bbd0842122ea688141294e07f49538702884311343038421129a2f420abc21b020e03e4368832b04da0a6c35881ef089a13140ab80012956122caa58c02898b11340bb84c529a207f41028b0e898b181c3048c1082ef113c5898d35098a35020abc177089a113c4a685491a5a30842a88d071616055c3e881fd26511526226842129a20504a5381fd06f60624568450180a60fa480783d58a021522196c44f2225054e1f183e9020a054c1ea854d2b760cb40818877083a10948a182e705290cb61f183d50a9a55240eb83e900a61a4c368844d089e1ac4140829b065a453426582e28a9b14041eac3d50a9311346894541960a4b043dd43d582a6014c1f4844d089e1b449fc9487160217bc1ea84479a2a577cae54153889a45840a9800100a60fa4226844f0a021a4c2a44153889a054c8b04175980639ec937854082a7014c1f481530d2614020a9c1530a02111c24541538536041c670826d0002014c1f183e9089a054c11d81750da2521caa480d903be2c9c0258da903423df41b7821d899657e20bac26d0536054c11d8ce126ea014c226844f2a420d542e18f591ffa33b4380870a82a733849ba844d2956) (q (ReplayFast.packedGroup 6 0x74016844d089e03bc17182f10c12447404a808f1185025659191ed119d023e2df844f01de0b8c304802d05e20074029810502824e0c3f88821088a0fbc0d083c90bde490c67c401d805a023c1ab80930536023c04a86bf0eca024c029810500520364719801d01b61c74375932702f5036e38984fa81b302540f4802d0296023c06d832b089a048427e807301b23cdc29a95af04e501ce6f68072824302540f4802d0eca014c38e86eb0206228413983d0811f00b409091770126070c04740a980a60d92047c02d089a02a40b58ded09fa023a0b5c02d0c8d048604a8093038600b4029844d020a040c07c81070536008cb0b814b0cee1d9434f869d02b231a47658f35015226bc6f69479033a295a04ac095095611345a68121012b0254aac871e812b00b4226809501521134016809506ae59945aa80730abd036602981031d010256049802d038613cc1ab40938bbe11340b591cf0bbe05ac00085470126036404a84fd0e3d02562ef816b0002113c2268ce3076a1fa43f0802d18922efc1c480930eca03640f68dd3020603e464e80952a9e1ba466f8c2f06f9025629781a119be04cc260929919b2320c0b1809483db177c0b58001089e113467183b50fe21ea40168c49177e0e24049876501b211b40979663119a337a0b5c0d901261c7c10381ed02d60364029844d020a040c10a8f3507a653ac738421581b2024c0168053069a0d5c15187650d3e0a040a78638840f07b40b580d900a6113408281031d0215f4737892a83db0364049802d00a6052c4ed85f903da4c04049852f088a102a0f6c0d9012600b40a580f9106217e41038053089e318c77e88a11b3245d42a1834c82d7445c46087ef10e60364049844d089e03bc1718609075653148a240d9812600b4226844f03da07a4a53821501b205ac6f688c10a3603bc17189ff166e17cc304963882d7024c0f681e9005a052c226816a81b3113404981ed03d200b40a580d902d701cc10b8f3681b3085404981ed03d20364338833b249e3c8c2898a6a81b30854226809303da07a40168053020a03641a18a6081b307a4014832b02961d94791851b071e2c6439980d90e3a254c5cd8979058a52a46c0816a842b00b422680010342085426590aa842b024c0f681e908da0684016844d2c0e085c1e841ed83da11348e741ed8242113c0f6821d1bda085428d8b93099e29ca10ec44f089a34fc226844f1616133407741ed82421114330844d03da08749c187ef10e608a42f9953b0c56170c68442298ec211345448be903fa0b7a10ec1ed02421114049802d089a085c10380f9043a2e9c5448be906ea131c5da8bdd254a256c0b193f2843b00b4226844f0be60e24b348628842f19c478741ed82421114049802d1bda02ec28d821503da40b458c4215824237b405d84fd088a081ca2941ed840a27fc47d8a69099e2dca090c02d22ed036653d88f314c102a60a58f3500e701cc38b409590623cda049c5df005a02543c2809307a1025622680932956000404a844f0342132c671914d088a543c3038cc2812b041c0818095012600b42268377230613f41c4937c812b02a4049802d089a558c04a40a9805a11345cf4095ac460e4462740939fa202a4014832b089a00b45cf81030126014c04a9301005a0d341f29157088a113422785e10bfe24343778a3305a23f2a04ac0d90206014c04a8f1681b3040c02985bf2602025622285ff005a0d3415180f900a6041422283ef01b20f3404a926d10b6059206cc44f054600b42d981ec815302a408180531daa262c98040a9820e03e4016834d1e2a19d2049c357005b00b406c8093015219fc06d966c8127040c06c80a9005a19fc1aa80d901260414029804d089a00b401480a901b619ec33f80f9020e0a8c14082e316063e940b190eb044a048206cc10501b201ba0bbc1a1000204c423640d9805a002c06bc053020a0a6c93e4093812602a401682f30cfe1134082802305360852049c02d05e63f42047c05302063bf2016c0930206035c054802d0b5e0cac047844d020a113c5a68355294e03640bb94c31daa26849f58b6a82ef014c98040d9889a113c2df83e522ae42945f08d330be621e2049c02d020602a414d827f0e3e023c029844d020a2d3429a835529b6036404982ed13024344135857304623e9434a40d9889a0f9428840d7820602a4016871f011e11342228b4d0bfe13ac1aa827f0152099422780f9020e0ff446b402d820a01bc14d810301b202a402981050e3e09fc27e927d048e11142ff808f089a529c0298105089e16fc06b92bb21be52642bb81730059035e029844d089e4f64a908ded01ad036618480a88177014c081920a816717cc22b40a981760a6c054808f089a113c059875f01b205dca538b8b1bda1fbc4398217099e0b7caa384ff0dfe2a8210bc44d1a4105de06c80a9011e0d141a1956f2bca493a06cc0a9011e03641a181771542490452f417781b20d0c059832b011e1134a5380a90176014c3048001256222f49278ac721f61a7c59593ff0d4e520c1ae890508fa077c0818445073a3fda06cc0a91bda023c2268352816702a404792af02ee02cc04780d90152113c6f68ac322f20aec5ab924e82ef02a4047832b255e37b2059c0d90176014c082958107de023c22680a90176113c2e590dd14fe382c3668b570166) (ReplayFast.packedGroup 6 0x464a10cc0290649031622580c4823b00341aa40c58e3e0874227821926de4b2c374876712b20bbc16a863b018a09f414e826d01f64c7c006811d223e148415c905f045a540a10ec00d06ad086638f844f29920864058963d00f6493400692cb0dd21d9c4c4928506aa0ca48d994ec84331c7c96586eb023a335c227807b001a00a4151821786ae0d548b68dd8842b1bac965420780164be20f6c357038502e60fb88dd01720e4c20e92568327148ca02418fa0b20bfa0c5cfcb07d63a341f48fc903163b6400e818f0f8a064c31182ab05024c4411d8f9105123df20c7c18f07d60fa41f18fc103163b647e48e8d10161e0497995c3094e3f141738fc303ba107437d419387d60fa47e4818b1db20f8c7e0818f0b3e16243e2885f0b8a537435695f321920054318823105020a249888f90831f062c76c8fc7084a063c90083eb1d1a3f1c0f6818b87d2012400e83e3040e3f1c84a90c9031e3f34afd871f0832125437f8d291f8609c4197818b2c7a064caa48446840f4c2c7e6801d1f920fac74690950ad22d1479b864f04764cd47be84f51f39063e2cc818f1f9907b60e0940703da3cda0f9c075000107b60b68746832711040dc418f892a06820c5c0b11325061e05891a482e70a24155416b803a31920abc16d1e6d006e0b5844f12924e7c00d844b08860fac0ab93d91dfa17fc20584fd139644a427189af1f31055e22591cf0c7a0fb422589d122c103a667281571471006e00d863b01d105ae22181c30036112c227806d07da03a40b9816b00020a740c38ced1476303c4cd41878eba133c0c98a3882d705cc00d83ed01d20fac1f384430386112c227806d12920a74793816b11b2061c20693491fde359c172418780524f6420988eb1bad05ce1f683eb08961dac4e8829d265a003434d922b0f2a4582074c6370c7a030e8bb8159230225e200dc0c3031605cc00d844b17d21d74227806d25b2110c074401b8186062c0b9844f030e006c50b41878886030c0c5818702e6112c0c793d117c1063e061818b02e601b45d7818f033b080c62b9150831f2f3c2678a82818705cc151844f031e25248cc818727a2062c445844302e6112c0ce870507d6030c2ff8b40833b01044384193927a330a0c7c8a3031705cc225844f0ed613442e9844313a200341f586d10cc20cd4489844722c2062c1c890331e11062e22391610bea0e4449492550dbe10820c3c1731eea112c73181752cd505ee8948be082e705cc227937f053a398c4a482f524564b8c13f8573057609aa0bac05d0ba61dac7754173889e00a48cc8949053a05cc4e58043030e494c17b805f02ea228c2e986d082eb00a422195cf08e634bc16995e32066486a0b9c3eb05fe0bd4329800b089e46640e1844b005205cc3b589d1001a183c5ca9181031e09fc0e083e7131a469c8764173853a070c0ba93d10896113c036817282eb0bfc17a8653089e25248cc844b11160b4c0c4926702ea1cf422192a7081a09f45a0417591160a740e1844b089e01b41f3816b0e4212e20b9c36902d7267c2a080d10985055ea4a89aa824342440d0410784fe0a8a082c60d0f59040e311887127b22ee435a88bf178503e6357810081d3285449e8bcc81b70d0c9f140d981462fe206bc1f70add031e3b483f50e3d02ee4ed80e88153080449f921522a1024e31982d71e6a0b747cd408f8932135a029c6bf0d8a166425689892c0a57dc2c2402d804e005c56682550559008e155801d820e03e4054801d031607bc049802d01760d3414d86b106ae023c36280230206014c082951310ee031c9808423084a3f4c27483ce818f041c07c80a9003a062c0f780bb005a0d340b18c008177023c01180d701250076049810500a6023c01183ef2b02031c01680a9020e040c00e844d01760364299918312123f1a06cc0bb003a11344b740bb812600b41ab808f0d7e1b1405480d909fa02eca5084f103250366195808f0cc2024c14d802d089a113c6f680d901b6593458595311a71036e6f685ef01b62a74558838d2b69036e1da81fd0fd6534443d872920e10366049829b003a11342278d3d1a82309458783b50fe2208422292751a1500ae72e802a8153023c0118093020600740168053020a02a40ef80db16b632ec06c94f306ae0d3435f832881b7036c0478023049d036e029808f0046041406c80928153023c011809300a6041405480d9ab020fba054c10701f207bc049817b011e008c081801d005a014c08294f329ba0d341878b5b2b5e4ae49808942811f02a40499581020a014c04783ee8153041401680a906ae024c1a6869f011e0a6c08380f902060074029844f01b607bc1948cbb01b2537206dc02d0126040c14d80a9069a023c082805306ae521c00e844f03be0c3ca6e836f01b3055c48440a9820a024c14d808f00a649f2047c093005a023c08380f909460a6c081801d00a6041422283e501b2086446c817b048e17fc06e80a922ee0564aa885d10b960b1c784857704b205cc45440a981260a6c00e844d089e02a400094ab19d64a8c0ba40d9805a16fc06c834d02b21114049829b005a113c84c817b0bfe02a40008c4b09662fc206cc3e5012600b414d844d22ae036484c85370d3e0aa206cc02d06ae1114049808f0536040c22789db03e609fa047c053011e2254081801d089a538a047c1070206))))) (q (q (q (ReplayFast.packedGroup 6 0x110c1e641a78e460f642108389066a0e7c3f487e105ba441c374826f06fa091c0d3962b064a13041c241a7818a0d5c89440a788420e2415681f7073e1fc43d4826d058a13f40d380a706a50b162108389055a07dc1cf87ed0fb61c7c33082ea852f062c7df421f88420e24192829703d20e742ec83a10fda1f6c10f82dc852f09b42f3425d8d3a11f2114c44306e63f5c8e58520842f08dc01141c78eca1c720dac2990045067e75d83eb1e2d05ce95d819e82c7000403a82a8824b14cc88f81730a6904861488022818f53242e64063818e493407d80c70882031c92680630cf610bc23a848b0ed24c2c33f82f301ca031419583ef28ce22dc38981212122015a063c67f1a26018e0628231018e0974177867b0d060bcc39080bd016a09f409290b9025200840b1806307ba0f7c6eb913901924feca6485ea82c742e42ca84bb0dce1d1494285eb1bae15a489c4125818e02d405e80c504ba19fc33d868305e604944bf94c900460d542d08227044a03249fd84710bae474c89c412584ba19ec06382ef0e26049438a81b5052e3e941b640c784ba058c3b4848b05de19fc17980c70e2619141148f4f1ebd065e8d581c6818f09740b18769196e0314063871d0ae60bbc33f82170045058e12e8881058a4d9c177867f0cf61a0c06280230c2e3e940b1820b051e089c4d684f327f6065c16785d68c2f09741b6c67f06a90b3e20182aa858b097417782c484bb0974162807b26ce194c167888104fa4d84b0690ea858b1bac1b692a5196d09760628023069a09749b3939d02c60b3480c9351058909760f4807b059905ce0f48c7680af097402b40298052186200ec01d02e5029e00e80a6842f00a410b4187803a061a12fc01d04bd03a600e80e8815b00a405640538052014a05dc01d017500b600e802c818f00a40634129805204a2307c01d132d183600e95be8bf700746d245f9803a1caa09ac01d026907fe00e81fe8a1b00a428645f3803a1e9a106c01d0419179e00e86d48bc700a46ec45e1803a1aea2efc01d12d1176600e8f48801300a4004439b80520e6a2e3c01d0b8d0c5e014831688ff007423f4575805215d2019c01d0065175600e940083cb00a40f242f9803a0be2273c01d09cd0fee00e83fa88a300742284061803a0182162c029058901ee00e807a8b9f00a484945cd805243f2238c02908e1172600e8fd4839b00740e645c5803a3dc22ddc01d1a2116e600e89d48b6700a492945ad803a332a048c0290121169e01490828b47007464f45a1803a1a8a2cfc0291d71165601490028b0b00a46d94583803a32e22c0c01d1e3515f600e915c866b007419a4579803a54a21b1c01d06c5026601480988aef00a46984571803a584a2b7c01d2bcd15b600e8ebe8ad300a447a4567803a1b8a2afc0292c21155600e957e8aa3007481c454d803a264a2a4c01d1e79150e01493988a6f00744e54057803a015a291c01d213d147600e8a02854b00a41524513803a28da288c0291f11142e01491468a0f00744cf4501805241ba27ac01d143913ce00e8f2c89e300a472344eb803a35c2271c0291219136e01488ea89a3007491d44c7803a232a262c02926b90cbe00e832e898700a441144b980521f92259c0290fbd125e00e948c8917007498f447d80525072237c0290f05032601480c888af00a436c420b803a082a229c01d13e1113e00e89f8889b00745124449803a287a222c01d1459108600e8a26883300744f34031805200c2204c01d14250ff600e8a1487eb00744f143d9803a28c21e8c01d13d50f3e00e8a18879b007452143b7803a27ba1dac01d13f90e7600e8a58870b00745284383803a28fa1b8c01d140d0da600e8a4e86cb00745174353803a28e21a3c01d14750cb600e8a22865300745144325803a2922184c01d13c90b9600e8a2085c7007450042dd803a27da16bc01d13e50b4e00e89e885a300744fd42c7803a278215cc01d14150ab600e8a088557007422942a9803a284214dc01d14b509c600e8a3c84df007452a4269803a27d2133c33b27ad099661695fc826f2aa4534813715cd02de00580b6849f33dc1a38ae683b7577458a81db1a51090ea79800b04863a72103c2071245009e689801d1146110402b8cdd049e09740138bab207a2afc9ec85ff225209fc21d80f1150613045e440279e6a26bc24b8641256e54fc32890310032009c296934d2229097607780f127462b9a127cd1319ba007402b84411146153c1f58599212a0f8c1e391fb062a005c79a8371049e3cd4734816d084a10740518ead1d56302c5bb424f849e03bc0788ae6849f12147da4057948a0e0c02b42499da210949aa405780ae27c211fc5070b0658ea118c01d0559086632e8c7a814f18bc0538a08813f1dac037932d23020a7404f4103818a00a4037806d04321a0c00582a30462110c39e86e90e2603241f583e70b9e55744508103044e4ee2118c21900de112c062800b07d608c43ca91ce84631ed43b3848900de006c227870d06361aec17a421980de112c00d857084271d9c2218fd6818b18ec2258767018a0864109930b2259084e17d80410432113c109422984d208b438994f6843303140d781b50aaa003431d821900ce0a9a10cc767224e49348da85af0dca019ca7640c5818a086400d823e8433113c98f8e4b0432019c38f8267018a) (ReplayFast.packedGroup 6 0x15941bb8e8d02c6062c78640c58bfe031204ecfdd013a3f9a064c00d01923b52050c26d068a0282064c4430bfd0316006827e811b0b548f8408b8c8208aa043c0cf01e5019e492820c801b003412d802f001b18ec006406181622054064400d801a0bea012c76b06962e92006c00d004a0184045808700920d5405a811d0a16173c225832b00ce338403590a5019603142838541129a023208ec061004a02c408e4087804a018405885fb17c6021c2d1811d801a4c2c6e2408b801a061405880c506aa0d5c15e91711de60bf2030c025023a00940c5821d0c1a022c440848b009203141a582a510990096006806f232601240308025016a222c17588a2804b464c01280490c76018414e827d018a0cbc2458707247a53cc116832328ca0a945ac4323a1161ae409340618c7653cc191829d018a110c2258061054213e2191d1931e6a3a2c84a816d0b323ef46ca82ff093a2aaa18cce6b083a3a4a18bc4fd04923b4420d903a80b7016c000408d81360314006808d28d22502133c267067a4f5a16cd1fb17b258ac489429f8996102202dc443003611b4225806d05522efc5dc91510f222124267925d178605f45e24059846243d401140419d16096c02c8e8b055601047318f5b0185016674587571c96398c884805b00b208246eb85a10e6e156212dc01b01f508ae7d783eb1d1508a613f806e842f10741ff421384fe08c2106cbbf178a0aa44908381176107a655a85b2838f52fc746408f8d66470c9c4808e8347357480e95b703dd05fe3b089cc82fb01dc3684155804a464a0a8c4e525a1035e069917a819343542cf40c394fa008a044c1a300ef002c06b80c300ee022433e876502a21bac2618ea121220f8c84a90c9018e005c064415180ee071a091cdbb08d9032611889652505030e33e80c3062e432433b84430896005c062807703d21d9438e92850dd61ba42088229063209cc7e340c38cee19f41b9817f018a030c03b81e90eca112c38e92850dd61ba429084c30426234c45082731d61030e03b94c907d607a433f800b0186052c71580770112130c7509090818719fc03b86770cfa4a14346409fa312124c2d540778cee19f43b2871300ee030c1b9817f12f21224715869b013e465491a409f813e5372061c6770cfa085c06487650cfe19f438980c31c5601bc0be84890d3605444bc807703d20aac295855709de5372064c0c30e2619f43b28489097205444bc807703d2110429a84030b6a5372061c67d0e261d9424484b90d3a25e40f483e701860aac29a8afd087e4ada061c52b1946008c27385d70bda566203bc6770cfa01dc1b9821680ef1c4c3b280c30cfa19fc4bc817d019238ac0f4812300ee0e3c5cd8a7a82472204438860a81870324389876509121a74044867f03d22ce406184bd16a9030e33f87130eca122434e80c903d22ce406b867d02a238ac044852b04e654fc06189af1e6a08342609095090a29840518f0081af19fc0f4814a819319f4389876509121a74044867f03d219c41ba838b02fa2d4c26083a0811319fc06481230cfa1d9424484b90d3a1a6c0a88e2b12f2035c0f481550796068404490951102122c800902122124492044c20d22563bec1f580a3011229aa0aac3a902fa19c2091c0c90eca546c0aa867f03d2048c0fdc14b09d63cda091c1fb02aa19dc33e837301de486409187f083f7055433b867d06e603bc23781e906e22db42b682010ec20e9496e87f11042484420e81a082ab19dc33e837301de11bc06b81e902aa0dc45b681a101e20cec53541558716035e06486770cfa19fc0f48765166e113406b838f06f22e8c61b817d08de0dcc62880ef0e3a13f40aa842f034231743c780d882fb25e42448f2504b612e20aacc5f089a08dc1b981fb01de3d1c14f40d78cfe1134064876501ae317ca8d91bc81af19fc0f48b370896068422680a308821722064c67f03d21bac37480c9166e113461b815518be112c077876101ae1fc43d48ea306f205f496b81a082ab19fc06481e9166e1bac61b83790dd2317422685052379032637581e907520322091c907034103260f480c90fc21fa409194a706720e7a091c0c90fc21fa437581e9089616e407783a9242d032633e80c90dce1ba437587130dae19fc0f4876502460f340a583a91e6e08ac1bf835f055e112c0aa855903ae09bc2d3415596922af2091c67f03d2052c102854f0cfa032437486eb0dae1cf43b287630752055419583a30fe2212c16c872f02462bca16cc1e9098651e20aac14b1e6e08ac1af837f02aa30ac55e422b959604bc5a84155855e0b64191815504563baa1e6cb7b0296048c57a43a986ea0e2c5a8437f86fe4a645bc43a186ea0e2c53240d7966e035c61b41f5831655ca05cc50f017103660fa80d8873b164ca6f439b817a390a18bc5d3062d08fe11f896e85b7038c16d43958c3e12021c4c74507510e16136912083c7078c3c2437d84fa46ba1b6c7890aed0d761ae906c864b15ec2ba42eb8d520e6a09dc4a502750b3e31e8466858b52544cd42ad83f207d41fe429b89222d6a137c2270045087e23c918d05f9028623f846d178602841a341a789ea0cec30740298c3a00a2053c421014e0a6c1ca8fcb0bea0d4a053c2dd0842069c156812f014d069e2108389066a0e7c3f887e70e460f6410f81a709fa14bc1a9826f2492)) (q (ReplayFast.packedGroup 6 0x70c00680f3055610cc0058017018619342f4827d019201dc27e83eb01a2455c352825f1116178c0398f3481a31e5485240c98cc2090a061c00d018501ee006807b03aa077c33682ab1aba005c21b8165020d01ee0068d5d03be0aac21b8dd701d1005e00687150e261ce406485e3015226242568dab234e01dc00b807b249a0aac20380fb05ea018c06840fb8ac206cc0f440178e2a1c4c39c80c90bc603a407d800d0aae14ac03b80c9015212b46d591c10e2a1c4c39c85e3081616dc00b831f068243248ca83ee81f71c5438987390192178c22080e9801a4d4c15540c9801a1c54074912701920aac219807701522fb407d8c17054d03ee38a8077015231dc6ae87130e72262425680f304fe25943c3831b046903ce006823081d3032403b81252572034613f966a819301dc63b80a9095a1c5438987390aae068c18f93c88153003421a94a10a560aaa053c00d034203bc67c80f106d1008e0068022814301143064097814e025c05040a78b361da438c924d01f623a4b1087690e321b942d793ef0a61028692680fb2a26215c3b4924d085e532c9b387770dce41d488f82630341025e5a280b1271a1c7a02ec00d18e217bc636405b801a0aaa01ac00d293217bc1a28b148037006ca89402580ee135200dc7011f19003622580a1003602a41a580a700b6003404b829d0c6e4c041f18025219209fc00a84af045a00d2012c0a90c76028404b81f1053a006c017876b014e016cac994870d96009434c805d043e43b204bc0970c76028400d80a9069600bc0068384812f02a4044801b0656029c221809701a2484c06440d187fa2f345f58075285503262658f988153006c01780a70c76016c00680a9018b21dca89841d228502a6054844b1eea2f640068ed48153228c054876f00360d54017829d014218ec2e09157288e46cc2179077109a5372054c01b06aa029c02d800d1a26455c1f19300814f112c8e7844b014e000490e84430c7602840f8829d0036112c0548001065603142a38352818b03145ff80d119910316069819d018902a622580a90001029e00080a7089602a62a38450814f006c006802f0cdd028600d834d06ae1dac31d907900ee028407486150c91028600d83570c7603a414e876b069a41e403b832b0886112c0648001243e1e9426580a70142330c0548ce681d3006c1a683570d3e1dac074844b0c6e4434a238dd1001a016c07988a10002006c1ab876b069a1a7c074863b005e18dc88682a307de46cc225803d29de09b483c80770c46144ca898877094201d44b58c071d2503ce00d834d06ae1a7c3b580e90a9618ec83c8077005e016c6b9923f089601dc29995f7047e14fc2cc93fb0ca60f1c00a832481d3006c1a693c705460d5c3b5863b20f2003413f8fe104d6005c864801b06ae1dac31d834d20f201dc01788d301922424a6e40c9801a016c98040c59336339a050c00108961142033c4510001006e00d815500b6019c062800d27b2028400d806f053a019c02d800d27b20fa400d84631145031600683170492410a050c3e90896016c2bf86d102fa460418a90ec80cf019c00d919280cf019c11e83e900b6027e0938ff080cf016c00d800d06323a6a00dc01b0896110c1f6806d00ce0a7404f80a102fa16a40628353058a339a062c0c908d9028600d809f08da019c14e8443089601b405080c501d203266f6891506c6067466440c5813e16a2050c09f00ce0a74221801b089601b405080c5068a03ca062c09f0036019c036844b08860a7405084fd042a09cc37c846d04da0fb431180e90456145c5ef83bb0ff6218c2ae9028814302846f680e881434ee4af4836b04e6493c064409f80ce0a7400d844b08860f9c1f683eb00da016c00693d9033e228404f85231116437c8ab8933274208e4082406787d6016c00680672602110c225806d001a16a408e406785460a2403383ed07d6006c225806d00b6003445080c5013f05f429e40678886112c036800d00ce21c410e406787da019c0be809e80cf006c23683ed0896003431193b92bd257f408186d300ce3f2405082391dd9031600693d9033e1ae423f823901890476894821c81e711ec23640c9868a339204fc3ed07d6006c22581a10a7a027a062cef11dea1054777405b8886016a02ec00d1ed1016e00685ff04fe032402d844b018a0cac02e809787ea2a0c54488c10be6067202ec0c90896017414f83fc80bb016c01780c9089603140068075012e39ac1f1805b0192112c062800d0c5e44dc02e81bf03ae051a02ec2a30bfe18dc064805d00b6112c1f1811d053203cc2b282d9059e38ac953838905f904760f38146812f003404b40f3889603245ec40c58656058c10e405b80b603147b1405b8c7603248c9844b003603144ff82ad00b603148c980c90eae10342b9863b0bfe112c1f3800d01e646540ba9157118a05ea079c00d0f2901762ff800d04fe0614079820d07ce0fac036844b0c760474064800d039a017410e8efd0aca18f41518eeb059e1c34147831b22ae0fec04989b2843b08745df41cd801a3b4c3ca81cd043b0aa40ce8bb8841b03240628ecc830b03cc062806e823b03cc2ff801b001a08a2079c5ff01e6047430a90b70bca0b3c39a94fd06ad04762ff800d020d03ce06286110bfe032400682a3005e0d5c1a6876b0d3e09844bc96311fae) (q (ReplayFast.packedGroup 6 0x3fe201bc019249a59bc01b91fb031d00de00c806d2cde49342f0807d0ed214ac013808904f62d14021950102a600dc13990a1096e4eda021c71309f602a413f4037803201b4926807d0ed214ac0138089168a54040a98f1304e64edc9ec4027a33e4bac3728718803301b40218027006e006429581e100fe0bbc8e3806301ca005c9808417013e0fac1f1805f0632007411d8f8280ff0bbc8c5807700fe0f0c0d0407f83be0f8c25a8cdc8033025c0218027006e01b40318017260201fc013804300da00dc03180170a5649342a783eb21920f8c00c960d0316105c02f827506323b744448ee080ff010c01b802700da018c00b807f2602025a045ce8101163dba04bc06d249a00dc03b852b09fa010203fc043006e009c036806304fe007400b80770a5613f492683eb00820394062405f9d360274773403780da00dc01380430aae1da492682fd2a02215c02f93670b5a0c3c4df405f804e1da438c86e72a02010c17e808900da14ac2ab924d01e6017c13f4037a49a01b42958027006e010ca8080f30ed21c6437286e710ae0bf404485b901de0cac2ab805f04fe026c9b389bf0352008c04b80cb01ce16fc3b089a312820e0a02fc355261a42bc18781ee806f010c036852b0de641d2013c04305fe010c036852b0aae1da492687130d0619ec01383eb21924c2c1f182f508820054a47806f04fe07a4011930d0b8a4fec2c281ef137a325a013c07f00ee009c445807700fe009c02f8043006e0bd2054c1e90bc500de9268177088201dc02182bb006e03bc12785f902de307c0de80a325b900de926806d00ee005c295953f02ee110427e8f6f0116026c0b7849b090a00dc83383f314de2b3c8ce8b088117123c794407f80be01b4295924d02ee01fcad98077111501fe00b840480bf01b479b8f35002e01dc02f807f2616105a03fc0771e6a01b479b805f002e506a02fc043249a11b4139838f27720dacae940438156010c330807700bd010e02180a901563cd403f806d01160fa43b490750d9e053c0638e812bd1031e036852b249a4d9ca8084771ff642b2021c0ab00fe02a4036808b07d214ac2ab8769249a1cf43a280fd20ea405c7bf8777124617b49b38e81008502ae03f806d01160fa4295876901ca41d4055874523e6405a055c06d0a56022c03f80e50ed20fa438c86e507ca2a6a03fc07f015202ac79a40a9818e032406f8441249a13ac09180f901524b4434f83ca81f313ac1a480a881bf002c04540c981160fa4064800b20e9032604583e9018e037c064815122ed037e4d783d3019301dc97d40c78116039419583e508824934275821500da048c1f485bf0a56155c3b485b9118603c430086090606031c83a8c5115ce04bc5b640c7a91e405c7bf8777059a037c00c825c815702241a4408b80fe05f4045866100bf4934055805f018d02ae05580c7a2ee3cd2055d24d0b7208543ad82de8153085401f8e8b01e205b409b408b80da01fc0be924d0b7201f429584fd0ed21c64a8086d70082022c0a380a921161d6c093862522ee52dc07c87e88153518c4ab408b9e6e386c02f407f81120d5a03ec06d002e02a42d7852680f30bccb37406d804610bc0368769249a1c7c38e86e700f21a0c2f1807d00fe4d9c08c82f523ae089c1b6407f842601f638f80790d061da4940806d01e6022492692b904fa002c14480c707c6228403e81a104e64aec4a7848680fb22840b9407980f24ae438f80890ed21c74372868b0b3201b4079924d04fa228413140798e3e02243b4871d0dca1a2c2cc928500da03cc926827f201a45dc209864680db1c7c079808900da09fc031835680db1da438f928501120a241ab82ef0ab208841aa405f9bf6255a021d24d04c501060d0800108da04c413984cd01920d1c658817e807f01b401f80411dad00fe036822b0116010c79a8fbb07722e6404d805f10e200fc2c883c110021e343cf806d0f1602ac007807f00fa04e40b481670391017e79a819b1f59010e045806d0456010c7dd859126fe43fc02f816b1ef63ec41dd87f70ffa1fec3ba886b10c6263c885826b1f6a129c5d58fbd00f23b5c4978fac80f301e4136858f1f5909ae16a8d90836f0ee40db8405083e40247db416b84560ee402081b6811701b4115808b0932124c135816b208909ae036825f0115098eaf4864684c309b4079425b82da353212bc4a905c109261da85f10239090e0718022847b095c4d842398502008a02cc00100ea09c2006c00d00b1084e0068212824300340904235801a09ba00ec00d0039015e0068056846300341ea402d801a00b2077c00d01dd04d6006813483ff00340ff422f801a0c42116c00d0bbd08a6006843a843f00342e3421d801a156a10ac00d20210836006877083e3003417c41e9801a139a0ebc00d045d075600685ba839b00342d041bf801a15c20dac00d0add067e0068566833b0034b004185801a3ea20bdc00d28c105d6006943a82cb00344db4163801a2c020aac00d16ad051e0068c3c824b0034310411d801a113a083c00d167d04160068c548207003419440fb801a2aca074c00d18d903460068c7481930034674407b801a312a039c00d1625005e00680a9002e01cc29585ed257206d2039c0f300e601ec2978df304fe018c092407b801a01cc03d82ab086e02a4256807704160a140f7407381e6) (ReplayFast.packedGroup 6 0x132443982dd08820edc30386270d5e074202fc11d0df21a24296842d0001017608e80eb0056047422083b70c0e050402f866105ae01743b6802b0e3641dc5b0826880bf0b5c02e876d00ae0f4436f802b023a1d54384889b0fce229483b826880bb12fc168405781e600ac02e90f504d2142402b924f05b9015e0c492a10dae015c008866b00da258202ec02b023a0c243048037000201748b4826880bb0624933852d06fa4d8201bc02b021e0b72015c02b006e0b7428a805d06f60f441c883f500020b7419a811d117a1804304830904a6259414c402b806e0b7428a833507220fd41c68011023a02f400085ef117a230401589390c120cac33083b71eb60c2417f902f14f9017616e837b07a20e441fa838d023a017c05e80010bde24e402e8569076d017e065833505ba0dec1e8838d002204743aa8a9f061218242a9862d1bda210c37e832b226a0404143821b060a57f4169403786f60f441c883f5071a004408e8209000217bc02b8309006e017c8f690c3017e0514134856910720eda02fc0010312499c08e80bd00ba15a404883b710721dec134405d817a00447ad818c806f04741c6801107220fd41bd83d100ae0c2430480010bde08243aa895b006e02f405a84db08ae0b5c48182d30d2e09a436e81d2806f08241bd83d112b60474304839107ea00042f7838d00221d5486182690dba01740b0815f05ae00dc169405d841247b42d9825904fd015e1048189114e4a8412982c10e7e015c4ad829900ca017a02bc0e30b9e2a7a021c11d0eaa0712009c11d05ba0cd44804011802201c4b29805c80231fc43c980130086004400c80571686313c06c844118b1015e00887ef10e601c4021807b08da2c7402b407b80e2004c61f805d008605dc32a407180ba010c009801100320344083839300e21fc43d4807b0146064c0774071802200640688043020e0e4c3ac9543002501760088019156e03ec021801314c230fc000405788822cd2021c0110882004400c8043156e01fc62c404380ba004c1008043020a310c2348c508087010c4ab80130402015c30388ae80871d6402e801100264b3c27e807d01a6010c0098201086201c42f7955080fb004c10081050962310a02ec0110412004c00c805d020a3164554876107220dec5d08c35188606242f780870eda08e403e8bf32946094c453873f069a219c0658750810f004c082820112ae099c18e405d8022006402e8ab700ff313c008801901a2004c59080f112ae0cac19984d31861017607987590026034c008801900ba1d44454405d8eb2004c0698011041201743b6807d065601c4021407d8312499c28694a31e164a9c350812512f2324c2ea861280e3004c3ac80f103e624f202ec01312ae015ca9c801312ae0044100833f2bd2199406b83070136430c55740578eb2004c06980438ea203ea009c0110832040c1a181fd00321114172891d08820cb2008c057089a008c7f780110112558a008c043002247fc42787f3116646f402e801300ae01c403688ce80f34604005965480e3015c591405d80ae421404491768027015c0098ba280af004cb05801100ae01748bb8dec80af015c02e82390022022403883cf088a37b4927837b00da1122038c05d0022010c102915f109e1fcc11c80712ca62a42038c05d0022010c102915f109e1fcc45991bd00ae02240368343115101b619594a304a6056439e86a70e4e017e2e7827e80af01740088043040a457c42787f300ae0b8c8de88b322ee0224b298d3680bb00442648957099614540448ab680af3dcc4ab8089002207e4021851722be213c3f9819900ae46f42658d3680af489c222404381f6010c00840138026040c008807b00ae255c04480d108d603ea02bc0130022133c07d4043899603ba009c0430112255c0098011099e09b40eb4043a88a004e02195630025010e0448fee8027004402191ff109221cc0098057189e0224aa389568087015c02180108027004402b801300871114044804312ad004e3af820323fe592c90280a52182211c4218845109e48b439687290c0e181430190bf0fc220dc3e588190396073c06680cf00e2109c21483ad0b1a01b402f84df08024bdc40b878100ba1ecc15981810026192a02fc3ad00be100497b88030f021fdc3d9845d078101b6108827880bf0fdc3fb83c108b611648c740138b1a0eb402f805d04f208441ad801300da1004409880310d61fdc1ce89dd022901b626f83f710fa0e7202fc817110e10041ce84de80bb1f1c128827880af004437c83911252502a021c4c9089900463eb801080771d8403a86550ea23534746849b019a066c211878a802303a421088b30fe2208400883c907c635bc629843318924c0404d80571a99004621080e911661fc43c987e9226a1fbc439806d17ee08043b0805f008625444aa8ab1069a0d5c03a86550ea2455c6a6893d010e00ec4b880cd0136314c624948b027e0ebc044810d00ba0044760830d03fe453a036c6090fea0eac11d918680bf00bc021405780ea2ac2021cab10842219403a8041807e3a2a01bc69703a5009e0f38f4b064d0066926806d09fa14ac02f95010112010402f806d006e006402187690a56009c044924d0aae2d14195835521d603cc011827f0516165c25b844100ad017e00c8079006d010e00c806d0a561da492685af21a2)))) (q (q (ReplayFast.packedGroup 6 0x3eca708f8d1e7e599c09d408fa90e1db402a855f08822ea41f74073804600442cd848b011e01cc2bc93f1001a14e4477910f2a0501ceafd82971f963cdc7e6807323d21bfc927408f85fa153c039857927e20b0c1aa8237290e1db47af80fe80e70a5c7e48fcd018e023a015c011031600ac016ce9b1d3239fc74e8e870d661274380817110fa221486c879d04721774136824d049621740078f18805709fc024818b05fa0cac01680f900561efc3f7807301f60d2ca4392a7260a3fa4050c9a52ca603ba039cff11fe61c04b3380731166004a016c08910ae0284036802c80570cac01180f1005609fc024818b05fa03e407d9487254e016c0668a7c81f701b400d8f8d164e1acc58a40f1831609fc12080f10436215c21e80a08057008c13f804903160bf4195854f003203e4078802b0eda0154a4393f90d9623c49538fe907122c9c4d2402b80da006c7c68b270d6600aa078cff104823fcc10d87012cce29f40398aef000203c400940f9a6ca15e49f89197290e0d52075c22d214903a610e817505be5102071c04909161834248905102aa14742bc954500b1038604482fd281a166476784c52b7a02e605c916081bf53fc01140d98a3a4e1c02c40d79302443a04fc09f06a9034e2d7859e812f025c28e86551bed034629d80190a69033e0778277014d03369729094818b15e406240cb9dee09fa064c21d074d031e0ab8e8c814b0d0c1a280a4818b3a3487d8e8a8183094c56d40bf802a059203bc63500ee35ca05cc4470bde058a05bc0870b0d02ce4b292348157008c4b280f280530cac01181cd068a0d0c198874500521c9c56240a9811207b4079406f837e0fba019c28d0045009e1298022802b002c2e585d100460f94054807920c6009c53f806f0eda07947c98033002a1522037c023004e0a3c05480f30156082c251942d12c90166652889e804f002c831802d07d20fb40548023011202ac01380b3016e134402d805903fe01ba05bc02301561db41038581006502ce013800b20c600b40548023015602cc1038551006502ce04480f3004601e4005906309fa02cc1f48ac1004603cc04480ff294a407c8158499026902ce6f6924f01fe0642013c0a9004603cc05585cb0ba21a7c0138231047a138c15f814a815302cc055802301e6022400583e900f2528c02f811b01520044165914f0d3e134c44e80b909fa04d41788dec8153008c079807929460f9400580ab0166418c02f80a90966073401940b381560f9401180f30b960a3c53f82a10067002c019805e80df2b049ba819112522b1a019c3e907da01bc005906300f2172c2e880b3072a01c401986568167022403780b70022259413f81e904a617fca148441016602e63488faa816f0224037906300f2259413f80ff03d2469c2ff9429057e110405b8fab03221cc205bc0890167068407795170bde111a055c00b008502a6add91572609029653a8b150fc62b4a051c65709c5027e278859e805b00b4011409d9d3a39ac74d8e950e021234339401b8036537204cc27d0b9e15141a7872680b33a2c3708efd00b1019e7468f0900cd01f603e8042812f08a41298154811729f402d405d86ae03cc032902f1b8900d61168d1280130ce40088261118a222c01a8143028a00240d580b50362173c22b824303dd002619c8011006a051413088c5276e222c04b832b00ba429c84d8337231a008c4b2827f06420c9c14689310e6a1cf406092c500124ae40df405d8672004401a8261118a222c011814502860ac4812845704aa09fa01ac88b06560ce40088261118a021c19b93b70956025c01a8a4701320824ade8ecb2576186c0218d610b32022a01ac33900224edc255809706560bfc95d805d261611e47b783430069026619c80111a26025e1958261118a222c87982bd27a2455cae783db0b9e2592048c2550045021e0ad815f0b9e503203fc0b712f901f6a9b805c80f701ec29b83eb011501ee4b280c480e317442718237248d01b66e282fe80cb2594011404f809e0f8202fc2f72132004202ec2f50126004202bc2fd0021010e6ca803785fe0042015cb1500322c32009c013076a00ac03682dc805700641da8013800200ac134801301720b1a015c04300320ed400982c70002149401583f504920e5c01b811c808700ac1fa8013058e047416e81f708a6145c0218001016602242e182d08087004c16382dd00560fd408e80e1076900ae08e8043076a00ac1848013058e0e4c0759236808700ac1848013058e047400c82dd03ee000428d915f109221cc04484ff05a100ae000802b076a43d41e88013058e00640fb82dd0a3604748af81eb109d00de2dc84308057000487a83d100260b1c1c38453023a16e42344013805602241da8013006e114a015c01300ca0b72009c45300320ed40098011071a00ac02b805d0cd6010c134850912c20cac7fd81a6808714b400c83b50026004433592cf00bd00ae00c83b50dbe010a009c02b05ba004c1da806d8112019616884c908a5004e000802b05ba146408e85ef0026211443d83b300870f4402b8452805703cc000811d00320ed42f780650eda114c02e851f0056015c34e83d120ee1b7c59982691136224c02181830fce1f8422a83610f9a4064392824707e2136c0a2809880cb0b44229811d000217bc3aa802b00ae1d4c1e888931132) (q (ReplayFast.packedGroup 6 0xfbc8ed910f1f5e47546a88fb3150e153413289110c8206f2003cfb91f1e3a2c13f923d050209b41978fb310ea1f1440583e3001e3ec400c95c325e600b40718fb5094e43d49b540058002008c01f80ca800300bc002803b000202c400382d5003e0fbc01280350072016cb048439039900e616a80892bee02c41048441259e56f40d7804f0072194ca47813c80730b543874035811202c400383d7290e5374656804d254e09f4117402586560d440258034803f001c9858044800b00ec00080b1000e0b5413080f31cf2008c1a680a9017a02d4140828f061a08d411284911bc62244104930b2c0a0a9c334819700925062000c00507de000402d8a872602087a000c039004a00141f7803b000e0b5400c82090eda11049679077003e00049a2905329e257dc975942328cd00061048019000e0b54195930100b201ac099800080970064220868907ae033ca894025800a0fbc01d800705aa03cc85a85fd2b2a0c4c06a803b000e0b540548357000a0fbc89e85fd02420cac012805b150e070491c84fd1bda273c033402584121db422081bb1efe216a002c3e3015600ec00382d506ae015402d842b000a014c02588bb23f6276c900814d290e15ac0848117004a06cc0d1808921d90096012904b047e103c74b8f871fda3b8c7ef8f81041e0e62029c055000e0b5401d835700a656ecaa4807703ce39949fc82e700dd014e003806303820224877805b05aa14cc03695f700ee014c2cc84350a8501b616a8fe9175a02e4b224063865604d4aac81c080ab001c16a803b01560d5c00c92cf04121104296805500c6012c6d491fb0176435c0d694870516062c1b7893680ab13dc02a40638656001c16a801904124b3c296876d003e01ac2a781dd00c64cbc0298185051a0a04847819901e6098403d951310ee199c141808080d7068404a8417019e3a6c7f1819f02da4e5a031c1bb03ba3fa202cce7f1e5e08ec79f404d8a523fd2022d4dd16fe06547c6823b05d23cba01dc0230076001c16a832b00720224a6e965d071a0e2c0bd849703fe29dc4378b748077001c16a814b0076098400382d5065604840118281051202ac04d803901124dec44886c50d7e014c1f7819728321194022838d071605ec24b850304b629da024c96d008900ee0558e7904c2001c16a80f300460a0401c8089069a0c3434f822500760fbc07b82d5007622443628197283211940578943008b3f2c7c88d511f8500ee024829b031500e66508006806300e420f849f0dfe158c47c402b8576094c1ae81df114d006e14b8fcb08463b62007d36700920cbc0da400781e600bc008800f05da0bcc0038187003a544c43b959d00363e34321877329c20bcc00e8f8d003653740c3812b04da0cac011825304aa0a2c0158089012e16cc04483bf088e430c220936d0906029a015c023003a095412982f3003600ac02285b306aa0b6c0ed402b8096537417982ed06aa034c01640078022003c17982ed04fe001ca8994dd0cce56747c687d5092a2d1414a4007801e004413f80b101360bcc176832b0046001c3568089290e223c01d8017852e3a347e691331f39001e011828f001e004413f804701620bcc176835501be0c042488007005a006410590ce800f57ec14b8fcd1f3a1264003400f80620044015827d003a21dca6e9513004607a41298255051a005ca7092c30fee200c00780891d9e38ac26c8217228613a427681c107864c52007c01110ee544ca7092c30fee1f4c211804d29de0bbc00794cd013d003e00882ef2b3a21dca6e826d005a06642308355001e0c047d282b506f6076a00bc023051a094c0f482ef003a5374a89827d0656005c04486bf095e16f41e480e102aa1474a4d8a1b0882016200bc59905de21dca6e951300c601ac139841d084a450c00b829480d73bcc0ce8f3f1fca121498a4063a81a169c1aa4031805609f400e88772a26423c136801b1f1a00c41eb94e10efa158ca134031805600747c6801b04fa21dca6e95130656008c12982550062006402280890e3e16bc13984fd083a37b48a1858321620b9ca1b86b303b20c2a018c0230516095412981e9002200747c682fd04fa21dca6e826d0656018ca0681c109fa00c4356834b260a3fa40b88885106a01ac73f8e5b1d2901ae6f684d7164e599a018c2fd06aa0af4036803107c601aa036c3c527be076a031c02d0af2025c1a58e991cb64c14485403b8af214746a68154805b15e40ce8e988057004401582ef005a53bc036827f04da0cac0318073010a3a6c7448e7f1d1e043424d91b901de00ec0ea408580462e541a582ef04fe018c140819704da021405a83ef216a5384a7d866714fa35443789142810b09fc2458579221e21a2039c01100560bbc0168023050253bc036826d06aa0c040398e9b1d1239fc743810d06b6177412590c7056901ce177827f00c60d54011826d00e60e6c05a8087011e022c106835500460a3c06f8e15010a03ac6eb8129015e13b47fc408f80460a040cb8209011e5384a7d866714fa35440dc9142811f0d54011828f01be08d46f140738cc216e42bc80e92b5e3af406880ae80db0a5c0fa8f371f3a031c8f2402d805616641fc402b805600b4746402b8022008c0158019011201b4045402b802200ac011859b05fa09fc0398199019a023c1f7913d011503362c5801100da) (ReplayFast.packedGroup 5 0x3e747e280312cc60ada003c001065616fc10d807f0b720324a728240800b000411c800d07d2065c072832b07ae0014448933919421a7c18686c9032a001c01982570145001e00085d10b960fa42df826d0426030c05a81f11fb605b40034005800203941f483d7001a0d9c83580f5065616fc136805700261744077857d296e1fb43f887bd048a090410d80850009004e00080e5001a0fa41eb906b01ea0cac2df826d00ba0d5401180ef0afa52dc3f687f10f7a0914002c005134a01d4008c36906f60d92006c00101ca004465386ad001a0fa4448906b032e0f5c0ca80ef0096238c7e280c71e6e0a5c037898315f6490461f84dc80233284006c011000216e407283e907ae0224835832b0b7e09b407794b70fda1fc43de8241048a086c00285790a020034031806b0b3a465c72a8070802300041f480e520d60cac2df826d07ae16e41aa804901de52dc3f687f10f7a0914002800f8aaa01d40de40059f9a0a5c7e580310f523cdc0638fcd052e0014009813b02f2042c0d280ed0225001679b91b9052d00060008011007e0ce4000800500221b4401f8089001e097c21f827d004e007403b807d00e643ea008c00501120004a798081247a00a403280110542011c062804d009e0522008c001247a00140448079122200441c6838b15aa00ec53b40118002010ca798065247a0014044802d0f4242d4034806d008a0312003cf311e823cec6a88f38800b004400480011f5a001c00881c30056001413e805b0032030c150809300860e3403d808d0a82008483082328057000401f80070022082400294f300520a84049811f00f50046003800100220ce401f4011800e00041368239067248f404083751d163eec7dc838b071a3e3c2c485dd0496436443085f70b860ae403a8a74800f001c008400f801e0042011c02300560042042c02301820042040cef7004501c6038802280f70b5404c802280ef02cc0114073816e0042037c2d503f5018616a806080db04b4008406b83fe008a033c02305aa078a031c15d0021016616a874c80ab16cc0084053ac7e0042027c18d0021013616a89668097008c16a945680934fc400840458762004201dd4a3004500e616a845e806b0bb4008402f86960042016c681002100a61478022804b0a2c011401f828a004200cc0e70045001e0008023000e00fc00480db001e0a24129923506f22da2007c43f004609fca3d8e631c960a4c01440078002008c77b82d529e609fc14880070332002481780bd1d163ee47dd8f350086162416490c91f5d001e91e800701b6222c1a1834506f255bc8438ad2800f09fc91e94f3050209b47c78fbb000e))) (q (ReplayFast.packedGroup 4 0x4754002400d8002002c0018042800f000c000800b00be0fa41368339017e3eec7d68faf00720e348ea81b7004e43dc2ee8f8e800b3eb47dd8fbd00be00dc3808031036e43dc7db85630bb61df47d9848d04323ed2001c00107da00041f480e5000a41ac19585bf0472000c07a80b104fe019401e80dd0066009c12b8091000e1b0436484e30a2239dc0069339038e3e7c18083c10fee32b4077857d0f723df411185a51185003631f86ad02560cac00f802f001e11cc4d280a10f6e1fb43d189c30021001e0008003000a02c413f8091004a01946508355003e015422b83bc8007000400280070d8200340098003008e018499c40038026003400080e5000e329c356800506560fa413f803d00ce03740198e8d1f963f3414b8f7d098e3b647ce801b015a16748e18499041e01443f886431f8a1b5c3fb87e7251e1cec08886ff0006020c2704013801a001402c80aa801b00040728007194e1ab4002832b0b7e00d4006801304fa030c1ac801701b20552009c0070002039465386ad07d209fc019802704ae02b42718e770c7e003c2bc809d1d1d003e7468fcd29d20a5a006c02f07d2035a003cca10002059400280e506560fa42df826d006a001c1aa83011f4a008c095918d1cee307c0778af90fda1fc43de87a9048a003c7e58fcd052e) (q (ReplayFast.packedGroup 1 0x9b400280091116036c1a18ddd068a014c8d4400f801a00040058003002a0fa413685b100fe3d2c02f8065055e0a84002888b00a60292002c0411f5e) (ReplayFast.packedGroup 0 0x1e600041f68003000e0032001c00f0002002c001801507d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36192 : (runProg 6 (evenMask 217) (s36192,get4 s36192 0) p36192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h32 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7343 u94 94),(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4754,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1897,(R (R Z5474 u102 102) u106 106),Z1897,Z1897⟩,⟨Z2806,(R Z6288 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3845,(R Z7813 u118 118),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z4943 u76 76) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2138 44),(R (R Z5618 u102 102) u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3006,(R Z6737 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u104 Z394 104),Z4138,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,(R Z5044 u76 76),Z1341,Z1341⟩,⟨Z2350,Z5827,Z2350,Z2350⟩,⟨Z3195,Z6976,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R Z4598 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z5177 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6112,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R (R Z7179 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7635 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z924 20),(R Z4817 u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1942,Z5503,Z1942,Z1942⟩,⟨Z2855,Z6539,Z2855,Z2855⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨(R u88 Z1224 88),(R Z4965 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2154,(R Z5678 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6789,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4277 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5084,Z1388,Z1388⟩,⟨Z2366,(R Z5848 u106 106),Z2366,Z2366⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7014 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z691,Z4648,Z691,Z691⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5332,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2598 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R (R Z7218 u18 18) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7677,(R u65 Z62 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4877,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5531,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2920 49),(R Z6595 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4024 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1267,(R Z4987 u76 76),Z1267,Z1267⟩,⟨(R u44 Z2246 44),(R Z5791 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3106,(R Z6872 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z485,(R Z4342 u106 106),Z485,Z485⟩,⟨Z1410,Z5113,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5870,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4686,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u36 36),(R Z5387 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u20 Z2654 20),(R (R Z6198 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3517,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R (R Z7730 u94 94) u118 118),(R u65 Z126 65)⟩,⟨Z1065,(R Z4907 u76 76),Z1065,Z1065⟩,⟨Z2096,(R Z5569 u106 106),Z2096,Z2096⟩,⟨Z2965,(R Z6695 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4088 u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R (R Z5026 u76 76) u102 102),Z1298,Z1298⟩,⟨Z2319,(R Z5810 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4444 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1471 u31 31),(R Z5159 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2515 49),Z6016,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7133,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5406,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R (R Z7269 u18 18) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7567 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),(R Z5479 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6443 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R Z7851 u118 118),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z4948 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2142,(R Z5625 u106 106),Z2142,Z2142⟩,⟨(R Z3014 u106 106),(R (R Z6751 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),Z406,Z406⟩,⟨(R Z1366 u31 31),(R Z5049 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2354,Z5833,Z2354,Z2354⟩,⟨Z3199,(R Z6982 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4610 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1511 32),Z5183,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2542 49),Z6131,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R (R Z7185 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R (R Z7641 u94 94) u118 118),(R u65 Z29 65)⟩,⟨Z962,Z4823,Z962,Z962⟩,⟨(R Z1950 u40 40),(R Z5512 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2881 u24 24),Z6555,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4971 u76 76),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u44 Z2191 44),(R Z5689 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4286 u106 106),Z455,Z455⟩,⟨Z1393,Z5088,Z1393,Z1393⟩,⟨Z2370,(R Z5852 u106 106),Z2370,Z2370⟩,⟨(R u63 Z3238 63),(R Z7032 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R Z4658 u106 106),Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5337,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R Z7224 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7687 u118 118),(R u65 Z68 65)⟩,⟨Z1025,(R Z4885 u106 106),Z1025,Z1025⟩,⟨(R u104 Z2066 104),(R Z5555 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4038,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,(R (R Z4993 u76 76) u102 102),Z1280,Z1280⟩,⟨(R u44 Z2254 44),(R Z5795 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3115,Z6891,Z3115,Z3115⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4358,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5120 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5962 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7096 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5391,Z1765,Z1765⟩,⟨(R u100 Z2679 100),(R (R Z6203 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3527,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7744,(R u65 Z130 65)⟩,⟨Z1074,(R Z4913 u76 76),Z1074,Z1074⟩,⟨Z2107,Z5577,Z2107,Z2107⟩,⟨Z2983,Z6713,Z2983,Z2983⟩⟩,⟨⟨Z349,(R Z4100 u76 76),Z349,Z349⟩,⟨Z1307,(R Z5030 u76 76),Z1307,Z1307⟩,⟨Z2329,(R Z5814 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4478 u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1493,(R Z5163 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7148,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4738 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5413,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2745 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R (R Z7282 u18 18) u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z7606,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4790 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5487,Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6463,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4952 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,(R Z5637 u106 106),Z2146,Z2146⟩,⟨Z3018,(R (R Z6755 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),Z4174,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R Z5054 u76 76),Z1371,Z1371⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨Z3203,Z6993,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R Z4622 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1515 32),Z5189,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7648,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4845,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),Z5520,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6564 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3986,Z275,Z275⟩,⟨Z1236,(R Z4975 u76 76),Z1236,Z1236⟩,⟨Z2235,Z5700,Z2235,Z2235⟩,⟨(R u44 Z3083 44),(R Z6835 u94 94),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z472,Z4300,Z472,Z472⟩,⟨(R u32 (R u20 Z1399 20) 32),Z5103,(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨Z2390,Z5859,Z2390,Z2390⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7038 u18 18) u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z708,(R Z4668 u106 106),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5354 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6187 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R (R Z7229 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R Z7695 u94 94) u118 118),(R u1 Z91 1)⟩,⟨Z1049,Z4890,Z1049,Z1049⟩,⟨(R u104 Z2076 104),(R Z5559 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4058 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1286,(R Z4998 u76 76),Z1286,Z1286⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5799 u102 102) u106 106),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3121 u108 108),(R Z6899 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4405,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5131 u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u44 Z2466 44),Z5982,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3264,Z7114,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),Z4708,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1788 u36 36),Z5396,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z6212 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3542,(R (R Z7251 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3828,(R Z7757 u118 118),(R u20 Z153 20)⟩,⟨Z1085,(R Z4917 u76 76),Z1085,Z1085⟩,⟨Z2122,Z5583,Z2122,Z2122⟩,⟨Z2989,Z6719,Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4112 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1324,(R (R Z5036 u76 76) u106 106),Z1324,Z1324⟩,⟨Z2341,(R Z5818 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6924,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4498,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1497 u94 94),Z5168,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6064,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),(R Z7168 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z758,(R (R Z4744 u76 76) u106 106),Z758,Z758⟩,⟨Z1871,(R Z5422 u102 102),Z1871,Z1871⟩,⟨Z2768,Z6255,Z2768,Z2768⟩,⟨Z3618,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7620,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4799,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,(R Z5492 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z6482,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨Z1181,(R (R Z4959 u76 76) u106 106),Z1181,Z1181⟩,⟨(R u44 Z2150 44),(R Z5672 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3045 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4254,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5076,Z1381,Z1381⟩,⟨Z2362,(R Z5844 u106 106),Z2362,Z2362⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6999 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z671,Z4638,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5320 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6156,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7663,(R u1 Z39 1)⟩,⟨(R u20 Z979 20),(R Z4872 u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2009 104),Z5526,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2903 88),Z6579,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1260,(R Z4979 u76 76),Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z5706,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),Z6859,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z481,Z4314,Z481,Z481⟩,⟨(R u32 (R u20 Z1405 20) 32),Z5109,(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨(R Z2398 u102 102),Z5863,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4676,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,(R Z5382 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R Z7235 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R Z7722 u94 94),(R u65 Z115 65)⟩,⟨Z1057,Z4899,Z1057,Z1057⟩,⟨Z2089,Z5565,Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R Z6667 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4070 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1291,Z1291⟩,⟨Z2295,(R Z5803 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4416,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z5999,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7122 u94 94),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4718,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),(R Z5401 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,(R (R Z7256 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3832,(R Z7766 u118 118),(R u100 Z174 100)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4937 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2133 u106 106),(R Z5589 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,Z6727,Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4120 u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1337 u94 94),(R (R Z5040 u76 76) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2345,(R Z5822 u106 106),Z2345,Z2345⟩,⟨Z3177,(R Z6960 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z619 15),(R Z4590 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u32 Z1503 32),(R Z5173 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2533 113),(R (R Z6102 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R Z7175 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),(R Z4748 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,Z5429,Z1892,Z1892⟩,⟨Z2776,Z6271,Z2776,Z2776⟩,⟨Z3633,Z7299,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7349 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z4756,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z5475 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6292,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R Z7817 u118 118),(R u1 Z201 1)⟩,⟨Z1142,(R Z4944 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2139 44),(R Z5621 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3009,Z6744,Z3009,Z3009⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4142,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R Z5045 u76 76),Z1343,Z1343⟩,⟨Z2351,Z5828,Z2351,Z2351⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4600 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,Z5178,Z1508,Z1508⟩,⟨(R u113 Z2538 113),Z6119,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R Z7180 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3688,(R Z7637 u94 94),(R u65 Z26 65)⟩,⟨Z943,Z4818,Z943,Z943⟩,⟨Z1943,Z5504,Z1943,Z1943⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4966 u76 76),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2155,(R Z5679 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6814,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4278 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,Z5085,Z1389,Z1389⟩,⟨Z2367,(R Z5849 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z7015,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,(R Z4652 u106 106),Z694,Z694⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5333 u106 106),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2606 49),(R (R Z6171 u18 18) u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3434,(R (R Z7219 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7683 u118 118),(R u65 Z63 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4879,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5551 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4028,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1268,(R Z4988 u76 76),Z1268,Z1268⟩,⟨(R u44 Z2248 44),(R Z5792 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3108,(R Z6881 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z491,(R Z4344 u106 106),Z491,Z491⟩,⟨(R u32 (R u20 Z1411 20) 32),Z5114,(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5871,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4688,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1737,(R Z5388 u102 102),Z1737,Z1737⟩,⟨(R u20 Z2665 20),(R (R Z6199 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3521,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7731 u94 94),(R u65 Z127 65)⟩,⟨Z1070,(R Z4908 u76 76),Z1070,Z1070⟩,⟨Z2102,(R Z5570 u106 106),Z2102,Z2102⟩,⟨Z2977,(R Z6696 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),(R Z4092 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R (R Z5027 u76 76) u102 102),Z1300,Z1300⟩,⟨Z2326,(R Z5811 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4450,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z5160 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6019,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7135 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4735 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5407,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2739 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7577,(R u1 Z8 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4766,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1919 u102 102),(R Z5481 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2824 63),Z6448,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R Z7852 u118 118),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4949 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,(R Z5632 u106 106),Z2143,Z2143⟩,⟨(R Z3015 u106 106),(R (R Z6752 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1367 u31 31),(R Z5051 u76 76),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2355,Z5834,Z2355,Z2355⟩,⟨Z3200,(R Z6984 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4614 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1512 32),Z5186,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2543 49),Z6132,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R Z7642 u94 94),(R u65 Z30 65)⟩,⟨Z963,Z4824,Z963,Z963⟩,⟨Z1977,(R Z5514 u106 106),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6556,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z271,Z3927,Z271,Z271⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4972 u76 76) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2229,(R Z5690 u106 106),Z2229,Z2229⟩,⟨Z3068,Z6821,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4290,Z459,Z459⟩,⟨Z1394,(R Z5093 u102 102),Z1394,Z1394⟩,⟨Z2377,Z5853,Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z7034 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4660 u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5338,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R (R Z7226 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7689 u94 94),(R u65 Z70 65)⟩,⟨Z1045,(R Z4886 u106 106),Z1045,Z1045⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5556 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2935,Z6616,Z2935,Z2935⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨Z1282,(R (R Z4995 u76 76) u106 106),Z1282,Z1282⟩,⟨(R u44 Z2255 44),(R (R Z5796 u102 102) u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3118 u108 108),Z6893,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4362,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,Z5125,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5963 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7107 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4700,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z5392,Z1783,Z1783⟩,⟨(R u100 Z2681 100),(R (R Z6204 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3528,(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R Z7746 u118 118),Z139⟩,⟨Z1075,(R (R Z4914 u76 76) u106 106),Z1075,Z1075⟩,⟨Z2108,Z5579,Z2108,Z2108⟩,⟨Z2984,(R (R Z6714 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z353,(R Z4104 u76 76),Z353,Z353⟩,⟨(R Z1314 u18 18),(R Z5032 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,(R Z5815 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z6920,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4482,Z579,Z579⟩,⟨(R Z1494 u94 94),(R Z5164 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7150 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4739 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5414,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2750 u118 118),Z6236,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3615,(R (R Z7287 u18 18) u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7609,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4792 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,(R Z5488 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z6471,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R Z4953 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2147 44),Z5648,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),(R (R Z6756 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5055 u76 76),Z1375,Z1375⟩,⟨Z2359,(R Z5841 u106 106),Z2359,Z2359⟩,⟨Z3209,Z6995,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4624 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),Z5190,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z7192 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7650 u118 118),Z35⟩,⟨(R Z967 u84 84),Z4848,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5523 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z6568,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z276,Z3990,Z276,Z276⟩,⟨Z1254,(R Z4976 u76 76),Z1254,Z1254⟩,⟨(R Z2236 u108 108),Z5702,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3085 44),(R (R Z6837 u94 94) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z475,Z4302,Z475,Z475⟩,⟨(R u32 Z1400 32),(R Z5106 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5860,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4670 u106 106),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5356 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7230 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7696 u94 94),(R u1 Z92 1)⟩,⟨Z1051,Z4892,Z1051,Z1051⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5562,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6659,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4060 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5000 u76 76),Z1287,Z1287⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5800 u102 102) u106 106),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3122 u108 108),(R (R Z6901 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),Z5132,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2478 u40 40),Z5983,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7116 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4710,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1789 u36 36),(R Z5397 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6218 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3553,(R (R Z7253 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3829,Z7758,(R u20 Z155 20)⟩,⟨Z1086,(R Z4918 u76 76),Z1086,Z1086⟩,⟨Z2125,Z5584,Z2125,Z2125⟩,⟨Z2990,(R Z6720 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4114 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1330,(R (R Z5037 u76 76) u106 106),Z1330,Z1330⟩,⟨Z2342,(R Z5819 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6929,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4502,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z5170,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6080,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7169,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,Z5423,Z1873,Z1873⟩,⟨Z2769,Z6256,Z2769,Z2769⟩,⟨Z3619,(R (R Z7291 u18 18) u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7627,(R u65 Z22 65)⟩,⟨Z917,(R Z4806 u106 106),Z917,Z917⟩,⟨Z1933,(R Z5493 u106 106),Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R Z6512 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u88 Z1211 88),(R Z4960 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2151 44),(R (R Z5673 u102 102) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3049 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4258,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5079 u102 102),Z1382,Z1382⟩,⟨Z2363,(R Z5845 u106 106),Z2363,Z2363⟩,⟨(R Z3226 u94 94),Z7000,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5327,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6159,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3417,(R (R Z7215 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7665 u118 118),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z4874 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2010 104),Z5528,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6587,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z287,(R Z4014 u102 102),Z287,Z287⟩,⟨Z1262,(R (R Z4982 u76 76) u102 102),Z1262,Z1262⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨Z3093,Z6860,Z3093,Z3093⟩⟩,⟨⟨Z482,Z4318,Z482,Z482⟩,⟨(R u32 Z1406 32),Z5110,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5864,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,Z4678,Z719,Z719⟩,⟨(R Z1733 u36 36),(R (R Z5383 u102 102) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R Z7727 u94 94),(R u65 Z116 65)⟩,⟨Z1058,Z4900,Z1058,Z1058⟩,⟨Z2090,(R Z5566 u106 106),Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4074 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R (R Z5023 u76 76) u102 102),Z1292,Z1292⟩,⟨Z2300,(R Z5804 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4418,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6007,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7127 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4724,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1800 100),(R Z5402 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R (R Z7262 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3837,(R Z7768 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1100 u24 24),(R Z4938 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2134 u106 106),(R Z5591 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,Z6728,Z2998,Z2998⟩⟩,⟨⟨(R u88 Z391 88),Z4126,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1338 u82 82),(R (R Z5041 u76 76) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2347,Z5823,Z2347,Z2347⟩,⟨Z3182,(R Z6971 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4593 u102 102) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 Z1504 32),(R Z5174 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2534 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R (R Z7176 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),(R Z4749 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,Z5441,Z1893,Z1893⟩,⟨Z2777,Z6272,Z2777,Z2777⟩,⟨Z3635,Z7324,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7453,(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4759 u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1912,(R Z5477 u102 102),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6311,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,Z7839,(R u1 Z213 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4945 u76 76) u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u44 Z2140 44),(R Z5622 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3012 u106 106),(R (R Z6748 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4154 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1350,(R Z5046 u76 76),Z1350,Z1350⟩,⟨Z2352,Z5831,Z2352,Z2352⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4602 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z5179,Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z6123,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R (R Z7182 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7639 u94 94),(R u65 Z27 65)⟩,⟨Z960,(R Z4819 u106 106),Z960,Z960⟩,⟨Z1944,Z5505,Z1944,Z1944⟩,⟨Z2860,Z6547,Z2860,Z2860⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4967 u76 76),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2156,Z5686,Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6816 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4279 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z5086,Z1390,Z1390⟩,⟨Z2368,(R Z5850 u106 106),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z7025 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R Z4654 u106 106),Z695,Z695⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5334,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u49 Z2607 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,(R (R Z7221 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7684,(R u65 Z65 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4883 u106 106),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5552 u102 102) u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4030,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1273,(R Z4989 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2249 44),(R Z5793 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3110,(R (R Z6884 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨(R u32 (R u20 Z1412 20) 32),Z5115,(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5872,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7074,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1754 100),(R Z5389 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2668 u36 36),(R (R Z6200 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,Z7733,(R u65 Z128 65)⟩,⟨Z1071,(R Z4909 u76 76),Z1071,Z1071⟩,⟨Z2104,(R Z5571 u106 106),Z2104,Z2104⟩,⟨Z2978,Z6700,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4096 u76 76) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R (R Z5028 u76 76) u102 102),Z1301,Z1301⟩,⟨Z2327,(R Z5812 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4454,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R Z5161 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2522 49),(R Z6023 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),Z7136,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5408,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2743 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7280 u18 18) u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7587 u94 94),(R u1 Z9 1)⟩,⟨Z811,Z4767,Z811,Z811⟩,⟨(R Z1920 u102 102),Z5484,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6451 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4950 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R Z5634 u106 106),Z2144,Z2144⟩,⟨(R Z3016 u106 106),(R (R (R Z6753 u18 18) u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z5052 u76 76),Z1369,Z1369⟩,⟨Z2356,(R Z5838 u106 106),Z2356,Z2356⟩,⟨Z3201,(R Z6988 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4616 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1513 32),Z5187,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2544 49),Z6135,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7187 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7644,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z4825,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1998 u40 40),Z5517,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6559,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z272,(R Z3976 u76 76),Z272,Z272⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4973 u76 76),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z5692 u106 106),Z2230,Z2230⟩,⟨Z3071,Z6825,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4294,Z470,Z470⟩,⟨(R u32 Z1395 32),(R Z5095 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2378,Z5857,Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R Z7036 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4662 u106 106),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5339,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3763,(R Z7691 u94 94),(R Z87 u82 82)⟩,⟨Z1046,(R Z4887 u106 106),Z1046,Z1046⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5557 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2940 113),Z6619,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1283,(R Z4996 u76 76),Z1283,Z1283⟩,⟨(R u44 Z2258 44),(R (R Z5797 u102 102) u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4366,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5129 u102 102),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5964 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z7108,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4704,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z5393,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,(R (R Z6210 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3531,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7747,Z141⟩,⟨Z1076,(R Z4915 u76 76),Z1076,Z1076⟩,⟨Z2109,Z5581,Z2109,Z2109⟩,⟨Z2986,Z6715,Z2986,Z2986⟩⟩,⟨⟨Z354,(R Z4106 u76 76),Z354,Z354⟩,⟨Z1317,(R Z5034 u76 76),Z1317,Z1317⟩,⟨Z2338,(R Z5816 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6921 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4488 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1495 u94 94),(R Z5165 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7159,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4742 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5417,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2755,Z6244,Z2755,Z2755⟩,⟨Z3616,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7611,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4795,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,(R Z5490 u106 106),Z1930,Z1930⟩,⟨(R u127 Z2841 127),Z6472,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R (R Z4957 u76 76) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2148 44),Z5649,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3036 63),(R (R Z6758 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z429,Z4184,Z429,Z429⟩,⟨Z1376,(R Z5056 u76 76),Z1376,Z1376⟩,⟨Z2360,(R Z5842 u106 106),Z2360,Z2360⟩,⟨Z3215,Z6997,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨(R u113 Z2569 113),Z6148,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7198 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3730,Z7651,(R u1 Z36 1)⟩,⟨Z969,(R (R Z4869 u102 102) u106 106),Z969,Z969⟩,⟨(R u104 Z2006 104),Z5524,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6571,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨Z1256,(R Z4977 u76 76),Z1256,Z1256⟩,⟨(R Z2237 u108 108),Z5703,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6840,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z476,Z4306,Z476,Z476⟩,⟨(R u32 Z1401 32),Z5107,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5861,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4672 u106 106),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5359,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7232 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R Z7708 u94 94),(R u1 Z101 1)⟩,⟨Z1052,Z4894,Z1052,Z1052⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,(R Z5001 u76 76),Z1288,Z1288⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5801 u102 102) u106 106),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3123 u108 108),(R (R Z6902 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4407,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5134,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u104 Z2494 104),Z5991,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4714,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),(R Z5399 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2695 u84 84),(R (R Z6219 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3557,(R (R Z7254 u18 18) u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3830,(R Z7764 u118 118),(R u20 Z158 20)⟩,⟨Z1096,(R Z4919 u76 76),Z1096,Z1096⟩,⟨(R Z2130 u106 106),Z5585,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2991,Z6721,Z2991,Z2991⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4116 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5038 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2343,(R Z5820 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6930 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨(R u32 Z1501 32),Z5171,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2531 113),Z6088,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7172 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R Z4746 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1875,(R Z5424 u106 106),Z1875,Z1875⟩,⟨Z2773,Z6263,Z2773,Z2773⟩,⟨Z3620,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7629,(R u65 Z23 65)⟩,⟨(R u20 Z922 20),Z4813,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1934,Z5495,Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R Z6519 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R u88 Z1212 88),(R Z4962 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2152 44),(R Z5676 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5080,Z1383,Z1383⟩,⟨Z2364,(R Z5846 u106 106),Z2364,Z2364⟩,⟨(R (R Z3227 u94 94) u118 118),Z7010,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5328,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3418,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,Z7674,(R u1 Z42 1)⟩,⟨(R u20 Z990 20),(R Z4875 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2013 104),Z5529,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6588,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z290,Z4018,Z290,Z290⟩,⟨Z1264,(R (R Z4984 u76 76) u106 106),Z1264,Z1264⟩,⟨(R u44 Z2243 44),(R (R Z5789 u102 102) u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3099,(R Z6861 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨(R u32 Z1407 32),Z5111,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5865,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4680,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5384 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,(R (R Z6195 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3510,(R (R Z7237 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R (R Z7728 u94 94) u118 118),(R u65 Z117 65)⟩,⟨Z1059,(R Z4905 u76 76),Z1059,Z1059⟩,⟨Z2093,(R Z5567 u106 106),Z2093,Z2093⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4076 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R (R Z5024 u76 76) u102 102),Z1294,Z1294⟩,⟨Z2316,(R Z5805 u102 102),Z2316,Z2316⟩,⟨(R u63 Z3127 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5157 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6008,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7129,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4726,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z5404,Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R Z7774 u118 118),(R u1 Z195 1)⟩,⟨(R u88 Z1105 88),(R Z4939 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2135,Z5596,Z2135,Z2135⟩,⟨Z3002,(R Z6729 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u104 Z392 104),Z4130,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5042 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2348,Z5824,Z2348,Z2348⟩,⟨Z3186,Z6972,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4594 u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R Z5175 u106 106),Z1505,Z1505⟩,⟨(R u113 Z2535 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4750 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1894,(R Z5447 u106 106),Z1894,Z1894⟩,⟨Z2778,Z6279,Z2778,Z2778⟩,⟨Z3637,(R Z7332 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7462,(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R Z4761 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,(R Z5478 u102 102),Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z6411,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R Z7842 u118 118),(R u65 Z221 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4946 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2141,(R Z5623 u102 102),Z2141,Z2141⟩,⟨Z3013,(R (R Z6749 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4162 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1364 u31 31),(R Z5047 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2353,Z5832,Z2353,Z2353⟩,⟨Z3198,(R Z6980 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4606 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨Z2541,(R Z6128 u94 94),Z2541,Z2541⟩,⟨Z3359,(R (R Z7184 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7640 u94 94),(R u65 Z28 65)⟩,⟨Z961,Z4822,Z961,Z961⟩,⟨(R Z1948 u40 40),Z5509,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2880 u40 40),Z6548,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4970 u76 76) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2189,(R Z5687 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6818 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4282,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z5087,Z1392,Z1392⟩,⟨Z2369,(R Z5851 u106 106),Z2369,Z2369⟩,⟨(R u63 Z3235 63),Z7026,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5336,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2608 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,(R (R Z7223 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7685 u118 118),(R u65 Z66 65)⟩,⟨Z1023,(R Z4884 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R Z5554 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4034,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1274,(R Z4990 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2252 44),(R Z5794 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3112,Z6889,Z3112,Z3112⟩⟩,⟨⟨(R Z506 u76 76),Z4354,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u32 Z1413 32),(R Z5118 u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5959,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z7095,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5390 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2678,(R (R Z6202 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3525,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z7742,(R u65 Z129 65)⟩,⟨Z1072,(R (R Z4912 u76 76) u102 102),Z1072,Z1072⟩,⟨Z2105,Z5573,Z2105,Z2105⟩,⟨Z2981,(R Z6703 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4098 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R (R Z5029 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2328,(R Z5813 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4466,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1492,(R Z5162 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6028,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7146,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4737 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5412,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2744 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7602,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4785,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z5486,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6455,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z4951 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R Z5636 u106 106),Z2145,Z2145⟩,⟨(R Z3017 u106 106),(R (R Z6754 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4173,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z5053 u76 76),Z1370,Z1370⟩,⟨Z2357,(R Z5839 u106 106),Z2357,Z2357⟩,⟨Z3202,(R (R Z6990 u94 94) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z657 79),(R Z4618 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1514 32),Z5188,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2546 49),Z6139,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R (R Z7190 u18 18) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,Z7646,(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z4842 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),Z5519,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6563 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z273,Z3978,Z273,Z273⟩,⟨Z1235,(R Z4974 u76 76),Z1235,Z1235⟩,⟨Z2231,Z5694,Z2231,Z2231⟩,⟨(R u44 Z3079 44),(R Z6827 u118 118),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z471,Z4298,Z471,Z471⟩,⟨(R u20 Z1396 20),Z5102,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2384,Z5858,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,(R Z4664 u106 106),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,(R (R Z7228 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7693 u94 94),Z88⟩,⟨Z1048,(R Z4888 u106 106),Z1048,Z1048⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5558 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2943 113),(R Z6623 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1285,(R Z4997 u76 76),Z1285,Z1285⟩,⟨(R u44 Z2261 44),(R (R Z5798 u102 102) u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3120 u108 108),Z6897,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z510 u106 106),Z4374,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5130,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7112,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4706,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5395,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),(R (R Z6211 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,(R (R Z7249 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3827,Z7755,(R u20 Z149 20)⟩,⟨Z1084,(R Z4916 u76 76),Z1084,Z1084⟩,⟨Z2121,Z5582,Z2121,Z2121⟩,⟨Z2988,Z6718,Z2988,Z2988⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4108 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1318,(R Z5035 u76 76),Z1318,Z1318⟩,⟨Z2339,(R Z5817 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4494,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1496 u94 94),Z5166,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z6040,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7161 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4743 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5419,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2767,(R Z6252 u94 94),Z2767,Z2767⟩,⟨Z3617,(R (R Z7289 u18 18) u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7619,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4797,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R Z5491 u106 106),Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6479,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R Z4958 u76 76),Z1174,Z1174⟩,⟨(R u44 Z2149 44),Z5650,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),(R (R Z6760 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,Z5074,Z1377,Z1377⟩,⟨Z2361,(R Z5843 u106 106),Z2361,Z2361⟩,⟨(R Z3224 u118 118),Z6998,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z669,Z4634,Z669,Z669⟩,⟨Z1520,Z5192,Z1520,Z1520⟩,⟨(R u113 Z2570 113),Z6155,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3410,(R (R Z7199 u18 18) u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7658 u118 118),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R Z4870 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2007 104),(R Z5525 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6572,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨Z1259,(R Z4978 u76 76),Z1259,Z1259⟩,⟨(R Z2238 u108 108),Z5704,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3088 44),(R Z6846 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z478,Z4310,Z478,Z478⟩,⟨Z1404,(R Z5108 u106 106),Z1404,Z1404⟩,⟨(R Z2397 u106 106),Z5862,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,Z4674,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z7234 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R Z7710 u94 94) u118 118),(R u1 Z104 1)⟩,⟨Z1053,Z4898,Z1053,Z1053⟩,⟨Z2084,Z5564,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4066 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5021 u76 76) u102 102),Z1289,Z1289⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5802 u102 102),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3124,(R (R Z6905 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4414,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5135,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u104 Z2495 104),Z5995,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3267 63),(R Z7118 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4716,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),(R Z5400 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R (R Z6220 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3560,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3831,Z7765,(R Z163 u36 36)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4920 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2131 u106 106),Z5586,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6723,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z382 88),(R Z4118 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5039 u76 76) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2344,(R Z5821 u106 106),Z2344,Z2344⟩,⟨Z3175,(R Z6935 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R u32 Z1502 32),(R Z5172 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2532 113),(R Z6096 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7173 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4747 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1885,Z5427,Z1885,Z1885⟩,⟨Z2775,Z6264,Z2775,Z2775⟩,⟨Z3632,(R Z7296 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7633 u94 94),(R u65 Z24 65)⟩,⟨(R u20 Z923 20),Z4814,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1941,Z5497,Z1941,Z1941⟩,⟨(R u127 Z2852 127),(R (R Z6527 u94 94) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z251,Z3880,Z251,Z251⟩,⟨(R u88 Z1218 88),(R Z4964 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,(R Z5677 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z6785,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,(R Z5081 u106 106),Z1387,Z1387⟩,⟨Z2365,(R Z5847 u106 106),Z2365,Z2365⟩,⟨(R (R Z3228 u94 94) u118 118),Z7012,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z690,Z4646,Z690,Z690⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5331 u102 102),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6168,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R Z7217 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R Z7676 u118 118),(R u1 Z44 1)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z4876 u106 106),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z2029,Z5530,Z2029,Z2029⟩,⟨Z2912,Z6591,Z2912,Z2912⟩⟩,⟨⟨Z294,(R Z4022 u106 106),Z294,Z294⟩,⟨Z1265,(R Z4985 u76 76),Z1265,Z1265⟩,⟨(R u44 Z2245 44),(R Z5790 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3101,Z6870,Z3101,Z3101⟩⟩,⟨⟨Z484,(R Z4334 u102 102),Z484,Z484⟩,⟨(R u20 Z1408 20),Z5112,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5869,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4684,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5386 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,(R (R Z6196 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3512,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7729 u94 94),(R u65 Z118 65)⟩,⟨Z1064,(R Z4906 u76 76),Z1064,Z1064⟩,⟨Z2095,(R Z5568 u106 106),Z2095,Z2095⟩,⟨Z2961,Z6691,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4086 u76 76) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z5025 u76 76) u102 102),Z1295,Z1295⟩,⟨Z2318,(R Z5807 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4434 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u31 31),(R (R Z5158 u102 102) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2511 49),Z6015,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1811,Z5405,Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R (R Z7268 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3843,(R Z7806 u118 118),(R u1 Z199 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z4940 u76 76),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u44 Z2137 44),Z5597,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3004,(R (R Z6731 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z393 88),Z4134,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5043 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2349,Z5826,Z2349,Z2349⟩,⟨Z3194,Z6974,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4596 u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R Z5176 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6107,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R Z7178 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4752,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1896,(R Z5473 u102 102),Z1896,Z1896⟩,⟨Z2779,Z6280,Z2779,Z2779⟩,⟨Z3639,Z7342,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36192 ok36192)
