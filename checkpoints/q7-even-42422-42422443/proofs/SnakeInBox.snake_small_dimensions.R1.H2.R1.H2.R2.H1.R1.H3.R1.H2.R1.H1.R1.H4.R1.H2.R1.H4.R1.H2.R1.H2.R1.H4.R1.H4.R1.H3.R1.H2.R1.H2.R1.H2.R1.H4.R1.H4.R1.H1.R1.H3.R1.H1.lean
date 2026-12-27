import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s34025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 990873288056651796) (lf 57349)) (node (lf 11611218085) (lf 116559172206676) (lf 11611218085) (lf 11611218085)) (node (lf 5302181895) (lf 9298140892434703007788) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3408215) (lf 7674692302657953431590) (lf 13624254603)) (node (lf 33538124898317) (lf 7895990169053459496976) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 954868681635692608) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980418733) (lf 1044957722250641476) (lf 16980418733) (lf 16980418733))) (node (node (lf 801725406134829203) (lf 774708755769425936) (lf 936856480001851448) (lf 801725406134829203)) (node (lf 12685041813) (lf 7822203199355556839452) (lf 12685041813) (lf 12685041813)) (node (lf 134704470204565) (lf 765688908842614796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 127558314950744) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 107213927350316) (lf 936856480136167492) (lf 103914386137229)) (node (lf 68723570860077) (lf 8265006128515753967656) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 1004406082002976804) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 8560280119092047478796) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597575) (lf 3424567) (lf 7453250307880231714852) (lf 1597575)) (node (lf 100617059360903) (lf 1117012567442522202) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159879) (lf 7600923345159537033262) (lf 7047159879) (lf 7047159879)) (node (lf 7047274535) (lf 108864469516344) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 93464394399786) (lf 9887652997286160605188)) (node (lf 1433647) (lf 7896071233846752313360) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 954876378217087054) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211049) (lf 1004423676470984774) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295408773) (lf 1008913528579162128) (lf 1044949469739221048) (lf 14295408773)) (node (lf 31339772796951) (lf 7896161312436369653788) (lf 31339772796951) (lf 31339772796951)) (node (lf 135254830145734) (lf 105012756365324) (lf 135254830145734) (lf 135254830145734)) (node (lf 1153058410315284712) (lf 666609716570521612) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778267) (lf 1116999921649516590) (lf 9002947965552190685254) (lf 778267)) (node (lf 139100906021021) (lf 963862686750916648) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 990896932388569124) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 6936741465019331723284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7231970443788607258660) (lf 11074117765)) (node (lf 57728185999397) (lf 7822122127965194256400) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 1135002771931398190) (lf 13893197963) (lf 13893197963)) (node (lf 8121032805) (lf 1004413780195098684) (lf 8121032805) (lf 8121032805))) (node (node (lf 5301723143) (lf 3482023) (lf 882803388063350834) (lf 5301723143)) (node (lf 3154452497) (lf 8265105194513416765456) (lf 3154452497) (lf 3154452497)) (node (lf 63227623530515) (lf 9150548947436481200212) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867109) (lf 1044957722653294666) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237141) (lf 1116999920441557020) (lf 7674737350748855124028) (lf 1237141)) (node (lf 66524816023607) (lf 9298275991627431346204) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 1004400583371014164) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 7305676342096147333132) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826959) (lf 1008913531397734458) (lf 1044949469739286608) (lf 1826959)) (node (lf 516143) (lf 9150368781461153497132) (lf 516143) (lf 516143)) (node (lf 1013431976714698912) (lf 936839988334166054) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260675) (lf 1044916484390191124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 909817290588504100) (lf 11208417415)) (node (lf 129205167038635) (lf 9297915697060171284496) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027366541) (lf 7822284280641524072506) (lf 14027366541) (lf 14027366541)) (node (lf 7449960491) (lf 909834883244310596) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956877) (lf 3391869) (lf 9002902918560800620594) (lf 9731956877)) (node (lf 11216124835161132335144) (lf 756690506821730332) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 64327135158341) (lf 9150593984532266614870) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 1098992666073096272) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 92366493474856) (lf 990895278289256508) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 7822203205952626606120) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 122605479280660) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 846753701263015948) (lf 16980549853) (lf 16980549853))) (node (node (lf 15100813457) (lf 1135014321366990912) (lf 15100813457) (lf 15100813457)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 882798991828877354) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 1098959680724205588) (lf 548869)) (node (lf 15369347237) (lf 1135023667417153620) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 1116987273641852972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 936853737799548978) (lf 1908965) (lf 1908965))) (node (node (lf 13624369291) (lf 3539287) (lf 882796791933206566) (lf 13624369291)) (node (lf 33538124849165) (lf 9150368766067990708240) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 8265105220901695832128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678521843730) (lf 819744752043212816) (lf 1044942872669356088) (lf 1243039678521843730)) (node (lf 16443138197) (lf 8264979100320919928860) (lf 16443138197) (lf 16443138197)) (node (lf 134154714382484) (lf 76972189745164) (lf 134154714382484) (lf 134154714382484)) (node (lf 66528306077785) (lf 1044956072647655516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6936696433977169445004) (lf 1135014320024813612) (lf 107758045773892) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 7822347321140702724136) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 891817740586237988) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 7231862348601457147924) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 9002776810074652622884) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 1117015865977405536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047159889) (lf 8265006131814288850990) (lf 7047159889) (lf 7047159889)) (node (lf 16040927463) (lf 114355585286200) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940485) (lf 3162467) (lf 846770194340085802) (lf 9731940485)) (node (lf 96218744414351) (lf 9150449830861283524624) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 963883577471844430) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 134148203888696) (lf 3691175955)) (node (lf 65424633258007) (lf 9150539909450900865052) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 990868890211549196) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200461544) (lf 6936714439023520940044) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1319063) (lf 927848737836482614) (lf 1044943972181147718) (lf 1319063)) (node (lf 106115557073053) (lf 981877085260431400) (lf 106115557073053) (lf 106115557073053)) (node (lf 778319) (lf 1098983323445657636) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 7231925398996240449556) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3260741) (lf 8560136017098110894116) (lf 1105927)) (node (lf 15637749927) (lf 6346436645261274316816) (lf 15637749927) (lf 15637749927)) (node (lf 8634058124478159274122) (lf 7822284278442500816950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032745) (lf 122608163635260) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745239183) (lf 3309941) (lf 7674692309255023198258) (lf 11745239183)) (node (lf 7583686673) (lf 1008885488885170192) (lf 7583686673) (lf 7583686673)) (node (lf 102157552558725185994768402) (lf 9298140914424935563348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 122609505812560) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 7674755365147364638780) (lf 3959660571)) (node (lf 11511308769138242404392) (lf 7084324435803647606824) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 50033349713947) (lf 1004406080929234964) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 9002776796880513089548) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 927847087293972544) (lf 120952453791826) (lf 6509830173)) (node (lf 1564847) (lf 819749697698054188) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 122606687289382) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7453331363877431509012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3359055) (lf 9002947946860493013028) (lf 1384583)) (node (lf 129205167022219) (lf 7084324422609508073488) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810629) (lf 7896134307331279798330) (lf 1810629) (lf 1810629)) (node (lf 1958123) (lf 1004417079266902084) (lf 1958123) (lf 1958123))) (node (node (lf 936836693155233932) (lf 3506557) (lf 1098976173398573106) (lf 936836693155233932)) (node (lf 11289920813158002606098) (lf 6862963500321660567580) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672078421) (lf 9150593986731289870426) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 14965997650) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 878297596391964716) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 138001260109979) (lf 9297942731852075089960) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 990896931314827284) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 7674728317161321299980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 1008919577168183374) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 927836088755142700) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1004413778987139114) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 891794095985967124) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 7231871364596804927524) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 117658683834454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 7084369475098456277038) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 97862910935090) (lf 2007269) (lf 2007269))) (node (node (lf 15944059559947) (lf 3539291) (lf 8560226090190170095654) (lf 15944059559947)) (node (lf 103915460059277) (lf 8264961079325340647440) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 9150593972437638709312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 1004417079401119814) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312403) (lf 864780748316999696) (lf 108857557303352) (lf 10537312403)) (node (lf 16443023509) (lf 8043645193033766928412) (lf 16443023509) (lf 16443023509)) (node (lf 48934106587207) (lf 882782499154460684) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 1099000919389798492) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414155484147122316) (lf 878307492130979886) (lf 1044942872669519940) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 927833889731887144) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980386013) (lf 1004413778584485924) (lf 16980386013) (lf 16980386013)) (node (lf 1958111) (lf 9002749779680795328532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 9002812838871671652388) (lf 2483200005)) (node (lf 1384489) (lf 138549404860528) (lf 1384489) (lf 1384489)) (node (lf 58829979607051) (lf 927837188266770478) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911047) (lf 122610311200824) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3342691) (lf 7674737340853250474026) (lf 10537246853)) (node (lf 1071961176664260750) (lf 8265069165716397735952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085573265) (lf 9150566958536455831630) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 122609103159370) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 878301993364799516) (lf 1098999263142838328) (lf 1237127)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1098983321835044876) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 738667310608580620) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269911) (lf 100066497790006) (lf 8117504252211544850506) (lf 1269911)) (node (lf 16980091053) (lf 1116985074618597416) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 105014500982822) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 846758097833099284) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 882795692824231972) (lf 4764917767)) (node (lf 32438747504683) (lf 7084306408210998558736) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027415693) (lf 8265096208204882935862) (lf 14027415693) (lf 14027415693)) (node (lf 136355080093924) (lf 1004423675799896124) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222791) (lf 3408249) (lf 9002857882564526833714) (lf 11745222791)) (node (lf 4362444817) (lf 1134986279256981520) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 1117009263874408532) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 122609505861712) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 864783498371137576) (lf 936852082089656380) (lf 10537361547)) (node (lf 33539064487979) (lf 8043555127638289121320) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 891794096455729172) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227422780) (lf 846753699786588172) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319069) (lf 963877535526600768) (lf 1098999263142838354) (lf 1319069)) (node (lf 8657575993) (lf 837764096207568940) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 1044940128051331110) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8117414150532183326740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92368641507460) (lf 3490127) (lf 1098968476817227812) (lf 92368641507460)) (node (lf 8633913990596238000266) (lf 8264916043329066860560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990906280788394124) (lf 1135009369001164858) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943787) (lf 107758045659199) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3408255) (lf 9003001997752602951730) (lf 5570207763)) (node (lf 16308953267) (lf 7895981168451274506268) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1135030259722092640) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 134153237332050) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 878307491996762156) (lf 891820484265033796) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 9297978760649094119464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1098983322371915796) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 8560181039900245147660) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 1135020368882270286) (lf 1400995) (lf 1400995)) (node (lf 5704818693) (lf 9150539918246993887276) (lf 5704818693) (lf 5704818693)) (node (lf 1925283) (lf 122606955675690) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 909808494495481876) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 765702100364902436) (lf 1597573)) (node (lf 100617059377319) (lf 1008926174237950042) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270597) (lf 7084387489496965791790) (lf 5973270597) (lf 5973270597)) (node (lf 16443547813) (lf 105015977410616) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 1044926379995103270) (lf 9887580933094851559428)) (node (lf 12684992677) (lf 837748703044780048) (lf 12684992677) (lf 12684992677)) (node (lf 6510223439) (lf 9298276011418640646208) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 108858027212870) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 954870333050617872) (lf 111056580591672) (lf 10537312389)) (node (lf 134152365310100) (lf 9298023790048298139676) (lf 134152365310100) (lf 134152365310100)) (node (lf 65426781003847) (lf 909832137485139980) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 666609714423037964) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270351) (lf 981891932828155950) (lf 909835982286176326) (lf 270351)) (node (lf 12685107357) (lf 954855487496159272) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 105014366978084) (lf 14832803997) (lf 14832803997)) (node (lf 8658067577) (lf 747678907507195924) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3375425) (lf 936838887815708708) (lf 1220741)) (node (lf 3825541159) (lf 6346382602065745772560) (lf 3825541159) (lf 3825541159)) (node (lf 12175328519691862294538) (lf 981880383795314734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15503777959) (lf 882808887433527356) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 3285391) (lf 93464394612778) (lf 1140973575)) (node (lf 4362461229) (lf 954842293356625936) (lf 4362461229) (lf 4362461229)) (node (lf 63227757764691) (lf 1117005965339525198) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 990902975072010314) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 882808886963765308) (lf 14429642899)) (node (lf 1107989974220161174) (lf 9298140883638609985564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 1004392886789505044) (lf 8120901717) (lf 8120901717)) (node (lf 16980599003) (lf 747674509863337996) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 927848738104918074) (lf 1098989367538155594) (lf 1237135)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537184) (lf 1004410480183771174) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1157563659344150720) (lf 936830091722686484) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1368199) (lf 3457353) (lf 7674737337554715590692) (lf 1368199)) (node (lf 102816082665643) (lf 8043537100045640073232) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832722061) (lf 8043744286519220420662) (lf 14832722061) (lf 14832722061)) (node (lf 136355080093864) (lf 891820491177246788) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1187857) (lf 3539321) (lf 882803389405626418) (lf 1187857)) (node (lf 7583834153) (lf 7084306414808068325404) (lf 7583834153) (lf 7583834153)) (node (lf 48933972369429) (lf 981902374027870294) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 1044949475577888848) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 963877533915988008) (lf 9002947960054632546364) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9297933724652820332584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 936853735786283028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598973) (lf 990868890009927692) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319057) (lf 105564055928896) (lf 1319057) (lf 1319057)) (node (lf 1153027620231151776) (lf 7896071249239915102252) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 105014769418282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3227987) (lf 846767993437749286) (lf 5033517067)) (node (lf 4094009387) (lf 6715398548333900709904) (lf 4094009387) (lf 4094009387)) (node (lf 100948774286038799349235726) (lf 9150512907644345892928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2072811) (lf 990899676537126980) (lf 2072811) (lf 2072811))) (node (node (lf 10403094675) (lf 3539327) (lf 990895278289027128) (lf 10403094675)) (node (lf 133603213631667) (lf 9150359765465805717532) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 738667311078342668) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 120952655151192) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 981891932693938220) (lf 7674755369545411149892) (lf 103914386186389)) (node (lf 35738222026797) (lf 7600923341861002149928) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1004400584444756004) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 1098955282677645324) (lf 2105595) (lf 2105595))) (node (node (lf 10773348923201055662114) (lf 1008922871206674467) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1026937276495052932) (lf 9150548925446248644652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1098983323848310826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8117504222524730900500) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1098959680724156436) (lf 90117)) (node (lf 11342749829) (lf 116555749425219) (lf 11342749829) (lf 11342749829)) (node (lf 6912925767) (lf 1008900882047959084) (lf 6912925767) (lf 6912925767)) (node (lf 7852564549) (lf 882803389875388466) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3424599) (lf 846767995316830246) (lf 11476787339)) (node (lf 4094009381) (lf 8043564121643404345360) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967751) (lf 9150539929242110165056) (lf 131405666967751) (lf 131405666967751)) (node (lf 1876141) (lf 1098986074036666436) (lf 1876141) (lf 1876141))) (node (node (lf 1220629) (lf 878296495001272336) (lf 107757643006008) (lf 1220629)) (node (lf 16443220147) (lf 783712104586002460) (lf 16443220147) (lf 16443220147)) (node (lf 134155184283844) (lf 860285394758287372) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577650871) (lf 134153237332056) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 1116987276527599660) (lf 936856480538820676) (lf 121506572181645)) (node (lf 68723570860061) (lf 864783494948585512) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 882810541331480612) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 6567779561946705330196) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3522871) (lf 7674611236765148987428) (lf 1204363)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973352517) (lf 7822284274044454305838) (lf 5973352517) (lf 5973352517)) (node (lf 7449927751) (lf 108858027065400) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940491) (lf 3490145) (lf 7231970447087142141994) (lf 9731940491)) (node (lf 3154468903) (lf 8043645186436697161744) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434513) (lf 9150539936938691559502) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 1044943978019749958) (lf 7584161873) (lf 7584161873))) (node (node (lf 1745045) (lf 89619862257680) (lf 1098992666072973368) (lf 1745045)) (node (lf 65424767508503) (lf 8043735265026314502172) (lf 65424767508503) (lf 65424767508503)) (node (lf 122060220711062) (lf 105012756414476) (lf 122060220711062) (lf 122060220711062)) (node (lf 140754200477940) (lf 9002677717688710758412) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 188431) (lf 1135014320159031342) (lf 108857557401670) (lf 188431)) (node (lf 12953559213) (lf 9150548923247225389096) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 990882084351082532) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 9002776801278559600660) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 7305757420083579682852) (lf 11074183301)) (node (lf 7046897705) (lf 8264843985735028801552) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 7084387493895012302902) (lf 14698504331) (lf 14698504331)) (node (lf 8121098345) (lf 936853738470637628) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301985295) (lf 3506545) (lf 97862440910898) (lf 5301985295)) (node (lf 7583686697) (lf 963849492611383312) (lf 7583686697) (lf 7583686697)) (node (lf 63228026216531) (lf 8265123246295321624660) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1098989367538212938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319061) (lf 1135014318951071772) (lf 891816085815869500) (lf 1319061)) (node (lf 66524279136297) (lf 6420241649148895789096) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978123) (lf 105013293023252) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 7674611223571009454092) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627507527822) (lf 102265521045562) (lf 1098992666073038928) (lf 8191210140627507527822)) (node (lf 1581247) (lf 9297942734051098345516) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 105014501195814) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 1098959680723943444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 936838888352776228) (lf 13355901063)) (node (lf 129204227498123) (lf 6420241635954756255760) (lf 129204227498123) (lf 129204227498123)) (node (lf 1810641) (lf 8265006138411358617658) (lf 1810641) (lf 1810641)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891))) (node (node (lf 14026940559) (lf 3416479) (lf 9002920932959310135346) (lf 14026940559)) (node (lf 1466419) (lf 9297915703657241051164) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 1099000918584492112) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 107213658914856) (lf 1044938474623008828) (lf 1286173)) (node (lf 103916399583387) (lf 8264925063722461151272) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 105013293285396) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549821) (lf 846753701665669132) (lf 16980549821) (lf 16980549821))) (node (node (lf 15101075617) (lf 954876383787122766) (lf 15101075617) (lf 15101075617)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1004410480452206634) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 7453376399873705295892) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 9003001981259928535060) (lf 155655)) (node (lf 8412490009117514285188) (lf 981902379597906006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 1135001672419770412) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 936846585403932722) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3359067) (lf 882796792335859750) (lf 13624500363)) (node (lf 103915460059301) (lf 9297942718657935556624) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 963875880890449984) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243039678052057092) (lf 878301992559493136) (lf 1098986069003108408) (lf 1243039678052057092)) (node (lf 12684927125) (lf 837755300114546716) (lf 12684927125) (lf 12684927125)) (node (lf 1098999269653250196) (lf 860290892316508172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528306077753) (lf 1044956066809110620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117288054694580748428) (lf 878301994572759086) (lf 990899676335718468) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 7896134297435675148328) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305045) (lf 891802892548751396) (lf 15101305045) (lf 15101305045)) (node (lf 2023663) (lf 7305649324896429572116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3326265) (lf 7231925407792333471780) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477237858288402502) (lf 864786793483468846) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16577798375) (lf 12818464824) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3195235) (lf 8560136020396645777450) (lf 95118293082253)) (node (lf 131403384971431) (lf 9298023783451228373008) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 9150548944137946316878) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 936859785985917002) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175943) (lf 878294296783290396) (lf 120952453791800) (lf 3691175943)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 1004423672578670604) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 7231862344203410636812) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 954870335600754742) (lf 1098987168514900038) (lf 1319055)) (node (lf 139101174472877) (lf 1008898683024703528) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1098968476817285156) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 7305712375291212873748) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 7305793448880598712356) (lf 2617368583)) (node (lf 15637749925) (lf 6420223621556246741008) (lf 15637749925) (lf 15637749925)) (node (lf 14027415749) (lf 864791191529979958) (lf 14027415749) (lf 14027415749)) (node (lf 108807751488355205487820840) (lf 105015977639996) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892722831) (lf 3342709) (lf 846774591983943730) (lf 13892722831)) (node (lf 4362444841) (lf 9150593946049359642640) (lf 4362444841) (lf 4362444841)) (node (lf 102158438002440724053245970) (lf 1008922872280514644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 114355115524159) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107144219) (lf 878297596123529256) (lf 909830484325384252) (lf 6107144219)) (node (lf 1405189058262908968) (lf 7600833269868454576168) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 67626072629275) (lf 882810540257738772) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329235005) (lf 7231925394598193938444) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 927848738507571264) (lf 127550328864850) (lf 4362346513)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 990896932522786854) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 7674692292762348781588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3408207) (lf 90165859729444) (lf 1187973)) (node (lf 6862972516324592599178) (lf 7600833256674315042832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832672909) (lf 954865383100809274) (lf 14832672909) (lf 14832672909)) (node (lf 2056427) (lf 107764957986884) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3539325) (lf 990889780731117618) (lf 1204243)) (node (lf 11289920815357025861650) (lf 7084324429206577840156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133264076821) (lf 9298167939321234718810) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147507) (lf 122610311200850) (lf 8121147507) (lf 8121147507))) (node (node (lf 51131384569869) (lf 878301994438541356) (lf 9003056046445689634876) (lf 51131384569869)) (node (lf 138001260044443) (lf 7822239234749645635624) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 990873288258060308) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 882782498684698636) (lf 1056887) (lf 1056887))) (node (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8043735273822407524396) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 936853737262678058) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 8117459186528457113620) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 7674593222366639472676) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 117660831318102) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575395639430) (lf 7822239238048180518958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 122607492595762) (lf 1876165) (lf 1876165))) (node (node (lf 15944059559941) (lf 3178845) (lf 91265371357222) (lf 15944059559941)) (node (lf 12684992683) (lf 819734304535265296) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125265038) (lf 9298167925027583557696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 108864469614662) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220755) (lf 878307490117713936) (lf 1044943972181000248) (lf 1220755)) (node (lf 103366039732372) (lf 8265006121918684200988) (lf 103366039732372) (lf 103366039732372)) (node (lf 65426915254355) (lf 1004410478438940684) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 1099005865245966440) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615890572) (lf 927848737299611694) (lf 1098986069003272260) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 9298086847040151207976) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304989) (lf 936853736860024868) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 747678905762365460) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 846766893926121508) (lf 4630683653)) (node (lf 2751782949) (lf 138551552344176) (lf 2751782949) (lf 2751782949)) (node (lf 12175328519692063694914) (lf 954858786031042606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911015) (lf 127556167467064) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611119757) (lf 3178857) (lf 891806190613872682) (lf 11611119757)) (node (lf 1071961176664227982) (lf 927820695592353808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 9298140911126400680014) (lf 15101206673) (lf 15101206673)) (node (lf 16846332147) (lf 111063492919370) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 878307490923020316) (lf 7305793462074738245692) (lf 1499287)) (node (lf 135801968418983) (lf 8265123215508996046876) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 1098955282677751820) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 8560027917512914272268) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 107214598438966) (lf 111056580657226) (lf 1269903)) (node (lf 16980091037) (lf 1134999473396514856) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 860290894061338662) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 882786895388934164) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 8117450188125295378468) (lf 4765048839)) (node (lf 58827026571307) (lf 7600815242275805528080) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832722117) (lf 954863184077553718) (lf 14832722117) (lf 14832722117)) (node (lf 1117020816129425576) (lf 1044940129527726140) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706439) (lf 3424633) (lf 7305793456577180106802) (lf 13892706439)) (node (lf 7583834157) (lf 6346436651858344083484) (lf 7583834157) (lf 7583834157)) (node (lf 51133264076883) (lf 1135023662652325972) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662549) (lf 990906280049344592) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550643867) (lf 878307491728326696) (lf 936852082492309564) (lf 12550643867)) (node (lf 33539064487963) (lf 8264916056523206393896) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967399051466) (lf 1004411578487455764) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14020102025498824769596) (lf 891789696731381772) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10805813393) (lf 981891934036115520) (lf 1044956066809086040) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 9150422824656682041388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 8560136008302017871892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1138699) (lf 3539279) (lf 9003056033251550101540) (lf 1138699)) (node (lf 8633913991695749628042) (lf 774698308261478416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 107764958036036) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422773267) (lf 3441023) (lf 9003056040948131495986) (lf 3422773267)) (node (lf 12550824083) (lf 8043555121041219354652) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 134148203995218) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 927848737165393964) (lf 8117459212916736180292) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 7084387486198430908456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 860278799299035172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007711) (lf 936825694213242892) (lf 1007711) (lf 1007711))) (node (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 8043744281021662281772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 105014769680426) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9002920916466635718676) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 6936741473815424745508) (lf 1138823)) (node (lf 96218610196615) (lf 1008926176385433690) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047012421) (lf 7822257252446690033710) (lf 7047012421) (lf 7047012421)) (node (lf 15369543845) (lf 107764957872184) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 1098969576328855590) (lf 9887652990688889487364)) (node (lf 11611185293) (lf 9297996761853464100880) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 7896161339924160348238) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 122608834773062) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286293) (lf 963877532305375248) (lf 114354712870968) (lf 1286293)) (node (lf 134153036398740) (lf 7896134290838605381660) (lf 134153036398740) (lf 134153036398740)) (node (lf 103367511432038939215151174) (lf 909804096918732812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 6936642381429482881036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778273) (lf 1008913530592428078) (lf 9002920943954426413126) (lf 778273)) (node (lf 16980091067) (lf 9150539916047970631720) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 122606553022500) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067569) (lf 747678907909849108) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1351813) (lf 3408193) (lf 90165859516452) (lf 1351813)) (node (lf 7046766631) (lf 6420169578360718196752) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 1008901981559586862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1004410481660166204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3375473) (lf 990885382684606506) (lf 3154255887)) (node (lf 3154485265) (lf 9150539902853831098384) (lf 3154485265) (lf 3154485265)) (node (lf 47834460741651) (lf 8043744303011894837332) (lf 47834460741651) (lf 47834460741651)) (node (lf 1126035163149394098) (lf 1004423676739420234) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 8560172059089269456956) (lf 12282159239)) (node (lf 1107989974220062870) (lf 1008892085954936860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 860278798225293332) (lf 8120967257) (lf 8120967257)) (node (lf 16980598971) (lf 765688906225369100) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564823) (lf 954870335869190202) (lf 114355115540560) (lf 1564823)) (node (lf 532543) (lf 7822203208151649861676) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 891803992060379174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 81369363841044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3490121) (lf 891802892078989348) (lf 1630343)) (node (lf 96218878664843) (lf 8264898028930557345808) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663117) (lf 8265105215404137693238) (lf 1663117) (lf 1663117)) (node (lf 136355080077480) (lf 891820484734795844) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 1140973581) (lf 3187075) (lf 9002893911361545863218) (lf 1140973581)) (node (lf 7583637521) (lf 7822176177757792567324) (lf 7583637521) (lf 7583637521)) (node (lf 51132995625029) (lf 9150566962934502342742) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 1044949469739343952) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 981891932425502760) (lf 103359999262780) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 6862972514117985091624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 936830092729516052) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050869) (lf 7231970430594467725324) (lf 17249050869) (lf 17249050869))) (node (node (lf 1581217) (lf 107215269527616) (lf 1581217) (lf 1581217)) (node (lf 140750441922720) (lf 8043645201829859950636) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892581) (lf 860290894329774122) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 882786896328556564) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3277139) (lf 882796790993584166) (lf 9597722763)) (node (lf 3020251149) (lf 6862972500923845558288) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465358) (lf 7896161332227578953792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980467885) (lf 1004423676336767044) (lf 16980467885) (lf 16980467885))) (node (node (lf 12013707411) (lf 107215269134371) (lf 1044938474622779448) (lf 12013707411)) (node (lf 133603213598867) (lf 9297933718055750565916) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 860278797688422412) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 122610311200856) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 1008900885470511148) (lf 909834882371895364) (lf 121506572230805)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 105014366765092) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 990868890010189836) (lf 2105591) (lf 2105591))) (node (node (lf 88255274378863047984037892) (lf 1008922875703066708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8265123224305089069100) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 105015306289202) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8560226080294565445652) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 990873288056700948) (lf 155653)) (node (lf 15369314469) (lf 116561319690324) (lf 15369314469) (lf 15369314469)) (node (lf 5839052807) (lf 9150593961442522431532) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 1004410480989077554) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3473751) (lf 8560136018197622521894) (lf 13624270987)) (node (lf 3020201997) (lf 8264925050528321617936) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 9298113881832055013440) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072749) (lf 1098986069003329604) (lf 2072749) (lf 2072749))) (node (node (lf 46731190509587) (lf 783715955024183312) (lf 107758045659192) (lf 46731190509587)) (node (lf 12013838485) (lf 9297978754052024352796) (lf 12013838485) (lf 12013838485)) (node (lf 120960574849172) (lf 801717705861644300) (lf 120960574849172) (lf 120960574849172)) (node (lf 9150697582724241866934) (lf 134148203995224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730837) (lf 1116999921515298860) (lf 8560226106682844512324) (lf 121508719730837)) (node (lf 35738221912093) (lf 9150449844055423057960) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353243) (lf 882795693293994020) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 738671706507608084) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3178809) (lf 765702102512386084) (lf 1597579)) (node (lf 127005338427527) (lf 123156241973344) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094341) (lf 7896071250339426730030) (lf 7047094341) (lf 7047094341)) (node (lf 7986798663) (lf 111057050353720) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3514795) (lf 7305757423382114566186) (lf 95118293049483)) (node (lf 7449468971) (lf 8265006115321614434320) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 8043744299713359953998) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323209296) (lf 1044943972181205062) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14295474325) (lf 107212048302096) (lf 5906251832) (lf 14295474325)) (node (lf 30239992635415) (lf 8265096193911231774748) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830145686) (lf 76972190007308) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905708437736) (lf 6272631652368769122316) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 1044943972181098566) (lf 86441664369572614215221262)) (node (lf 12953559197) (lf 9298122875837170237480) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 1004423674189283364) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 801722101290909716) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 7674692301558441803812) (lf 13221666949)) (node (lf 11342766245) (lf 702640714223419408) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 7822257256844736544822) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 936852082962071612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956875) (lf 3178869) (lf 1098976173398360114) (lf 9731956875)) (node (lf 4362461201) (lf 8265123208911926280208) (lf 4362461201) (lf 4362461201)) (node (lf 50033618214931) (lf 981901274516242516) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 114362027753552) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10738647188) (lf 774711505823563816) (lf 891816086218522684) (lf 10738647188)) (node (lf 66524816023593) (lf 6715389554328785485864) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 122605479067668) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 765688908372852748) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 107214866874426) (lf 9003002014245277368400) (lf 2214830097)) (node (lf 1564859) (lf 7084369473998944649260) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005126304) (lf 105014501244966) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 7231970434992514236436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 8117504231320823922724) (lf 13356032135)) (node (lf 102816082649227) (lf 6715389541134645952528) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832771213) (lf 864793390553235514) (lf 14832771213) (lf 14832771213)) (node (lf 7181262891) (lf 936856487451033668) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 3441021) (lf 9002947954557074407474) (lf 10805715085)) (node (lf 11289668611578869858322) (lf 6420241642551826022428) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135158293) (lf 9298276023513268551766) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 12818514002) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 1116999921246863400) (lf 1098981670956761148) (lf 33537050976269)) (node (lf 102816351084699) (lf 783718701655769128) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 81370236518420) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 8560136003903971360780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8043708252224643252268) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 891817740988891178) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 7674737328758622568468) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 9003056024455457079316) (lf 155659)) (node (lf 1368103) (lf 1008923975214694486) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 9298276000423524368428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 1004417078058942514) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 8560172046994641551398) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 7084369458605781860368) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 9150548936441364922432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 936857586962661446) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046450943836164) (lf 837759150552727568) (lf 909835981346619448) (lf 10182981046450943836164)) (node (lf 16443220133) (lf 9150422815860589019164) (lf 16443220133) (lf 16443220133)) (node (lf 1098999269653250196) (lf 846753702135431180) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305946681) (lf 1044957723861254236) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117414157133615939732) (lf 878304193596047406) (lf 1098986069003223108) (lf 8117414157133615939732)) (node (lf 11658900736126696652828) (lf 8043708250025619996712) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 139103322218709) (lf 909832139095752740) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023647) (lf 7674584206371291693076) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 7305712384087305895972) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 136350381572208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 12818513976) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537279629) (lf 3260771) (lf 7674728333653995716650) (lf 10537279629)) (node (lf 855780147877691534) (lf 7822347307946563190800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206735) (lf 9298122896727891165262) (lf 15101206735) (lf 15101206735)) (node (lf 7986896979) (lf 936859779543466058) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 878296495806578716) (lf 127550328864824) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 1044940126306500620) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 7305649320498383061004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 963877534855512118) (lf 8560280150977884684358) (lf 1564833)) (node (lf 139101174472861) (lf 9150593959243499175976) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 860280998456541222) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 801722103035740180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 7674728330355460833316) (lf 4764852231)) (node (lf 127554691580068) (lf 6715371526736136437776) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832771275) (lf 9150449851752004452406) (lf 14832771275) (lf 14832771275)) (node (lf 136904835915945) (lf 122608163684412) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745222795) (lf 3252619) (lf 846774592386596914) (lf 11745222795)) (node (lf 3020234769) (lf 9298167898639304491024) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020455122562727954) (lf 9150593983432754987092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 114362027802704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6107389979) (lf 819747502097350696) (lf 909830484728037436) (lf 6107389979)) (node (lf 1405189058732695592) (lf 7822194198753371848744) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 104576584825608357357961242) (lf 882786897200971796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 7305712370893166362636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6509830161) (lf 954870336271843392) (lf 134148203937874) (lf 6509830161)) (node (lf 4362575929) (lf 7084387488397454164012) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 990883183862710310) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 846758099309527060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3440975) (lf 990882084149723172) (lf 1384581)) (node (lf 8633913991695816810658) (lf 7822194185559232315408) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1613965) (lf 8043744288718243676218) (lf 1613965) (lf 1613965)) (node (lf 1925323) (lf 107758515535940) (lf 1925323) (lf 1925323))) (node (node (lf 1543675923) (lf 3359103) (lf 1044932977064869938) (lf 1543675923)) (node (lf 12550856883) (lf 7600833263271384809500) (lf 12550856883) (lf 12550856883)) (node (lf 64327403610181) (lf 1135026961187209306) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 127550328922194) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 878304193461829676) (lf 7674737355146901635140) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 7896026211044618059816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 1004423673115541524) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 8560172032700990390284) (lf 1056879) (lf 1056879))) (node (node (lf 1351843) (lf 113260637323342) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 936842187357421610) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 747687704002871332) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1117010368419266646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 819750797209681966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 1004423675128807474) (lf 1876133) (lf 1876133))) (node (node (lf 24740957921293) (lf 3244381) (lf 1098969576328806438) (lf 24740957921293)) (node (lf 11611234445) (lf 9150404794865009737744) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 1116998268758130752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 122608834723910) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 927831143100301328) (lf 1098987168514752568) (lf 14295408787)) (node (lf 134153036513444) (lf 864776897878818844) (lf 134153036513444) (lf 134153036513444)) (node (lf 48934106587159) (lf 891817738975625228) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643491687329514818043960) (lf 1099005860212703327) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270363) (lf 954870335063883822) (lf 9003002007648207601732) (lf 270363)) (node (lf 139101174472891) (lf 7896161319033439420456) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 936838888822538276) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 6936723450620822208532) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3326269) (lf 882795691481956388) (lf 4630814725)) (node (lf 31338833174565) (lf 1135043458626453624) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 8265105211006091182126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781959) (lf 134153237332024) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 8117504234619358806058) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 9150512881256066826256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329751184) (lf 1008919573745631310) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662515) (lf 111057050468426) (lf 16443662515) (lf 16443662515))) (node (node (lf 1761431) (lf 927848736091652124) (lf 7674728343549600366652) (lf 1761431)) (node (lf 855784546461073558) (lf 981870488190664732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 860277698713649172) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 9002749775282748817420) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 1135014320695902262) (lf 990902974870650954) (lf 1564827)) (node (lf 139100905906333) (lf 6715398563727063498796) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095537232) (lf 882810541465698342) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018049) (lf 891794094777892884) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1171591) (lf 3375433) (lf 8560172045895129923620) (lf 1171591)) (node (lf 90068884478223274941366282) (lf 7822176171160722800656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663173) (lf 9150539923744552026166) (lf 1663173) (lf 1663173)) (node (lf 128108541542568) (lf 1098983325056270396) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892968591) (lf 3449251) (lf 7674728338052042227762) (lf 13892968591)) (node (lf 7583670289) (lf 6420223628153316507676) (lf 7583670289) (lf 7583670289)) (node (lf 48933972369477) (lf 9298276022413756923988) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 990906273606893648) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698127515) (lf 927848736896958504) (lf 8117504244514963456060) (lf 14698127515)) (node (lf 32439015923739) (lf 774711502401011752) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 909808494965243924) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16980599029) (lf 936825693676175372) (lf 16980599029) (lf 16980599029))) (node (node (lf 12953329821) (lf 1008911880586788928) (lf 1098999263142838360) (lf 12953329821)) (node (lf 106115624304800) (lf 7600923344060025405484) (lf 106115624304800) (lf 106115624304800)) (node (lf 876579) (lf 860285396771553322) (lf 876579) (lf 876579)) (node (lf 3178773) (lf 9002857866071852417044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3162451) (lf 765703202024013862) (lf 2885787659)) (node (lf 1417261) (lf 9150359758868735950864) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 7822347334334842257472) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 107758515585092) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 3473791) (lf 936852081955274808) (lf 5570453523)) (node (lf 16308986035) (lf 8264916049926136627228) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 134155384815698) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 954870334929666092) (lf 8560181070686570725444) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 837761897184313384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 860280998322323492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974943) (lf 8117504218126684389388) (lf 974943) (lf 974943))) (node (node (lf 1351717) (lf 981901277938794580) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 8265105209906579554348) (lf 15369674949) (lf 15369674949)) (node (lf 1990819) (lf 1004423674591936554) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 936830091857100820) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 7231889378995314442276) (lf 1204359)) (node (lf 127005338443943) (lf 119857707090010) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352519) (lf 8264979110216524578862) (lf 5973352519) (lf 5973352519)) (node (lf 1892455) (lf 107758515421240) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 801734198066298922) (lf 9887652997286160605194)) (node (lf 12684992653) (lf 7600923328666862616592) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 8043735292514105196622) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 990900782491205702) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474325) (lf 981891930814890000) (lf 114355115524152) (lf 14295474325)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 936853735249412108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283625) (lf 7305577262904345001996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221207) (lf 95668451278894) (lf 936857580050448454) (lf 221207)) (node (lf 103916399599773) (lf 9298113868637915480104) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 105014367027236) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 9002758786880050085908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3440961) (lf 1044925280483213348) (lf 1613957)) (node (lf 3825541157) (lf 6862891436130552741904) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 9298167915131978907694) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 909832140706365500) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3441009) (lf 1044928579018358826) (lf 5301739535)) (node (lf 7583686701) (lf 9298113855443775946768) (lf 7583686701) (lf 7583686701)) (node (lf 63228026200147) (lf 8265105231896812109908) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 1044946177043005514) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 9002893916859104002108) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 6936741460621285212172) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826967) (lf 963877535123947578) (lf 1098992666072989776) (lf 1826967)) (node (lf 516155) (lf 8264925065921484406828) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 909832139229970470) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3187075) (lf 81369766494228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 129204361732267) (lf 756683909751963664) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832771269) (lf 9150593966940080570422) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3219847) (lf 891810588257730610) (lf 5435957261)) (node (lf 7583834129) (lf 8043537106642709839900) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 9298140915524447191126) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 1044957723055947856) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 1008913530189774888) (lf 1044938474622959676) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 7084333443002902364200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1004417076045676564) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 7305757406889440149516) (lf 17249050845) (lf 17249050845))) (node (node (lf 1843361) (lf 1116999922857476160) (lf 1843361) (lf 1843361)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1004406082405629994) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 882786896731209748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403029131) (lf 3342675) (lf 91265371144230) (lf 10403029131)) (node (lf 33538124898341) (lf 7084333429808762830864) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 8043735284817523802176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925293) (lf 1044942878508122180) (lf 1925293) (lf 1925293))) (node (node (lf 12013723795) (lf 123158389325859) (lf 1098981670956531768) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 747674510333100044) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 127556167467096) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186381) (lf 1008913530458210348) (lf 909834882774548548) (lf 103914386186381)) (node (lf 68723839311931) (lf 7896071247040891846696) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 122606552809508) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 1044912086343942156) (lf 2105583) (lf 2105583))) (node (node (lf 10773348921001831055364) (lf 1008922877850550356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839118407) (lf 981879284283686956) (lf 5839118407) (lf 5839118407)) (node (lf 7852597349) (lf 860290894866645042) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 9002947938064399990804) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 1044916484390453268) (lf 286725)) (node (lf 11611185285) (lf 1117009268907638868) (lf 11611185285) (lf 11611185285)) (node (lf 47834057990151) (lf 9298167914032467279916) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 1004413779524010034) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3490135) (lf 7674728331454972461094) (lf 11476885643)) (node (lf 4094009357) (lf 783705507516235792) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717255) (lf 8043744292016778559552) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554170441900) (lf 1099000917779185732) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1243008891726479364) (lf 878297594512916496) (lf 990899676335603768) (lf 1243008891726479364)) (node (lf 16443138213) (lf 8043618171436002656284) (lf 16443138213) (lf 16443138213)) (node (lf 134155184283796) (lf 105012756152332) (lf 134155184283796) (lf 134155184283796)) (node (lf 2039929) (lf 134155384815704) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 9002947964452679057476) (lf 121508719730829)) (node (lf 68723839311917) (lf 9298023796645367906344) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853149) (lf 1004410480049553444) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 6936714443421567451156) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3211577) (lf 8560054952304818077732) (lf 1597587)) (node (lf 6715398561535624495238) (lf 123158389456992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159877) (lf 8043645202929371578414) (lf 7047159877) (lf 7047159877)) (node (lf 6912794663) (lf 114362027737144) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3539297) (lf 7674692304856976687146) (lf 10537246859)) (node (lf 61026049810471) (lf 864770300809052176) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223377) (lf 8265105228598277226574) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 1044957722384859206) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 127550328815672) (lf 1237015)) (node (lf 65424633258023) (lf 954848890426392604) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 122604942458892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477928) (lf 738667308461096972) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1319067) (lf 878307492667850806) (lf 990900775847395398) (lf 1319067)) (node (lf 16980123837) (lf 8265123222106065813544) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1044940127917113380) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 6936777493816350752788) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 846766895805202468) (lf 13221798021)) (node (lf 128104447402149) (lf 9297861653864642740240) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 9297996782744185028662) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584161833) (lf 1004417078730031164) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956871) (lf 3277173) (lf 7231970451485188653106) (lf 9731956871)) (node (lf 7583834159) (lf 981863891120898064) (lf 7583834159) (lf 7583834159)) (node (lf 102158438020456222141603906) (lf 9150566961834990714964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 114355585302608) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 878296496611885096) (lf 8560181066288524214332) (lf 1269787)) (node (lf 1405158271937331240) (lf 6862963506918730334248) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 67626072694859) (lf 860290892853379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 8560054939110678544396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 1135014320964337722) (lf 9003056057440805912656) (lf 4362346525)) (node (lf 1564855) (lf 7822239236948668891180) (lf 1564855) (lf 1564855)) (node (lf 1153045214564843680) (lf 91265841168422) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326211) (lf 7305757411287486660628) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3342667) (lf 8560226089090658467876) (lf 1187975)) (node (lf 129204361715851) (lf 6862963493724590800912) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712269) (lf 9150449853951027707962) (lf 1712269) (lf 1712269)) (node (lf 13355992209000575352874) (lf 936856481008582724) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14026940557) (lf 3473789) (lf 97862441123890) (lf 14026940557)) (node (lf 11289920815357227327522) (lf 6715389547731715719196) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133264076869) (lf 1008926170815397978) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298276040563618513108) (lf 6376063058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 8560280145480326545468) (lf 51129237020685)) (node (lf 138001260109995) (lf 9150368779262130241576) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 122605479329812) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980353213) (lf 7305793435686459179020) (lf 16980353213) (lf 16980353213))) (node (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265069181109560524844) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 891806191083634730) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 891794095583313940) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 747687701855387684) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1008923977362178134) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 6863008546213539004462) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241445) (lf 105015306551346) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3490139) (lf 9002893904764476096550) (lf 1155085)) (node (lf 11611234469) (lf 7822239221555506102288) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 1008911877164236864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 936857580520210502) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243039678521843716) (lf 878304191582781456) (lf 936857579513495608) (lf 1243039678521843716)) (node (lf 16443220117) (lf 7822284264148849655836) (lf 16443220117) (lf 16443220117)) (node (lf 1761367) (lf 882810539720867852) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1098999263142862940) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939724) (lf 864786796906020910) (lf 990899676335767620) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 8265069178910537269288) (lf 12953559227) (lf 12953559227)) (node (lf 123709890928797) (lf 909817291058266148) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 738671708655091732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 7674647265562168016932) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136352529055856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 9298023799943902789678) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 14965997624) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611021453) (lf 3309923) (lf 882798991359115306) (lf 11611021453)) (node (lf 1071961176664260774) (lf 7896134284241535614992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027448465) (lf 8265123242996786741326) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 111057050419274) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 878297595318222876) (lf 134148203937848) (lf 1237139)) (node (lf 93696104730988573316399126) (lf 8265105201110486532124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288983) (lf 1044912086343999500) (lf 6510288983) (lf 6510288983)) (node (lf 8389615675) (lf 7674584201973245181964) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 1008913531129298998) (lf 936859779073704010) (lf 1826977)) (node (lf 12684992669) (lf 9298167911833444024360) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 9002812830075578630164) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 882795692421578788) (lf 2617434119)) (node (lf 1400875) (lf 6862945479326081286160) (lf 1400875) (lf 1400875)) (node (lf 1712331) (lf 9298023804341949300790) (lf 1712331) (lf 1712331)) (node (lf 136904835899561) (lf 990896933999181884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 3375481) (lf 8560136024794692288562) (lf 13892706443)) (node (lf 7583670313) (lf 1116971880479064080) (lf 7583670313) (lf 7583670313)) (node (lf 102158438020456222074355730) (lf 9298167936022699835476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114419) (lf 114355585351760) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 8560199080687033729084) (lf 10537361555)) (node (lf 1531963) (lf 7895981175048344272936) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1004410478975811604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 9002812825677532119052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092321) (lf 963875884313002048) (lf 1044956066809086034) (lf 6510092321)) (node (lf 4362543137) (lf 8264979109117012951084) (lf 4362543137) (lf 4362543137)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 846758099712180244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384593) (lf 3457359) (lf 1044925280483475492) (lf 1384593)) (node (lf 8633859947400709554314) (lf 7895981161854204739600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810573) (lf 8265105217603160948794) (lf 1810573) (lf 1810573)) (node (lf 1925291) (lf 122608700506180) (lf 1925291) (lf 1925291))) (node (node (lf 3422724115) (lf 3383707) (lf 1098976173398622258) (lf 3422724115)) (node (lf 12282388627) (lf 7822194192156302082076) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1117015860944175200) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 127558314950738) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 891820483862380612) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 819747498674798632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 891789697939456012) (lf 1056863) (lf 1056863))) (node (node (lf 1368227) (lf 113262784806990) (lf 1368227) (lf 1368227)) (node (lf 6778691653) (lf 954857686519414828) (lf 6778691653) (lf 6778691653)) (node (lf 1925315) (lf 105014769631274) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 7674755343157132083220) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 8560036937906308562980) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436399685) (lf 9150404811357684154414) (lf 5436399685) (lf 5436399685)) (node (lf 16443547845) (lf 1098983324385181746) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3277149) (lf 990883183661350950) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 7084387473004291375120) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1135012667536048192) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 108864469663814) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 927848735286345744) (lf 936859778536783928) (lf 10537312403)) (node (lf 134153036513428) (lf 9150449837458353291292) (lf 134153036513428) (lf 134153036513428)) (node (lf 48934106488855) (lf 891789698409218060) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445145505848) (lf 1099005867393450088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270359) (lf 963877534318641198) (lf 909835981883523142) (lf 270359)) (node (lf 12685107373) (lf 8265096200508301541416) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 1004417077119418404) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 7231871355800711905300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3350935) (lf 891802890870915108) (lf 1155205)) (node (lf 57727112241189) (lf 6198808649475800924176) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 963865985285799982) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781927) (lf 882810542942093372) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3506539) (lf 8560226092389193351210) (lf 1171471)) (node (lf 3154485289) (lf 8043735258429244735504) (lf 3154485289) (lf 3154485289)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 122609103208522) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 882808886561112124) (lf 12282159251)) (node (lf 1107989974220161190) (lf 9150566931048665137180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 738671709124853780) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599019) (lf 6936723446222775697420) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 878307492936286266) (lf 1044946171204403274) (lf 1826971)) (node (lf 9298023808194401632412) (lf 6862972516317008347180) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 106389051217826615441096736) (lf 882796792805621798) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17248821441) (lf 909808493555810324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1237127) (lf 3424585) (lf 9002893903664964468772) (lf 1237127)) (node (lf 90068884532266470469812234) (lf 7895963147455695224848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810635) (lf 9298113876334496874550) (lf 1810635) (lf 1810635)) (node (lf 1117020816129425576) (lf 1098981670956818492) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 882803389002973234) (lf 7600842263877932630150)) (node (lf 4362412049) (lf 6862945485923151052828) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610195) (lf 8265123247394833252438) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028053) (lf 1004423677142073424) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 954870334661230632) (lf 8560226102284798001212) (lf 12550627475)) (node (lf 67623924949035) (lf 9150359772062875484200) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967399051418) (lf 1004413777510744084) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 16980599005) (lf 76971719983116) (lf 16980599005) (lf 16980599005))) (node (node (lf 15100813469) (lf 1008913531800387648) (lf 1099005860212703320) (lf 15100813469)) (node (lf 1153027620231151776) (lf 7822284272944942678060) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942115) (lf 1004400584847409194) (lf 942115) (lf 942115)) (node (lf 3227925) (lf 7305793440084505690132) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033271307) (lf 3195219) (lf 9002812839971183280166) (lf 5033271307)) (node (lf 3020251173) (lf 9297933711458680799248) (lf 3020251173) (lf 3020251173)) (node (lf 43435743043599) (lf 927847083871420480) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 122608700555332) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3506559) (lf 103359999082552) (lf 10134659219)) (node (lf 16308920467) (lf 774704905331245084) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045589) (lf 860277698176778252) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 120959097602136) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 963877534184423468) (lf 9002902928456405270596) (lf 86322065875085)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 860285396368900132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 76971720196108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10773096719422698307588) (lf 981901280086278228) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14295801989) (lf 963864885774172204) (lf 14295801989) (lf 14295801989)) (node (lf 1597603) (lf 1044940128319766570) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 936830092259754004) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 7305676355290286866468) (lf 1335431)) (node (lf 127005875314855) (lf 119859854573658) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094343) (lf 837765195719196718) (lf 7047094343) (lf 7047094343)) (node (lf 7047274567) (lf 122608700391480) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 9002812842170206535722) (lf 9887652997285959254020)) (node (lf 846771849111306380) (lf 7822284257551779889168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 8265096221399022469198) (lf 62128917192783) (lf 62128917192783)) (node (lf 1076488969238724782) (lf 990900776048754758) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220741) (lf 1008895936393117712) (lf 990906273405468728) (lf 1220741)) (node (lf 31339772796967) (lf 8265069172313467502620) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 936825694683004940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 7674512144379207122956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221199) (lf 107214061568046) (lf 8560226107782356140102) (lf 221199)) (node (lf 139100906021037) (lf 8265105207707556298792) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 122606553071652) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067521) (lf 765693304271880212) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1098968476816965668) (lf 10000375941)) (node (lf 7046766629) (lf 7084252365015470014480) (lf 7046766629) (lf 7046766629)) (node (lf 15772278987) (lf 1116988373153480750) (lf 15772278987) (lf 15772278987)) (node (lf 7584161895) (lf 909830485197799484) (lf 7584161895) (lf 7584161895))) (node (node (lf 5301723147) (lf 3457393) (lf 9003001993354556440618) (lf 5301723147)) (node (lf 4362461225) (lf 8043744265628499492880) (lf 4362461225) (lf 4362461225)) (node (lf 50033483997203) (lf 963886876006727764) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329415253) (lf 1044946171204460618) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429905047) (lf 107212853608476) (lf 7453376421863937851452) (lf 14429905047)) (node (lf 35737953558569) (lf 1134992876326748188) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 7231889365801174908940) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 981891933633462330) (lf 990906273405534288) (lf 1564815)) (node (lf 516151) (lf 783720900679024684) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 936853736994242598) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 990873288056438804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 7674755351953225105444) (lf 13355835527)) (node (lf 102815948431499) (lf 9150341744470226436112) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712325) (lf 9298276005921082507318) (lf 1712325) (lf 1712325)) (node (lf 7449960523) (lf 909834889686761540) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389081661512728588) (lf 3375485) (lf 891810588660383794) (lf 10035389081661512728588)) (node (lf 11215908652483279650832) (lf 8264898035527627112476) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 51132995624981) (lf 1008923971792142422) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 1098992671106433104) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373275) (lf 92369916395560) (lf 1098981670956711996) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 7600842277067709333544) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817045) (lf 105013293236244) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050813) (lf 7674692288364302270476) (lf 17249050813) (lf 17249050813))) (node (node (lf 12953329809) (lf 1135012670153392192) (lf 12953329809) (lf 12953329809)) (node (lf 565315) (lf 864785693971841068) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 882810541734133802) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 8117450179329202356244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476770955) (lf 3359063) (lf 1044926379994841126) (lf 11476770955)) (node (lf 24741897609229) (lf 7822203192758487072784) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 8265096213702441074752) (lf 114912858300615) (lf 114912858300615)) (node (lf 2072805) (lf 1044942872669577284) (lf 2072805) (lf 2072805))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 891820483057057848) (lf 12013756563)) (node (lf 12685041829) (lf 7084333436405832597532) (lf 12685041829) (lf 12685041829)) (node (lf 134705007206549) (lf 860280996711710732) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 127550328922200) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 94568939651116) (lf 9002920942854914785348) (lf 121506840682645)) (node (lf 33539064438813) (lf 8043645199630836695080) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853205) (lf 860290893927120932) (lf 14832853205) (lf 14832853205)) (node (lf 2105567) (lf 1098955282677694476) (lf 2105567) (lf 2105567))) (node (node (lf 10773348923200854310916) (lf 116555749425187) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912860231) (lf 9150566939844758159404) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 1004406082942500914) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 81369766707220) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p34025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1fc520f8b5a483a1edc1e307b54a560f79294a4db16bc936528b878a4a2a941c0ad2505495e0e69256a4d71994935422581a2089290fc3df243d064e0eb81928b1f0ef42c742af87920aba15ac3c9056912562d8849484d707c4135426f83e209ba136c1f104d9154e2d6855288930fac224448f8b62123a246c5b10919124e2d88492866f0f1c19b433b878e0cea19ec3c706790dd61e2837486df0f141b7436d878a0db2116c1ef045908a60f78228845f07bc117427183e209c28f8c08323e1089e0f7822688270fa420945278b5e149a292c5af0a490cd61e3833486730f1c19c51f3819a47ca17ec1f305f909ce0f8827288230fa4208440d87d21032207c3e9081d14862d785208a4716bc29143d587860f522e1c5ab0b85156e2d6855a8aaf16b42ab45558b5a15522acc5ad0ab117062d585c08b7f16ac2df45c58b56171220ac3e908294a7630a929ea4fb07c493e45f78bee4a7290dc5af243548ae1e3922aa5a7017411542b1844e08b431982b08fd31fa40d247db91321f6c0854887914a221a410c8d51041423e84786c4a5a3054c0c4508f909623227cbcf97211d4b3e0ea83d8a59b076c1ec52cba4ce232220ac0650c721052964c0d1019a00a2963c0190bc2082a962c5e9004208aa961c3c70df204cc19c52c18b461eac2dc5089859a0b3c5534f999f32135c27884ed1fb53e667cc84e509c23f727cccfff09f246227cbcf971f3213e48444f9789ca13847cb52bf838e0dec95ec14902dd4aee272918aa573057406281c2a56f1e8c2d392af096e222c44688ef11c6226c440925f032e147295ac6090cad4ace0e488a7256305bc3f2c8430fc94abe0a68733096e1532956c73b06dd16f62d185bc87f300f41fc4f399f36420c0b28f38a5570f1c0998334a55307242b685a30f46497c953c711254b227c469c8d511a502ae0558190a54718bc32952638c36498a950cfe1232613648c6528da016465427191d0a12b0f9c2844bd397a62c5c586837915f102960a880a50311423e7ce909509c6423a7eacfd522be138c89e4bd3a51a2f841bd8bd2a53f010414d820aa53b17a4010822c86e30f141b8480d906e203294dc1d10362063294cd2932529413e82784db09a64142827d06b09ce413a94bc2fd005209940ad8372a52b016411652938c6e18cc3ca529184b20dba174c1eb05d14a3e1648c2ca51b0dfc1c28c66a5171cec1b8528982660cea943c3e90c5a10428bbd17722fe11d48c3528583de18bc11443d78786076c1d383d6a507074c1d0859d24fd0dce1e28372a5030f1439d8372a4ff054c0c7527d8cee022c138527b83a602ac07442b387920aca93cc3c303aa0f5293bc2af24eb1a6c34b85f887b71edc1ed5273900a1f2a938c7830ef21c9a937c79b0e9d49b609a8524a40b0f8c332920524d707a403c8256909722644255269a42a042a933c8990fb5499642687dd906e1f72931c047041549862f285e70e8d47de31c91f6844b1e243c282250569497e29b85b8a4bb1edc0f183d8a4b71ec41ec52598f3e0f4a92bc5a30f4e12ac2dd5255900a1fc2929d2450f5a1e52928c3e90b6216bc20a45c78f6e171a927c07904a9204e46d8812a49b0b0c16c8a7c8b8f16ac0f185c686570efc195524b8c1e082a924c0410415491e44e87e191c61f82922c7370e6a17e2105c1ed041508ae0f7822aa3ef07bc8fb524387861ed41ed524187860f6a248c5b101aa124291fc83f11472294451523d807e03dc014458f8e6605341ad41938b56163c2e141918322069c0c952278c0207f2394c0e700e117ee2fd92268e4b1ca43bd8724a45f08fc13b81faa44b1d9c1db45fb8bf6184c88247c5847e40ea2fdc615207600d40f28611225e17ec912884b0f8a1fe4917523b83ca09f40ff522587be489291cc1db028948de0e88144a46b039c88e523388364412918c2a3214148be11f81fca45b11947ab522b8e0604fc19c522380fa488a914c4252259489691283f2a44f1824896522589c2449242ec85d11b62112911c07b2443050c0a081c2a43f180c01984f907e5487630281fea4371c0c09f8524a43307240d285b90fce23bc44d5217821a48563fb87d991721f62909c71b0e3a1e52908c66f0bf20094138520f8e72155a906c5ab0b8d3ebe7d8830d1f8522d618682ff1f5d03e60038005116903de07c80f70385124634e8490a4170f2415852098b621a7424a48b58d560ba2401c5b109211f263e48802909f236c42e47bd8f7a213a000c0070002188410a480591b6201243dc135038520ae3e4882a8f871f0c43d47bf8f7e22d240cc7c3103121463df8850a40f218446688788fff1ffc46e8814a40b10dc901c8651015480646e87fe855b0f2415648658f8a21928ffc7ff11ba201a3fec8db0ff9205e1f383f89013205c46688088fa7228446087d2a3fb04e409e8028a3f704ec09b8028a3f304c4097802887b30f0c1ec51f780ca08b28fac82d11de237a8f9c7810efa096c15851f183de0aa413551efa3de134c2739102a3df441426d9124a3db06a40d8818ea3d707bc01085e9045d47a60d581b3031d479e214913a83f707940fd51e58f021de40a98370a3bf477c4ed8913059226428efd1df133e0b1449251e3858e478616e8a7aa3bf0b1c16e8906a3bb1e043bf805d00c2070a8edc2c705ba2a228ecc1cf07a5) (ReplayFast.packedGroup 6 0x21c13881610bca03fc986822ca77b49f40f8855b010e056413885ef0051339629d852f19b6158467253bb847a090c8375233a25a48cc88853b9827e149a9dbc72d25f14ed63768712a7674c34099830102894ec60ef9240a75f482c9d6c77d24814eae3378270a4b70e9c92d4cef874a49e265cc1530732062265bc3c502a6070a55acab519de2b3c2508cb8956b2ad425584a3196d2ad6565849f15694ea634e80d509254e2e096938aa74f01fc9d2c66f04dd4a061d09280a74720b41ae53a19596127465b527f894e126455a465b8b2a075c93f46598cb2176c32d412181a208841594115822a0484014539f806e02d29c7c69d271d4e7615681b906794e6e3968750a6f74dec0b75399826e0cd29cbc86f11414e5616d82d516ad4a262dc92890e9d4be63ce92f8a7274b24159444388861e0c2ab539187d615529c7c0d505654e360a9818ca7171bc419544438aaa149422191fca713124493e92a8a70f110c0ae8558a4bf01a403691f924be00a29c0c43d27014c96992886c90e71fac439538582b2070a9c1c7b70b894e063bc877d0ab24dfe0d98802a6fb4c040b8537b8fc620c2981c1490e5e4c0c0b853798af6170a9bbc03f01694c169828170a6eb096c9055373829615329b8c1b30ab14dae10c82af055a1e2c9b5536f889a156a9b6c21905664dae0dc833a9017499c40553698c720194209536784b24aa606a92a8a6cb026c9b1c7d11099493601c924d00514d8694485b8a5cf1ce4973535f90b6052c39681a50a2a15329aec13302894d6e2808816a6b311bc2e25357911a227297ac7af25e94d563c29306a66305249985353829e0544014535182ae070a998c3832661496e0ef925aa69f2234435528182a64a029a6c6fb0f291ade35b8794a697075493f5349907e228c2de533782a64cda9a3c02f013d4d162ab87830a494d0e3dd87f103fd4d0612c930703664a02987c383261d4cfe2b7933d8f3a16ea99dc7b125994ce612c87790efa0dcc0d99306a66f096498393358f0a0dca999c14926631cbc1ae532f8cde09b2996c617102d3d0e1428f4290f716bc43d532b918e20ea42cc85911414ca608c811100514c9e128835ca64b220c28f52dd816e067c96e532382aa4b9a948c7a72522495a990c7af0b224b0298fc2ad05661a5c138531d8ff6213298dd1fb06754c66061847ca62f1d142ad53158a5e4c4e1fe93118de204b428f530f8e5e15bc3ce9290a61b04cc19c530b8e7e055c17d8374a6130324983c25924154c1644587dea6071d44980c7e511d54bfe0a6854ea4f7032493d52fd80b208aa97dc45b10054be694885baa5ef18bc11552f583ae16542e252f38b221712978c62d09194bbe0aa8558a5db1a2c23d52eb829615a4974c72d0a9d4b9e21e8558a5cb1d8c28652e383a204740c552e1887a124296fc15f0e8a156296ec35d049e482a96dc0c924154b669238170a5af48fc2dd52d58d160ff423e52c183c212cc2e252b987fa10aa95bd24d00e14abe0a5872d096e1532954c69d24154a860ee85c2a53318bc94a529789664832948c7512513231c44e43db87860f6a93bc80d0fdd497e08a8144a4b322b444d524f83aa4902926c05500ae070a91dc1db248148be0d288b0a44f1e742b785b8a43b07cc94b52198b464862158c1ef0561484637692b6a40b0f1c94451d9879249da844c1ef253123e629b92a891ef3e6495048f58f46497a479c1f1242123c6165908891df16b495c48e38b4a4aba470c079240923761e4929091b70b6c92648d587764962466c665249d2306018921c916b181491d48a583ca489a394c0370e512266300922e911f0c2c45a42e583d60b920fbc1e503ed095e0f4825684ab07a412a443b87c610ea2ddc5a30b750cb61df832c842f079c10b421383ce084a10ac1e7042908460f38210886f0f8c21b432f877e0cba1acc3bd06b107f60f281fc83f307940fc41ff83ca07fa175c1eb05d50b9e0f582e690870eec8ec43d387760f4a1f9c3df07e5132e1f284ca88130f8420444c787ca131a267c3e5099d13261f284c88a9f16942a7447b8b5211ea3f5c8430fd5210642188409067210c41948239086208a0d2c8a503491f8e45287e290e32294438485b914a223a41bc8a510b5003e41b800e906b20dc41a47fb906e1fea3e8c8370fa1207641b881c8f9f22643e748bf918222fa437c8c110dd2166460885891072354441485791aa215a463c8e311c12236471888c915b23bc45647c791de1f1a445c8ef111521fe477887e90d323bc434482d91de20b240fc8ef103d22e645c88c6912f22e444b4829917220a244ac8cd1129218646688609023233440847cd919a1f32413c8dd104d203e46e880e9153236c45447bb91b61eea43ac8db10e91dde47a877691db23e43bb48b791e21dda458c8f70eed22be4798776915b23b43bb4667916e199a2ecc8ad0bb122ae45585d8915322a42ec47ef916217623f6c8af0bb106963f681a48fd71fbc0d247e78fd606923e3c7e70349003e3e3800e8f831f0400747bb8f76003a1afc3bd06bd0d6e1de835a86bb0ef41ae454d8b4a153228dc5a70a3514762d3851c8a3f169c28f44798b5211e223ec5a908f910d61f1843488730f8c21c443387c610ca266c3e5099916e62d185b88b6b168c2da45b78b4616da956c1cf25814a7e1e292ac87f3)) (q (ReplayFast.packedGroup 6 0x50cca15810d09c6137c6da846b1b9550ae5e98d73163237443008daf179a00c40ff87f902d2372ca1584e3288311ac6da54378ff21f3c04f4daf97a636bc6b94b1997a635cc6d78b18a86b09d4a144b19979a50cc5e98d730062040c1e194350b9a181c3028db51ba650dca20810d0faa21d4a249443161e1b8c58c5443835a06d4a214b199b961e040d683c31632170c6e18b130ac21332a24c1ad036a0f0c23584fb17ae2c3c1d78188a8832f4c6b994412869511e0b183c50786059c0b48cfb1b66511614e83b6a86f50d4a1b8bd31ae651063038db5179a51042348dcaa8832f4c6b986071b6a059ca1dc46d19f550de5e98d73286a181c6da8bcd020606b40da943728765104a21c46d031551065e98d73286a50fe303943d88d236d2a1dcbd31ae6181c6da83c3163211a45e98d730c0e36d43c081ad0786372c2b58b1308be1712a1bcbd31ae650d43028dd3179a040c0d681b507861d843b1818d0d0a2baaa15d267285550d65e98d73179a00c40ff87f924ce50cc0859435286e374aa1cd4231b5950de5e684d10c16370c27183f91b6950d65e98d73179a00c40ff87f91096499c90f8db5286a1344a065435979a50aea15943381e2370aa15cbd31ae600c408552cb8d52370a5e6cd3b17a635cc5e68daf84ea50a413b8dac979b50cc5e6830f1ba62f4c6b986051b6207fc3fb88291b5e08f41a64daf979a0c3c6e992cb1b612f365e98d73078a0f1c6d9941d179a36bc18480fb1b62374c17e86050d4e50aca1981ff0fee22e496586c4a8672f4c6b9802d006a33ec2368db4a857370c1848dd309ae3712965c70d1b892f366d9941d17a635cc1e283c9179a4b2c14a866f19f609cc0168073285a1fe43e7942aa85b2f4c6b981f7047a36c2a15cbd31ae600b4a0e809f013605ac06e8dcb284f118c6df52cb9b662f34a0e8bd31ae636b41a8942708da36d4303803503fe1fc440292ca9013000c002825710120baaa13cbd3053d2f36a0e83c5078650b45e6541d97a635cc13a827d28554b2e935845b1b792f4ea138bd30082492c6d892cb283a0c34a18c3cd1b6550769658dd11b621e043c78dd30e421c2ca0e942707925096a1282b905a201bc5445425978201bc1628a74a83b4a745e952cb97a60104a1392cb04161864a1252cba84e0f241e1806f25962ee453482c917bd4b2e6e8942717a6498c6d68db10f021e3c1e483c304f236cc1868dd30e421c2c55482bb1859498e1e283c928392f4e5e98cfb284e50a413d8dac97a733ec5e9830b1a7600ac1868dd305fe36bc6d892cb2862498c6e885fd0fb6134427c8db5285f011c30d8816a4c72f4c965943119f60c2c69d802b061a374c17f8daf1b62183c931942f0fb550c61868dd31b62509c1e383c317c22f1438583431ba2092c5a452cb99f62f4c1858d3b00560bfc6d780ef061a374c35587810f1e1c1c39094312596498e1868dd3284e180c6da824b24c550c618687810f1e1c843078dd3061634eca17c4d109f236d4023881697a733ec6d89427078a06b40da83c7078636cca179431062234ec0c4816515ce2ba4575834106fa2f4c36c8afaa863509c67d8db3285e36c40d681b5078650c469d818902ca0f3457554319ba6509c6d887810f1e010ca198dd10e421c2ca185433a84e492e125924aa8630f141e1811b17a550be140942aa85b0d44a15cdad28530f141e4932ea84f080494e8201284e50a414c8db28fb71aac07787db06824b2a3edc2e90fb6206a965c10b25961b12a14cdb11a7633ec0d681b507920f0c1bb8165079a062456c8aff05862c52a13c30b1b660c146d78db106220f143c083c70f1e0f0c1e69427051e36b41a88c4306861c8c6335427861636cc1828daf04020f141e18b7306a20a3c6d654259b62374c3c0878f0786374439082430e162e12a11c075013d50863e687f4a6b701149ad541f8c1a205aa0ec07f04d54856018810b242a07f2a0dc1450a021c8aa0cc6af01ea132a9adc61726b5505e0ff94158d8a22e43fb5413808a205aa08c61707f1503e35586c4a81b18341fc540b82460512a04c3c70792501e02c8226a80b0ef439788aca63b4c740fd54038bce1044293540183e207bc15753ffa7fe129c24c8aaea7ff2b0424e8ca68d6f1ae435b53fd8e5e1d429fdc2f702014dd601492c926e94fe601881f6a7ef482c159825d043a17e29fac1dd026a170c3bd8526a7e71bb42998710a7e31f54085488582ca401a437c1b10ab51db605e888510fe21bc44d847d0eda4f429f7c1db07a94fb60af87450aad1b5e3d686d70e454a263ce9288a7d71ecc39153e9818a031c01453e78f664f629f2c151029e4f8e035806700514f860ee92f38f5e4bca9efc14927bb1cbc1ad538383c64e0a9edc79d0ac216ea9ecc1d70b854f5e3d993d58b16170a9e9c7ab27a3073425385bca79f1bc4096832ca79b077c92153338716094499953cb87160e0c5e853c98ade05c25cec56f17394c0e1c19302a78f47ec01482ef067148f603f81f124794f162b48567199d4b6696c85b882c301bc0b053a382920e0c39793a2a787469c8c7841b23a54f068a29139275f106c8b14161a76203243be82b300b21dfc3bc877b03be4ebc92d83c300d60f541d2838f07464ef402c8161038604cc94a93bf8bca176c3434c01a77e30042b18afaa77f15842b78af282c3) (q (ReplayFast.packedGroup 6 0x22943fb88b90d8a1c2c6a14d7385c200d40838237114a1fe4425921f006a041c11b88a50ff2499c6b98d2101e2138c0854d73806a041c11b88a503ea35cca238015003a18f4083820d084a3b146c4c0e7049a01c26b9c7f9109634ee27183f29a5b33943fc4d1d88b6397a170cd0f020e08dc17088a503f200c413a8d4b24c60c04a1842e19a1e1fc43fa87f30ffa20443df81070c4208dc68a8ddf1a3a192c0838621046e09dc15182e104260d0470d4d1d8d46513268cc2a31bbd34561e283c90cde374a58cc0770a7e10e2083ce6508da39946969451020e34ec3c981bf035a0f241e1845f08aa124c0748b191a2a347468c8d730d4611d463b82c518612c66732845f08aa11a47498df71b1234b430081071a760f1c1e4940900b208c411781fb0bca1fc43fc884f0f9e2c646f280751b9603747468eab0cca10e46d984369bcb34b40838d3b1bca107c6f54b199cca117c2348e931bee041c1e283c916320a4c13980730136027c06e8ed302d6390a749ce6507da512c6c44e659b12041c7328e9304ea2c64751827719fd3a8e1428d889d3b343c13f8dde9d2737dc6c48d2d0c0207fc6fb8d891a5a18040838d3b0ff2212c75183f3084a106c74681071a76118c74e84db1d253a8e0838d2d1a7639642108e729ccb34b40838d3b1d46399472c4ebd847e07ea751cd2d020e34ec212841b08ce3a326fbc1071a5a362401680351a7637dc72c8d0f1ccb119c20f8e649bef041c6968d89005a34ec236845f1a2a107c68e4d2d9bee3624a288035005a39f42368d2c9bef50f408394090462514469d8ea31b1207dc6fb8d2d08da119c73e84171db137dea2894531bee01d46c4802d287a07d43f887f9109e1f3c425809b013e037476c845f089e118ca1d8e7d1d7a3c241f986650ace10e2a29d43d020e0f1c1e48059045e1794a289409046236241e28b19052609cc14a8e5300e634b401681f70ff21f3c04d809f01ba05ac76c84631e1150f6a2881071b1209d413b8b191bed362608394531b1250f42368d82a8af0aec1688c2aa8ab0d045494d89820e50f46c44da78f96213c21b4d89a8a651440838d3b0f2606fc0d68da71b12360c67b845f08aa124c6c98d8d08ea03a435180dd1565514ea2881071a7650f46d3841b1b11512e083827516320a1413b944b08da33faa28c3c7020e0f241249284a89f38d41848dfaa89b119c732544b84ea09dc58c8ddea89303c4a23c3c5078e0bf435a8ef0a88b03c46cc544380ea01dc6ef8dc51cbd510614f866f04e549de332927724d52c661e283c7079209b458c826aa87f0a3ca14543d848a5022a1dd43b0c0217fc6c1543b9cfa181c6d3543596860b145a454319bbe09f471b542d878a0f1ca13c0fb05f9507616e82c91845315619f8c54a597138c6cc4efd8c221d843734e3391721b126e9c07f04e5372e03a809a9b8b0f141e48dbf8cee022c1394dbd8fe207e26dac665086d36ce23a8ed30a7e3b126d6c28503f535ce3c98497037e124c6968d151a3211d43518ab29a770f1c1e48cfb8c7201941174bd397a633ec781870b1df933ee387870d1e252f4e7168e330e1238d258cc5e5003608ba083c1071b6a2f4c6b98b19005a50ea58ccb191b7e041c6da846d08aa33ec6de80771a7636b43fc87cf1b63037404d4dad99f650b469dcbd31ae650d413f8dac9633041c22f8db4820f37146e58b191a76041c6d884f3284d36c65e98d73006a181c58c8d3b020e0fcc42688490ff622e40fe81ff283a36cc1878db11ba60d1496586c49b8b50f42318dbf08463712a13cdd3061e50c46d84dc380ee50da58ccb191b86374c27c8db50c26509a6e1d4271632185c6e1543980b6104aa13cb19284e370e6da84e31b8550ce03c86650871509e58c84d107f1374603b809e963350cc5e98d7300622c646e592691ba22f4c6b98031287e07fa6e8cbd31ae60f141e18275283a50d46d98dad04fe33ec6d7c767030e0eda58ccbd31ae600c408381e51632374c3028daf1ba223026d7cb191ba64b2c5e98d730c0a50cc01887f90fee499c45c942696332f4c6b98031020e2c646da86071b5e1fe40ff8dd1859607f26d7cbd31ae6181c0188ce590960fca58cc55d03761e240da878f0c2e0fe436f86e31b8a370c2ab8525288e2c625e6d26903fd2c66a198bd31ae600c408687d7112a11546de853f19ca15d2083cbd31ae62c646e886011b5e2f34018943303fe1fe4933810b179a50e46e981071b96134427a94111b6950e60838dcb17a635cc58c8dd10c0236bc5e6803103fe1fdc45c87f924ce50cc96584f7284f04343638749288d041ea139441020e374c5e98d73163237443008daf179a00c40ff87f924ce50cc27c810a820f041c6d994272857061c1e283c30eca5112a13d4271b6a11a467d81071b662f4c6b98b191ba218046d78bcd006207fc3fc87cf020606b40da83c31b96062c0b38aeb052650e2a13ccfb020e36cca1583af163237445e6944302ce372c2129426a8872c646e88bd31ae608fc1e1824d15b150ae5e98d73163237443008daf179a00c40ff87f90f9e041c6d9942b1b5a0f141e1884b243e508c6e981630ec60edaa15d429020e0a4c6d941079b8650ac5e98d73163237443008daf179a00c40ff87f924ce50cc67d8165020d50ae5e98d73163237443008daf179a00c40ff87f924ce) (ReplayFast.packedGroup 6 0x3b7425285af0b6212646545425854608529dcc05b081d4b2e77d8f0d084e39ea3a9c79d0ea516563d7859527b149a659592678ac22c8a931c74502be0dca912c1ef03da093290bc5a30ad61b0c47a92a50e253c4e1cd928a9e130d3c1384eab80a6085205cc0b9034913362e984cc9bf70a246fd4e658e72154a719c74b165537ee0b2921703fd379603b809a9b5f05542ad4d8d9c6617626c4c7032771196e1d0865a9ae7097c0ad836c901303d41758d3103fd095e40485cd03f21fc4402881304ad2026173880910321fdc0fb4d718b9a07fa6b4c23303f50b9690087f284af0b9c17285d3001a095a6a1c7f9109634fe01a860707e5304e1c186c68523304c14881830c0e00d42688d889a43181c6b94d198f4a0f4c69a87129a0f0a741e283c31b5d304e0c182e1020e38046878d4b1a06041c1198031182638dc6838e6503ed341e07787f110260ba43578e6a982700c407781071a0e206a148c18305c2041c7558c131c02343c6a58291006203bc6ef8d191a420a8c40d4d3190261fc2690c107046a386a40dc81b0fe207f42e685c905d21ffc109481b8ffa204c40d4d1985c2380468181069a0f0a4468c4d03863e386a679cd311bbd304e755818305c2041c01a86071826340c67980ef1a0e0c7c11a81fd0fe2204c17486af1a4134563e388389827304c68a84f509b6357a68acc131d4635a4a158d7109c2357a622c31f0546084a609cc450522375468a8dd9020e0f1c1e483c3063e304c62482b9178d345630380351b190a461489262988b0c6468a8d3f0c0e00d46c68107188a0c7c6a14d158c0e00d41e283c31bca03bc14e87631a2931161e283c7079231146098251178d37963038035020e37946fd4ec581ea3b12778c6071db300d40ff4ed38c0e35d601a8d749d8b1abc2664eab85c20c4a732c27504fa498c6ef4da1863e0d2a6ccc2a315f9363613a8d759a5a07fa69ac84111b11fbe175881d0fdd34c6151810683070b846c181831af534561db816319ef04343ec884907e5339667288c88b3734d427c8da8830733dc0c1859a988717b4373418383064b2c69a41839aee0f141e18c431b5213cc6d08183062a0a749124c439a2a35d4083831f078a0f1c1e1830f1afe0d441e68c428b3735dc67b859b0b9a34546ba8d9901ea36322cdcd770b3634c42118d9c9a6334d4083831f19ee0f1c1e483c31b26039c0918c13151e0b14624459b9aee166c6cc481b84261744174459b806603bc083831f0d5e0ba4672881a85c30b842cd8d311b520c246e9c1bb035a0512698c2e10b36360c67b8d31285a34d401983c5078e0bf40758d9909c2394a698cd9909c21aa42f68dd31aea34c46c6c46f08b636846c680790cca14fc2669207087134c62f68dd31aea366427094451a6a0c046bd8e651afd166e18382e11a62166c7554e55851a498a67fc3cd020e08e41e483c305463b1472a459b8b3633fc6834def8ffa085267fc2ff287e33fc08383c90786342c6f7823905460f34762c20116b937bea1f8e5519fd166ea1f830505fe166c69e8def006613e40788e5382161f64424921e8b370a6c35e8107078a0f241e18e531a86386427c827905462eec5dc8bb70a160df41bd8bc30b362b92729c29b253a3b1408382a30d7a1e043c783c90786092c3908e530e1650946164ec585363952755cd0f287e0a6c6ef82ff1c6e3a5e70d8e55820e0f241e18df69a63041c1e483c31b5234c417f943f0536395471a8df91bef09e46fb42e1820e0b8430386051a1e39ac74183030612345470d8e371a96377c11a80311d2609f49fc87f924ce042c26c8e729b130fcc42687fb1ae700d46c481fc9a3b13841f942e19a3a0b846b98e971abe041c11a803503fa1fe442583f309aa358a74bcd731a3a3a5c751c4ef09c63b9274bc107006a3792749c0eb289135ce68e82e11b1235ca715cd2d03f535ce6a180351c56138c6b94e8d8c1219426c4c233020d347617081071a1e39ac6a580311a3a3a346c484e501e249a2746c0d90062041c74183031c3638dc11a81fd0fea20441418e931d19347668e8e8d9a2a377a68ec107046600c4746827503f61fc44028d1c9d1b041c1e483c324c6377c13b82a3114b298c5dc82dd177d0b861708107285a17b418088a51a1e386c71b8dd3046a377c13e81f90fe220147464e9385460f3416f4e8d9ba6377c0838d1d83ce0a8c4668d1c9bef0a8c1e68bb8914b041c01a88a511961fec6c4c23303f9229601a8309020e22946908d311a0e13846f248a5860250b42ef85ed0bce0c246c488a50e0e374c6fb8e8d1bb21c346f94e8d9d1a38643868e4a9d1b00d469688b49ccb041c1e483c3079a0a8c0918c229bef19447894dd3878a0f246e948a58612362401a8107114a379611a8d729b13362477884d51e05362627684e11dc935ce69681fc914b50b435382e3289e1b14171944f09c238aa170c1f5020e08dc17080351ae60c24a1686a7114a1fdc45c8d891bc937ae27086c49bcb34846988de51a0d36262128427083618f4083820d049a36226f2c4e11b671c2c3624d899b12039c7664d89807201c402d8e969ae70b84083863d03ea08341e283c71ae6357c6798db309c235c435a82fd002a36226d9c1070c7a07d410683c5078e00dc6d98d710d6a0bf46c4c01d084a36246ac4db39abe1aa401a8107046e)))) (q (q (ReplayFast.packedGroup 6 0x355e08c85fd0f221e1c0e0877f035e06dc185828f07b2482c1b98d791afa0fcc6ab884d0fa2118c04d80dd1c8d35f627084ed1dd1355e08c85fd07e6213442487d11172026c6ab80dd0d52118c7644d7980ee01d46f44d578136027c60986c7071231941648c189aa71b1c07a838305d535261858e3b0d7a04643bf878d0e42387c1e6870b17c135161f99363013d350602485451a3a11a46c383111d0d0b9e40982e69a3b347408c4d3981ba4d9268ec4631651331e55c8ac7096e2b0a3b2c1850b5616b427f8764993f1c2c6be4b37813e508c0398077275637a2594c41b084a03047484b239cee3c1c68e8ee88a8b01242a28b231a9e106c08c4b2388ba046420f8d5c90e7331c6668563165115160608d5280930124591854510e62cdc08c877f0f1a1c7c64f8d390a7e10840608e949a7316ac2d785ad19d214bc66d4c9f8b5616b42d88ee90a7e33a4658849908be3b4259bcb23009215144398119166e1c2408c80c11d36117c20f8ed0966f16ac2d785ad1e0e3bd429f853b0a66335a439c1191d6e10840608e8a898b21cc23d4407898a101c3dd4b2b8b5e16c4310861f1b72105472e46c9860a38122a2cb23009204643bf878d0e3e1b247318e871cee13a438485450b5a140c66345458a7e39ba2a1c5450a8648ba364c78d00921dfc38f8b2302322cac364870b0e1238ba595cb2b02311b263648b2b884e3c1a364c02f0bfe16ac2d684f307e6212445c8503198e33342b086c896470464333cefb084218760608ea08a830114207c613102d012608c861d166e35042a08eeb1cf601241f2c4d51df5012630e8119166e35041f285411cf600bc2ff807707e621143338eeb07c6012407a83091c29012608c87bb0092106c7504049809216bc2d8840e8ccf07941888da48a83150433384db09a639da333ce6f09ce3ba22a0c3e500ee150429f8e6f0bfe00bc1f9884d0fa2199c04f816302d615a47248763199d27e633786868ccf0c441428d9a8a8316b404781af036e15046a48b228a8316ac2d68cc302c605ac69c856f199e1d8c1888dff1b010f960478eb11d76398c2ff802f09b60fcc422887508e20f947628e0687cb125c75d8eb109b600bc2ff83f3108a0f942d585af0b6215045958cbd193e27e426184c5017e0304745861f080e22a43dd868f00ea11ec438866696573aec04781af036e15842b18d4516563526187818e9a8b023c0d781b70d0a1d8c188818f1c8236441448aee9a83185ca094d398b5616b469c8cc317d615bc3428cc89a7316ac2d6856d0ae22fec3428cea966f023c0d781b70b5a35b46ab818b1ac214fc69c8b37164534e66ab8d6d1ac214fc2d585ad02d6352469c8cc30ade1d8c6644d399ac22cde26d94111a9d18760478119035e06dc30e8d6d1aae062c6eb807709a22cdc43a8d451a7200b46f887f90f9e027c0b58d49060635026a2cb3710ea13441838d419a8235e46b04b378dbe16b43f88df11a720c346a48d4502d635846b3853f0e1e2cda6f8c601005a07fa6ebc61d1bae0a1c6a44dd7861a0a1469c4d798a7e3b1230ec11909a214046bc8dd700ea07a46f88efb1dd63aec73d83e50cca17fc01783f3108a213443a83091c2a03d435784cb001e22a428880490c3a49447504df1823213442808d791bae01d40f48df11d623adc73185ff005e0fcc422884d10ea3b642e992cb1c0f0c2470352cb9d620f9475b84d10b5e16c407a84cb001e1444024840f1d153b6643a83e500ea07a41848e0701ea1abc265800f11521444024861d24a23a2a6f8c6651be239bc29f8b1910c61f0c76283091c0937c633285ff005e0fcc422884d109e1fec58c83111132366a6ebcde31bd237c46fa85ff005e14fc1f9884510ea3b141848dd69af3140426881191db20c446c38da51b3636442ff802f07e614fc42288751d8a0c246bc4ed98a02134408c8601005a37fc9ff829325963b642d585af0b5a39dc7378e630a7e2fec2978bf2a7ff13442808dff011e16bc0d781b70b5a063ca188e771cde398c73d8e3b0a7e05ac59686df27fd50c601686011db30fcc300884d0ff63b626ffc02d0c020a241878e3b1ca23924720853f07e6211443a8ec5061237faa15c71111a622ba952d2a50e2d3c06301908f07e53bbe44187e69d4f048c285411982323bbc7538f00a7ff16ac2d68b330a622cda667c5ab0b5a2cac6648563199d19de2d685b1011619dc22447658eca167a78bc0331ca53a9e2888ea7018316bc2d893b8817f02fc06087ba9e1b234c38b4edd806a38aa760c33906760bc4598c21f0bf10466a1e85ab0b5e16b47868b3119ae046459785691d82338a08cc119036e3b72598c119036e2cc476ed2e3015a4ffc76e4b319e1a2cc4760c11902461b8ca15845f0a152cc6a1885af0b5a2cc2740d241191104662d585af0b5a50eca1e8f0d0232335c777853f09b63b0422a8e8082333c342d785ad0b62157c2b68ca5165a04640568abf09423b762338edc823316bc786855f0b5a15b459681af036e062c08c8eef09b61374740932d1e2d50f6231942aa87750f42d685af19763c34a1d8ec10a7e3bbaa1dc44f0b5e16ac65e85b12876326aa1ec5af0b62326c2d58cbd08c650ee24c8edc966333742b18b30a86316bc2d685610ade2cb29ffc5ab0b6216bc9ff542b9dba16ac2d785b12856329c24d8cdea857) (ReplayFast.packedGroup 6 0x207c19654b1838e0e2446a54af8f161482a56d48528d62d52a55c1e1096603a26dec7fd1b7952a601694211b950276016809d284350840fd54a78efa4ec2a52c14b26fa4e6a0bacd8115f105ce0b9819502e9520627c8ed2a8a352041679450a90328dc16a8ad2a893513ca408b5514e60b045df53b791e251245aa93b714e5528e20894a181a20ab29e4d48b00ca4f22a4fc361076d52766688c810682314aa4dc2d305aa2a7aa4cc2d305aa2aa2a4bc361063152565c1834116dd524e61f82bb159d524652f82d51761515ea2b82d305aa0af453e548f80c208b2a01d40305960b3c64a548d98820aec568417d80fa05f2a43cacf05a232525b3c64316cd513ea4382d5057a0b3c52548f1a89e23c416982d514a15216a4282d3057a0b3c5ae5485a90a2e0c15c8b64a9170194115546f819a51baa44c3d31a6a1c5a75ec6ef1d79521ea438a5d056e2a1aa43c2bb059a2d92a2bd457154e0ae4543548585960adc615544fa89e23c452e54838efa4a5a0bec17d01695206a4082c305b6298a10ad1ff0429520652482c9168551fe20c9058a8fb073c9a444838906019420853cf907a20849e7547b80de5172a3cd47705b22f541fe8bd8a8ef51dc5a5485990b216f294bc1e1252d51de1fe8b4e968b2f1416c8b44a8eb162c6cb5473839e5162a38c1c928b151be03f82aca8db0ff428f5395a72a29d2a35d46b058e0b645a1546b96920b0c5dc5469839e14ec9a4546794da0b745eb54658c922d5291fd2ad247e210a9a4c7ab2692210a5abcbe105b22d5aa31cbe128c30b7453a545f8e6649625e0c2c917815176a2e82c9058e29a2a2ecbb905ba298a5f1cbe305ba29daa2dc1230635516629d92a5a54a16f2a29c2192409514616d8a389e1b1bbc38b40a18dde3c3204ec0a100060272943c05b250d513e16882cd170551362508be8a89707640745449a89229a416c8a48a8930b6c16e8b48a88f054c1b8544581920ab2a1ec8a1287722fc3525431858a2efaa01cbb105a62e129ffc1d303114fde02d8410a7bf10947ad53cb8d5603bc17553c98d3a387a9e2c4831c3d4ede16b8bdea74f302c5e893a706fa4b3c5ef53a795ee4f2c60548098d5e20229bad40126e94e1693a93f69b6717f46d94d798abe35e2024c23b009134ee0198d3a9bf700b46fd4ebd8f323af29c0c561276d1db624e876ca6cb07249e452118a624842844d4092111391e3148e469be307246f85363805e0fca99fc56327894cde1ce9336a5ab126c96a52af8ace4aba47ac5a311e94c8e1c193dea5cf072499f52cb8b0a4b9a466c587264507a60f488cc90871eac421524b8076492a6dcc4ad1b7149de14a93a687af1ec41eb5269850609dc8555263834e06cc0745255850609dc8534d758c0e13d46ba52518882033c2474b238bfe00d459152178c5218ac3ca4f0983ca1eec76cc7f103ed368611a8da09d7b14dc90b4eb78dde0caa758c25924c53a5603f807b24153a2e2dd939708f939de2f485e10ca139760d881a9031532d600e813928052ac67208ab1093a12a465a4ab19c822ac424d8ac89c8f19a430485f89c83129c25284991565387e31884109c2b017c0e14e0d8836109482c4e078b62032c0e14dff83de0fa431c92449be3158c2dc4de9912a21e26eec5a30b4e33826ebc6950bf136e62bd843d270217140d381ab0ab236c63c288029b3702f4251868b08f9365e0f187b70b85364635a86e69b1b01fc13848ef83b223bc9f185ad270936063da923a9afb1b7c3924d798a52238c9ab85b69abb07240b74d5785a60b745384d538d560ba26a4c8750995350607892149a7349a45924d1d848a01c2266c53f099a2c62460c1e5118249544664ced81e213640854cc7902607ac45482eb0cba3c2264fc29504e131165d5849917212cde905822e965706f40d78b2982060512591c24103f923ce057807087c7108420d8e7680931884622400980922cfa003c119000e0024227845511e60f8a55ac563148923ce22a844f023223cc5948e6891e71154227845702322ca404781af036e361c73d830b1c76063c0b580dd011e04640e081af01d21a8c522454582d6027a1f1cd5d084a353a024cced0ac633c2004c02d0232001c2d685b1050a1b243fc87cf0cda113c22a8449165201cc6d88e68800f01242a28007001211a408c8d1d11e639ba004c11909fe11a4016860100120f8c42687fb0d9300b430082851d790f8e2138b22801339dc21484631cd1001e024854502321dfc0d783e3000e002401784690d92398c7378d8716560c2c1ec8ab509a213fc7438e770bfa1aa43848d49051e378c3328d8c956b11a4737811911e7118c04781c1035e39a407486a301ba16bc2d68cc687c7350435e80490a8a023c08c877f0f1a0f8c4798c9f0e3e07042d581af0b62118c0748ab51b2d23ce13a8787036e1e34021830b0c2a082c18283710d7623cc143827b1bb923ce3c881c10cde09b4479821d05651b266c3830b050e38ea1f1c0490a8a11a408c8d410bfa1dfc0d78b371cc639bc6c38b2b07c61aa418583d91c7635241478de303d249dc1a886c8966f04642fe8787036e34e41858d57060a0dc46bc8d7d07e62114426884910261f4445c8b371aa6026a6bcc073275635e26a9c0dd08c63b247238e0d0d52354a69cc1190bfa366c6c884e100ee118c1f98d391b2d)) (q (ReplayFast.packedGroup 6 0x520ca7a84b10d361954a5d877d0f160be416c833d27922f8219ec69d29760be416c8bd517ba191c15094dd09621a6c32a833d081a2f64a3c8b45047a417401d820aa63f0bc419c4b458dda14ec3d394590e2e066446b881f90e24b5219ed4bb05f20b645ee853b0f4e191c15094dd29ea4edc0ec80c90f261e4409a887b067a2d141a186ef1e1a516446781970392207c575832d196e0544106931e867b04d4a5d833d276d0be6a5d82a129ba53d4258869b0caa1a743be878b16922d4c5a581cf05f22d5c5a7852f29b2227c4419315168a519696186b50e412d5e3c5926c85f32d4ca5d8b49039e1ea434e8b4b05425374a7a93b70d122d5ca32853b29b2227c44d888311a621a4a7f8b4502660be46c4947729be2d3aa7fc3411e1953d6a5d93b70ed61a5c34d84b129ea17e416c8970a9fb15ec2a953c98d9e1c8219ecd8905f31a5c34d869d0f164f242089445067a006c17c82708e331e143c588210e3153ee178930c8f8b1f148964bf9a9f630142978bf8a9f714ec2998bf4a9f3127405e92eea8cb190ca32476b83e207bca224719a7160b8c35d47158e321dac38a54f7920624042fc54f5928a251c93a5395a72a30229b0d361185d53ce29992eea9e30fec1fe852117b153be1a18f0ca9db0df439794eb8d861d3a06bc0d7038553a624b85b4a9cf126453554e3810609ba85bd4e31c1a09dc85b54e1a382460c20d919ca9ab156c0d885268187030c977c12d25dd52fe396814b29231d3c980d30102dd4d8661686c318454c969b093fca5df0ff43789324a1234484887841b2201404e809906704664242809c23f0476404a2c4c58925dd50d61b0826c97731e8c2de42cd859a2ee4a1a82cb056e29f2a1aca69057e298a5dcc2cd1492292c15c8a50859b50d416682d705822ee2a1ad43505a20aec5ae52b385da48aa3a9d3610ea512c6a5d84b08a3b04b428e5029a56616ea79ad02904f63cd2a26d44d14e5521e9ca82cf292151765d882cd159d40661c78f3b85fa0c62793d0191e4e09dc79d5019850a09ec80c5455871e2f42960c27b1e552f6e02d848e95130af416a8a8890af1294a6a471f8e3e0b541648bbc8e3f2a1415e8a7089631c7ca3593b701921df496094550bb61c7ca35869d27ee12c430486110efa1a243c5885705962e445d58c45039e1eaca578ba107fa14bc2de889f1136220c434847d034651b43768bda90af51542ed871f28d61a749fb84b10c2a2d545f48c03039e1eac24c94af17ee0ff429785bd113e215c2158243047e40daa2ac5db0e3e51ac34e93f7276e032425886150c121df45c18c7728aa4b046475455a95e322c1fe852f20b608fc8d453498af616fa3e9c1a70aad1c7e30486110efa1e2c390871f09621f4c3be945ca64b4c9423e47d38bb652fc34e93f70c261854304878b00de521c25a8ab11c1a0a0c14287d305a22b24a2981cf0a7651549a447d39562323c63b8aa70f4602f43e954df88fa1bb40d1946ca97f01bca2b54b985060a1c7984e0d9c1a419a5f1c41f22e11c7e2588bdf0c1218442ed877d0f1601bc53982c5177e1a749fb8be30e3e302429d945d18052f8e3be8be328bb077490684630b852f8e3c59453179229cc34e8be918064f4c44f8883262a14845fb48bd8ade0e2491f44b18c1218443be878b0e4222f416984b128d61a7416c8b4b09364edc064877d0d122d5ca6692c116a522f6258946b0d3a22f41678b790c1218442ed877d0d121e2c9fb94af16fa230c5edc7212805230e24d87a10c8614cc35294bf257122f630486110efa1e2c3908bd509362d2432385db27ee1a245ab87a10d4a22f442b94af28f22f64299842a89631824308877d0f1612c446182d329be230c25893590f520b74169869d0bb61a243c593f7296e190c35288bd11a6539ca5a83411e1a14cc2908a6e91871824308877d0f161c844614aa38b16519a461c5db09624d6434e93f729c21e143be86890f1619fc46182d529322a7455587a10c8616a424d945303ba1a9454688bb077e1bbc45694050e5a2a5c551815f0af6156422785c491871a74344878b297a52dc534946317c6514c2d487a10c8652d435283bf0dde230c45d88ad10e21cb4a5c8bdb0af64fd29acd45728b912c6a7085dd0bb61df4258869f01924b06a55846f258112c60f0877d019612c49ac80e8a9c3185430486110efa1e2ca70806f29d21c84a4c54e985aa0b4c55294570d3a2a7424f84b50c86419c13b824d055642daa73c6150c12539610c824ca9c7383413b90b1083642b2a70c6090c2201bca2e869d0efa1a243c58ab129c2355ca6694dea9c31df4344878b17ba29a40e694d529bf1c84a3154dd894a2ef434e849b17cd3836706904ca99b190c0e794cca9b72a4c1688c4aa5af1eac96b8842a9b31e9c2de54d78f4e16d2a6ac6432999534e2be85588b1b16342e154d1834611f2a56d45728ba29cca18d43117bd51aea56948528d62f7c15f8bbea99f14ec24c947ca99b14eca6454cb86ca070aa64c7a7287a16f28ffc2a31d5647fc0f454c78c4e1022a62c13f0675215643488549b7b36f475554c3894a29c2a60c03503f937be6f787f0a97f20dc46154bd97aa0b7453554b985ba2f54a5c8bd8a9771df491d54b987fa366a3e9c1cd0a7616f406fc7d301bd3aae3138eaaa96f12a424d8a6aa96b2f1416e8a64a967) (q (ReplayFast.packedGroup 6 0x2a4e546951d1525549e1648c10aa4b1e747455523839a548aa39c7a528e5548e3d184a728b151c63d1849928e1548649182c71221547e1628c14aa3b0b1c53c551b95160b1c56855199b2e11942e355178b8611949064aa1aa322a84540528fa51e545aa8cd51905920b14645528fa51e0b74a8d5519984a0b7461b5517aa322b22550caa1058e2b0a947cc8f058a30ea8edd51723b632541628c3ea3b7476c9475517aa2e2b3aa8dc2c91851546654282c71549545e8ed8aa8a9ab1e143c594d4aa2b1e64649551384020932992c56f2649544612f808c90b32164215550f806a00c47ee550d8f4a0f4a61ec2c71879542e065848eaa0f1e8c3d28c8ea9131e94a4450bba1760a8c84b46718ce209caa82c60b14d5540e3068a6aa9e718c420654db992e2c541c18c64a80742c4a018a28a16314ec85854afaa0a14cca8354038a5e2852858c533141d41663048a6a996b1e4c3c287910efa540a54ec07d00f6070a0c9c193153a051c3be923b11e1311602f841083272a740a384b10efa0764a7983cb05960b4c03580670416536c34e80c90ed6387ca01945d24ea52bc0748cb51742483416582d30d3a2e441fe878b175631140c9905916de09dc85882ab240932d60ec87930f1621ec65a807d27c552be0a387a505a60b2c34e8b910d12125ca578ba10a6612cc5d581cf0b7a227c44d888310d25342a57c0671c3e52baa68c6ed07fa534428f54f383b21df4a7994db019252ac073920ca9e72a74a798147059e536c34e80c90ed6529ca01945d16f22e040ec87930d12215c46181c916fa2b649f2887aaa1319c413754f3953a051c258806b0416536c3b594a728ba49d43c58a9d028e500c5c184b10ca61e143c8877d0c9253ec6259089068641fc119903ca9b72a743be93b128d52e8e5d6852f17452ace04381c2953b051c54e82d300de0b44567878b0efa48eca2b945315260d0434e8ab30d3604f4561840d0a660ff48884a9d80de1df491d814729b652643c5945705aa1a7454e869b096229ac09e86431542103429983fd2351536e3c581470efa48ec037945728a63254a6d8aa728ae1a7463b80bd0d361a243c5813d093a53cc64555078a56320aa82cc8d0a7231eaa81d293045d54060e8811b031a01b4034814f02a200a40f681f3062553fe0d88338a4ab49548228279204553de0d98374a9eb15fc2a954838352520aa78c56f07164ccca2fd1f527f937c62d1945f1be148662b1814b2431537e2bf93eca9bb4fb451154d38af64fb2a5ec7850efa11bc3b4544787320bd4a235487a90e248c16889d8a90f0b4c16a8910a8bb51744ed82cb12c5517616782d312a54e760f881ef03e64e72a18d48728b9120e31884829a6b12641fe8d350b794f563148654a63307749ea4d35a72e4c622a5c4a729cd007e00f8410828f152c0a3877d247651aca18806f14e521b60e3838911aa34d443654bb874a4972a5ac1a90a4904ee19c8337027608aaa48c15b04dd520e0dc80e8a8f70fac2a98978a8f315c4a48454b828e152ca3d946aa41f06c4907454ba94e152aa32c43d0aa5518e3348686a89b0bb41b853c983de07cc19b53a7a80a1cbc1c1929791be1d3a6ebc88d116d345632187168ca718a43294a6fa6460e0c0a4937a94d718a432847158c861c524bec7e102dd152e0a3877d24764d6217cc6991bad078e1648a668327073c2a54147a8ca1a740f18be90b5212c44bf898124ea0be43be878b14e602f40a3923b28a62f7c5e483bb039649b45fb812d0e3230241a0897d180607742e1858d032615e46058af717fa0e2446a814b1a2925f653981cb289a152a38cc77d0f164f222a5c7ab068214c42de8719113d051e0f18a7317de25f40f181470f1612c44bf8981154649d20a3c69d03c62fa405e85a9096225fc4c0927505f21e143be878b181248eca2981dd17be2f2490683bb0682072c3d2849724da2fdc296812d0e32152c41e87e707a6051c1bb93a705ea0dc2457caf70712302a436c7990d861c4a2a5c3bf0dda16a43c286890e3221b43f388af08f6051c2a5842d29a62ff24bec1e317de1a745f48a73017a0be4344878b18065134a298bc90a6a4bbc9368bf683c725f43be929712fa29bc0f186970d3612c43c58aa314d5355e22f8fb295471b3c9f541e383c6490a537c2f900de355c4be877d14de0774a3185c30a722a8a537c2f90d361a7425886890f1652dc3288d57297a518c3219453296a04f4206947914d229bc1a083fd222551e616e80bd25de2f62a3bc1531e25355e1ed897c8e33234c38c86bd276925f617c94bb12fa2f740378d56a8db190ca7f546787d225dc6c4896a92fb25f4a32c06f05f125f6a5d86970d3612c43be878b14d625f429a853b28ce518c9e4c6cd0e4525f6258869b0d2e52ec535869d0542537417c878b27920b740e794d9113e220c5ea926d12f92f5610c8bd4a79352ec34e94bd0f4e1e2c53493d1113621a4a788d9a97ab0bc419b4b458efa1e2c9e44a6ba9ee0b744b789710bf104f62928521027a10424c1c3e90a4125f65358a65262a29ba4bdc983130a17e219ec97b12fa17e217cc2f929764edc2588bdf067a520c601433d8ed6260493a869d17d21a6c32a877d0d121e2c24c87ab039e2d5c5fb852f07fa16f444f889b110621a498a847d1792068ca3686ed28ca302217cd4bb276e) (ReplayFast.packedGroup 6 0x1042af5c6ff0a4d505e3029416a6f705249bd9330abd31bec29351f5a3ea0d72af3c7992bcb1cbc99891f50e9d578e35986b10f2957860e2838b012a05c2717c72d0aca1d32716ce2f1c5a070aaefc6f50de617e2aeec2010635576e3da924eabb308649b5828f0499575e892912f09c24412ae8c13303ba1be4961814506124faaae7c1e10f6e4902ae1c1b9092552ae37c945296cb1e9c5b24447888e12525b2c1cd095616f253fc6f70a4d292e5258b6514ba0b145c141d7aa8229fa0bbc17703ae164c08d818b2b96570c0c883b3074a573ca5595d100da4eda224c66d08915746add95d1276d575631a8794aba7485c32855d180d24d4c2f585e30ca24892ae7c1d70b2605dc0d995cd8236062a525d5cd05ba0b1c52555cd96ba0b2452854f3a6d20acc34e94f2ab971ecc2e155c9895a4ea20a8c11b02a1571ea0080292592016415941518b26075c0a885c297632e1452f82dd176141fe119823d20fd05460bb81d70b26062c0d9815102a606443be920b05264eaaae2c1ef0569570e1d795c182360642adfc4ad09214fee2f993faab7b221c43894d0a7f717d49fd8028988718446218686ab7717bc2f08686aaaf017c246549b8bce19422cad49b0b2a0b741688beea937526c54f54bb959e0b44604549b95720b4c536459597ae526c6404177a976164c0eb8d970b8617042ca87b308c205da5f0cbe12932325200fc5eb003d05de3be80ad014e02c408d8177028a01a40c681b9025e04cc1cc95bb23f2555c0f885eb03de178c15a86512a6956ee2f085f30a0a0bf43738319048a0acc8ef55b98a56281aadbc68b118505de0d88177028956d62f38c44ab670c6cad8c3132b5f1ad417e55ad80e2015402d8492a97702cc05694bb276d53e634594f880bf104c02f8802ab57016c03855a99736190c5cc55a7838a0e2c04a94a4ab4b19ac34343ab87564cea1dac3b50b3a046cad1c0b3032156860ee8d418f664832087c60709c63502084c10f000a0422acfc62d0ca92b5656a8ae1058e2b62acec0f101de435a56bc37d15ad566e1d1925cab332b645c3838316e52cfe1be8b3eab2f1e9c3ce8c96962315b42af8b10ab2b339c6788569167552562b6855f16692e9e5d38baf0ad22b7a56ec56d15b92646a4a8990a10b08e41219084aaa344042139120a1234244aa89109082e444a908c55f242154e612f9538aa2b1e8ca8a55938df61492a83c7a12a0d4c7e37e931e97ab1bf45ea458d83ba1632a7dc6fd29f5511e39f94468b131ce42c454c58df649b2a45c70329894d7e31c948a8a8716942a144c58b4a4d7a203c5a909890f861f084068fdf07ac3f74443a722110aaaac6852aa95646a41940aaaab01bcaad9554ab1f0c4c3b18318ab1b1d9c3b0831aab17422c11a9050ab1300ecab946298c52561e3068654ab0b284c50f84b71409467e8cf916d084246128cfc4270832467a980d30124e9560e8b184252271560602d8e1eaaff10642138423233d1a7e314869eaafb1eac5c2557b91ee3e64abcc4ef09aa400a587cc7f161e158c63e557780b2558260dc1b10aad211e2b98895108d2c0660d8c2306f62c02a9cc15b2a7102660b3810d001a0262abac033006a3e32ab9c615041530ce15f82d918655556aaa819296d70d045b555718a7214cc65f4b218a7214cc5904c5d867e0d1462e42298c6608a2a4ad495057e0b6461d499193222e02ab7c7a7287a16ea5b1cb6317052c4e314860f0ca92c265848b12aadb073c0e48ad8aad719243238cd09b6b01e46da556989b213ac8e8556786a22ba2ab2d00117bd42a67b1904704fe42a256ec55f15b92d865b08b7b058e2e62ab1c2c305b2263aab0c6330455557e35486c6aabb14cc29c89f2aab718a4aacc6090ca9525664782c318512d8e5ba837b15c126465d582c716c5252e4a5949513b60b0c4c8549585b20afc4cf494b92c6252c163895298c752545d84ba3974614cc29d8b9e96272c4c631837f17b9555e0f68203005155468488425083e43fa800d55115ee0de45854fdfa00213847ef4d5d8296158c6ae54cd894a5332197c6f110420cba5e7c4a529912c265e78b0906f22bd2aaac77d0f16554e36c8720aaa30e141bd8bd0979f0e141bd8bcea9531dc41ae4ec1a7923b02598d3c9027e531498f8b30a92309fca54528ba53e5244945451b8dda146aa93c25902a60e741b94c738e5e052463953018762096417a929e98e74c043a84b41815e52aa586cb4106fa0e245864b4196820dec6394f3b9e760c6aa8fc06f0efa48ec33495270f16481410f93c923be064ca7d951eaa4f064c82c82012a4d553e51e8aaaaa8706c40dc808d23f154a6aa182dd2a51553636185370ad64a22aa5c52713a155260f881ed053d551e0298216aa8b04940c8551f8d0617e251eca3d147e0e0c54b4a93aa3e2a4aa8ac7a52a2928f61be838914795506a0e95411901550ea9482c5188155061628c3294ff29fc54f553fa2421c24891553da23a54ee8e1870b238129fe55c82c714fd54e61cb8372aa6f073c2de551baa362aaaa93c24d00b232d2a8fd52705ba547aa9ac24d2a6701a411740df81be16ea952c7a30dda14c49525531858e28eaa93d527189554be1d192cc9e770e5c79d552d875e046c18d552b85922bfaa7fc2ed29fe0dc2a94cc97059230baa8ec6ef06825222a63c053298d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b646718571141e1b3c50686dd05f2169466b86bd0ee606840cd876f092e1d3c47487e3087a05c440180cb01ba2b025fac5a70b461bec36c8ce30d7a1dcc0d0819b0ede0ddc181874f258623a446f88eb18b61f8c416884102e24b2c64483a3071e2fd463795e126662b040b08c34a597066c3b785a70b460f4c06e833f158201bc5cf4cb18916168c24385a71bba125c08d95db191232c41d7839917ea4e2415c8c34996307442d285a30b4e335c0aa8587031923364668cd6891736e424385a50b4e125c65844878916121c96585a50b465872965c4870356125c90647418f061222245c487037e168437d848b2bc6032c0d985a3092e10f46dc92cb091a0fa420596010dee1e543a086112c4e17e2b00c4d10df657f630886e68917121c0dc878b0916149a5abc61716ad4d262f185f50dcd2d5e3058b569d53182c3734b57ac421094b0c4aaf8b4a169c7308e6d1a2203d426792072bf1121e5ab848709a21bec2d084971006124c754840b269257f455783eb2c5d57f62d285a3092e58cc50c534987d6185c40b80172c5d32761f586112c11121e24b848719393aa6af186b103761492243c497090d2abe30589f5ac0257f2243c78b2b8614942438cba8df7125c4fa86fb269227d437d857b2c62125c4fa86fb155e1decb1196391d5216a42e081e12c5232842548aacac63125c4fa86fb155e1decb1196392bfe205c2bd8011002e17040d485272c621042b11c579195714940d485c09953179c2f5840b2c212abe37d89f50b52169c5578ca90f6636e46554ca9892e1bec9a489f4955f1bec4fa8ea90b52169c24b9635155e1b0c65485bf241a15f40d58c9d195932a67548aaf0d861bec4fa85a90b4e1ebcb114aaf892e1bec4fa85a90b4e58e464d85790b82078465484a9155d58e637d8db913e958d637d89f5092e1df49a4415982b200a2b14d62909da135c73656299cea582e2708ee690df1eb439146fb93ea57fc2d485a70b4621bc65389e913d61bec74c962907f215fc37f813d8e7a04f4b0585f8ac53168c2d4886f0df6169c2908ca68df7168c2d4886f13d2169c65396312c5104f637d813cac6327d4aff86ff0c5a58d41fc803d0afe14940d88442ac5321bc9fb561185f212342498445037253d6af585f89d3353d473a84171d3153d620e84231cb53bb63be872314d536c6316943890df27d421e85a70b4621bc4fa8ea9092e58a46d8855b0366200c3c5877d29ea32f436187231bb936c624b89f526fe169c2d1886f141a283cb0895ff1d521e1439e848d0c5a3bb42bf8cbc997706c40dc8db10ab521be4fa84972b8632ec3c58785090e21bc2924cbb892e27d465d81b9193932ee24b95c313ea14943c18489193b10f44014489836612242ad49f5abfe16a42d285a70b46125c4fa8a1b19ae32bc50c8c9d2b86102c65d85250df619e42fc4cbb8b4a168c65d55c38a4614840dc878b0925327675489f50b4a168c6758c9d0b4e335c50c85a9195e286c24b81230a0e142401e84532c56570c40181ab0196033c92f95aaab8716942d185a716ae335a65dc5a7026a335a64ec5a50b46169c66b8cc30d8657dc67449f58b4a169c24b89f5193a32c6ad08cda993b169c2d2963913ea337424b8ea90d8658dc65d49f5ac725844aff8ea9092e27d426895c3193a32c420586511dd932766a086f7296927d64fa84970a4a06a4906877d1a8217040dc85212c7257fc754858b2c62102c401865108a658d24fac4970b5216943bd878b0b7e48340d589f51006162c64e49f5892e1dec90681a90a460fa42df86ff0dee1becb1c95ff1d52162c2d2963113ea58bab1cc49727c1570e0ee8d41241a1dec3be87af0a4e570cb1856378b163d22b1ad6111dfe108c73f563383ba4832b18c5a90b4a32c464e562f887e17e2b16c8032c3b032c56284a919cd3bb62688eed09c21394b0e562b891a123c3c581b90a4d58a624b937f0b4e168c2c28ce2ac4f247c2548a24a6e31234247878526e14dfe2a985550f0a4dfa98bc15f262d589639c85850aa527ee2bf89faa9eb169c2d185a519ae1e14a7a56239b7232b2658c5a90b4a32c2a6ad4d509191cf639e87410bf1557e30284dd0e96557ab10cea5082e39fab0fc0cb0925587673f94131add32ce53586510c5a124a658ccb10d8632cab0dc0410169586620f8e5aac2f1b246c256159cf21374736561389e63be2b08d6110852109473a5611abfe3aa4214846d08aa349475a95f910c61f0c1fc84d12c063b9ab07c16710c6583644b8574ac1719b42a956098cda17e2b03c5a90b4a01e4332843aabff184caff56058e1a505aafcc5a90b4a57e2b01c5a50b4e1aa426355ff8c1257fcb00c42508463bfaaffc6092bfb39fc2148e748103020401455fb80f6020440155f980ee10d26f4c1672be637a42ba55f582ce15d2af9c5a50b4e03c42644f15886a3c1642788929d5357cc74295f51d8657ec3e595f91e2a1834782841d08da3aa4699959f00ee092c6d5828501ba00b404d55fb8b521694427843500ee11b469955f988523c12afbc6f724d957d6af984551d0957ce2118f0485d31abc17455f1851e4e926b4c4db1da50b9e3038d6884af08d418f81f704ae1fc42e982e6a5af073c96b4d1d8076016468e55ed80ca57b27a4c1dd0b813cd679a828504ee3d22af7cf6b1ede106c7be55ed8c72) (ReplayFast.packedGroup 6 0x36fc33782951cbe09cc6878077012e386c1e68c1116ba0c7c1268e01061250b42f387231d19025e0168107046609d41bb83c5035a0f241e18d4b014a05940fb8aff15fa025c16e8b028423206c3f8800b0ffa084204bc7f510221fe43e782df06f6025a203c10706ee0f141e383c9049e0a7c04782e11c02013e1a88d03181d000671b83b919e6377c08383c907860004027924b1b0608cc13b8b4300de2292027c3b919e6377c0838275053a0a646878d830b9200b41198e5f03d2201476c40019c6e041c1068001009e0a64126404f800238dc1dc8cf31bbe041c1e383c9009e09ec5da84071c360bfc33344078002041c106824c809f041c106824d05c2380473e81070f020f1c3c783c9061a386c3908e83063e1c2c60b4001820e39f411d8e37077233cc6ef83c90002343c94e829d1b0609dc5a14001820e39f411d8e37077233cc6ef83c9009e397c13d81e91686201c402829924021fc46c1800111310ee61499428809f510c04781071cfa08ec71b83c5037e0ee40d683c9078610b46e28ddf19e609ec5a18b5b16ba0a646c1802d113227d43f887f900a6013c02588050f9e396412a8661149603640748097092e11fc0e38149080e2d7a2e4cdc5011e360c74e802d2886041c2e48053157e39622e4cddf020e33cc11985c8957f1e3c521c62d00b649b420947d78c5a5562333c31f1c01030e34980c2841f14ec3d186490686083c7869459119e065ca59461d8db221ba20ac1c10b5606bc2d8861c87cb0f9424b84151b4a07042d581af0b62199c08c824b253a18760748ab087cb3b5c22f8e7b07ca187408c47cd851e55ca1f2c3e5089e3aea1f2c45f1cf60f9458084151b4a119c69580770f9a35b41888f111c62180c5219363109222e4362870d1df51f361f28abf0f9a394c78847cd957e10546d2830d1ca2059408687d70f9a027c13a924a960310546d2845f1cf61e443c381c10efe06bc0db802f006634ac6b6924b01ce0c44185830524820a3468e8f111ca20dc46fa920b1b9e048c08d8b5705462c0220ac4151cf611b45f9461d883618725f9cbf31cf610561f284151da52fce5f981c1035e125c07485ab0b622ac25f9c45f1dad0f961f28eea96af13847754b2d854627d220ac41504ee37d220ac791038216bc2d882851a5649dc159846d08ce105473d8ed7082e3a8255fc0f11dd5290e3548eea8ea71e743a94a19a35613848d149fb806a00cc7c149f580ea17264fa85cb0b92085610a825493eb07ec47287f10b9e201412a48e59bde07ea440c1dd02891dd62b781c925111bee2b288e28db7159c9b945c1911a22022abc6db0d9a17e2221c3c90d361e52206c30f0289102e0e492d882bb18b4206413d827a125c205857b0b82069c0ae440b827a102c2d485a50b4e125c65281dd0dca48320aec5570ef216fa0acc15d02b1020601b8080827b1dd4aff83f90b46102c2d495ff13d627a42d38ca70b4a32bc37d84fb07ee04f422186ff036214923bac40b13ea4a1c74c4741861a0c1c1b8448ba6fa1d3a243cb3b0952290a205c4870816122a339c2490cb1168624b9636888b077c1ea440b888a16942d387b70816321c66c84a9157e032c1698b4117e5102e22287af0ce61c1c2d0877b0df6125caff86e70e823a644fa840b0ca11d0627d8caa8ce7111433986e58ef649b2339c5a50b4e168c66b87b319b507862c581e10b81168622285a10f6e1ebc3d984870df61ad43bd86bd0ee616940cd876f0b4e125c3398cdd190e336c7a4855d0dca1ac41a0930d18b11b962d285a706ee0e241be8b2d23ca31b2358c74f26565432339c4450b421ecc2ef85e70efa1dec24b85250ca206a40dc85c11006114c4fa45a1890e122e222877b0b4a169c2d1926d19ad121e222877d0ef2125c21e848689130a646c24487891a122440144458df6125c243848b11ca111435886730b4232ec29245a18df616942d185a08ce71bec222848b090e16942d1843d0b431b4c6614445abfe125c47286730e821b9424584870b42168c4fd84448e830fac1f494d4888b0be465496110e7a17e42228803037e1d043ca46738dca239424584870df616942d085a3092e286c6618a1909f6570c20589f52bfe0be42fc86730f061e3c37b95d28ce714940dc81bb100619cc3ca46e58df623945ab840b17ea122c2d185a50eea28642438cc30da6286c21f86e50bf12d5e2d284870b46122c3ba8cc30df61b4c24588e50eea16942d18b5717ea286450d849705f2124c0dc843f29e92d5e5ab86fa97eb122c3ba85a5090e168c66186fb0da6122c3ba95ff0b46169450c8a1b05f2168c3ba848b0b4a125cb164775892e1dd2472c8e5091616942d185a719ae10f42d285a30b4e335c24b937e91cb122c2d385a3090e32f42d2857f19ad23361a0886c890f121c245c4972c65121e24384970916169c2d185a519ae1dd621e937e8917121c2d385a317ea338c2d28cd709161c1c26886fb0d7a1dd43b9819b0ede157477e874d0d4e239446f88d3105a2334597843d08d211bc98b8c6f070631cc9918cdf155e13bc3218710919b1acc2d285a30b4e23325fac5a50b46169c2438cd70b0a16942d185a719ae1ce4a324a0d82be1d141b8448b8916169c24385a319622cbc6ee86fb0db2338c2b88bf5141a0e249668c88941b121c2458ddd0b46169c6588b2f0df6)) (q (ReplayFast.packedGroup 6 0x358e1d7819086630cc4a654c718cd219bc96d4b3fa08e0a147b14b0ba9b62cfc585838918e12cfe1bd8b3e9aa729141628b029a97162c2824d2d8f161df43934d2b8d961b542fc43a9875249e2691d06f0e1641c25d8c43f10052b3e5d88acf05b60b645544acf959e0b5c64a4be197c252eca4c94609a432ae45cc82d7190133ce16d82dd16f5337688184d72215201e4038f7709c23dfa619cc33048633ca619cc3319ba405a619c23919e5308e6198c23058632025c3c27b170d34561598d0f8962518a5c3c02f170d09b6337826c970f03746e54aa7954e404411d9054954f08fc119908c91b717b45c342c191b6343c16082bf154d343e54382d71855341e1d193ee9a0748c483e4cff848a082a643c3e903de18e464391f699e73374807823b2079337611f907e99b740f4384903e949b29441a08a4c99b318446c84cb1996232ec804830b22c932ee188830d1f9d32c68389047061e3e3a655d06f23ae0c348b14ca9a0de0c2c8b1426da75609b404182b2991311bc0c64c87a63e17e2639c46f1ed5317e0ed93b327dd316e06482b2989f1bdc2924c47817a14bc96a939716c92f4e33782951b192ee60e68bb8979704cca474b8784ba47625b8c61904152cb62f385df0ca12c1612492992586195a555c2190565298637c920490130bb496142a78dda14cc68a42578ad2529207cc0f914c20b745c340f985b20b6c555404b820e06ec0df81ad036a012c7078ee5054e3bdc07c8e4b1012358c18283091b3a38b478182352abe181446587fb04ae07e2404c0f91c960a9c77b804b1c1e3b943c48781035a06d4081816909be06344048d9d060e3c0c3b485071c65202677282a71dee137c07c8e4b02d203c408381bb037e06b40da8031021a1f643fb8e2d046a4fe412bc275165903e60da804b1c1e0a9c77b81ad1dca041c0dd81bf05fe0c0c1808d9d1e06358c716860509ba03c411a92148097012c0008469020e06b40da81bb037e095c6ce88091c5a0c7c3c7878106221c8c78180f91c96012c00083e70f120f141e383c31dee1da43a58c5f189e311c1a2837b16e25404582480984ae367407c8e4b035a06d46b18bcb1dee06340b488089797012c000846b1ac603e472581ad036a348c0c4816504ae367407c8e4b1013041c1e283c9287e37cc1a88d98854f012c234800084af095c153802d1a45095e0d680f91c962f2c6f98351101209d408381bb037e06d412b4bcb90122f2c01682951a452f2e1e483c51b7e3acc404827501f2392c0258001020e49dc691823303ee1fe43e7854508d23bda2a2c0770a89202640480f91c962cb408383c507920d441518bb6965b09f4404d4291be503e60778d9d020e06b40da81bb037e374c7168235063e0c3c7818605009600045e581f9165a1fc414e88131a4603e46a9800b10112f2e1dc82771be52cb63c787810e460f1c5e58bd3116b048ca06480984ea041c1dc8b2d1be50a9e025846d000103be0dd81ad06160512025cdd3009650fc6f9830b1c9606ec0df81ad036a33fc716404b87da22d4404804b061e0a42025c809077237cc6ce827f116a012c77b8d75061e358a025cd9d10120ee46f9827f0c0e00d40ff87f910961f3c3f8884f100a01d445a8c5b1c1e0f7c08381e7061e358c07787bb00a6012c643866526c649ac0f48db51a7610e46e5942306ae0a9c24e847d269e1b6a404cd9d18b6383c01a8607078a0f247258c89051231cc0ff87f90f9e20246f9866f04e601cc04d80dd08c63b32404c28906a220247724c899b3a316c7078e4b006a041c0dd81bf035a06d41e48d2324ee37cc1a8827d04af095c7164c739dee36741448d691dc922d66ce8c5b1e0622d46398314990f115c7594c7398b6383c78180350c0e041c0dd81bf035a06d41dc8df304fe07fc3f888131c5a0c7c11a8d5300162cb2636c4f326c522d66ce80350c0e348c45a8e4b1a0e3bdc69084f31a5922d61e492771be6316c707803504fa22d41a887f1100a49ac22d8eb298b73b9462d8f0309c20fb41708dd30602392c1448ed298b73b941f682e10c0e1af41848d631d26138c1818dfb1c9531662718ed2986b39541484c178b5e4d32607c5e70bbe195a5fac6b705f92d060648b4097e71a049804bb58ade2d7e1c193fc96bb0e5c7584b578c0e4d8a32dd2f508ce196a2a7c5bb26ae153a5a1c7b525992c061d183d495fb4efc95a4abf8f62077c1ca83d895670e3c1ea4a198192511490581c30d36523a135c26b01062aca4fac6f90e4d0ba607a82e8914b1e2cabb833a9133126c34592ee9037193432785f8889311242384811a6920c52403c4d509da3de23fac5ff0c06475a333d105224a138c7de435986fa517c1ac4661943245c22e4c5e50bba194223fc1f12b890bbe1778334880f4d4c0c4409788fe4a1a027c02b02ca027a000c001009e50a474b8dde809f00041bb81ad036a0f241e18097051e0a6c6ef8cf31a1e013c70083051a9606240b28aff079a386a027c107078a0f1c1e4804e812f0f141e4809719e619bc1398023052a343c13a800106ee0f1cad981071b0608cc01681f70ff21f3c1e283c919e636fc72f80770136360c0008e1b079a00b408383c707860b2473984071c020c7c6254407861250b47358e830d4e135cb024097820e360c1198001041a0f143c083c70f1e0f241e184071bbe) (q (ReplayFast.packedGroup 6 0x76c0998d7506713dfe1f485a70b5217144f24f0387d2148a750c3d701bd3a2e4d78d89141d242e4858d89123538360d383d893bb1e8c29d85b493a30f9c8e991cb09b646424e6c3e707d246b48ba84db2349269e4d38a290f4e28ba4d3c7a10f46289a092c3e7024a14124a9c7790aa524c63da952e922724c46c489388a330fac732435fa61e4b9a14ec3d70d0d05460a885710ade27f20a8c9370ad624f206fcefb07d6244c4e581510f0a276c7c1895305aa25c44e6855313a6146449980df13ae0a7434289e10f361cb42b4835f20221d4214ec91302a21e147c189cd0a3224cc06f89d7038a0fac2a989d313b60b544b8808f0d0a27843cd85691d420a7414a9303034e0dcc4db40df87d6154c4e981c513b6254c77d89cb094602f43d3856301be0f9c1f589a708e114661f581510f0a27342a989d313b6244c16a89711df6272c25186890f1602f405995270d0a26dc4f083bd0e6605343cd89d113ae073428c49d1939a05443be93d88a3316a41f493db0ac254949c0889b06ee222c45691ed0a9a1464aa549cd82a2276c48982d512e23e0c4a987850f163bec4e580bd0b520fa42ae89d113ae073492b889b114e222c4ee89330b0e1664a9389d3139a26dc1de814d11c63a2c3f549dd93b6244c16a897113ba1a144f049dd922615740a889db0f163e0c4a989d113ae495c44e88c70f4e11bc1af8e0d2736274a4e8c46f0af6274c2c889e10e5a164c499814b0b1627347bf855d13b60d7c4ee92af130627424eec3e71122222c3f288df02de49bc0818f988b8b04d429143298a7614bc4ee95f713a1054648983e713b63e0c4a982d512e20ca42e2868508c6119c4f081511e051afe0ee93d682a305444ed879b1f06254c77d89cb12260fac1af857120221d449cd86bea023244c05e83e911d221c496a93f513a13c0e4e688e7824614122e2cf7f13b60b544b8868513c21e6c473808f08de3ac414a829d1266482c0d981ab272217144e993390ad24c0c4db48e793b60b544b8868513c21e6c77d89cb0d16128c1f383eb08e215742bd859313a624cc1af939b11ce22fcad086a50c862772194c9db12263e0c4a98efb1396128c05e89d7039a1e9c19489331e0627842b792e7113a231c808835f1c1a4e044e95011839a037e04780de9e07276c16a868512e13a2e093954a9c1b0fac98b8bb5136d269e0e689db05aa25c477d89cb09460fac342846308ce27842b7835f25224e0435fc72b1e050d7e4ed82d512e20ddc1c189b70402096414f4329839a276c16a897112a63bec4e584a3017a1afc194855d1db2274c342856113c10ca63d38efb13961a2c2dd889b105a02cc77d89cb0b521a1423189e11db2274c396938106ee47a498382b3241626dc10c824f077a0534a02835f134e0ca43e346bf93b60b544b880b30f4e07344a9868b094602f447d83dd07ce0fa41f584710d0a15742c3859913c216ec745956f13a6273444d889d0c7a187c3968869118e1d3497686bf0bfa10bc45487f1040207e4706500f83ba572a802c6f713053e0e4ed82db12253dfe0e2815182a224ca7bcc3eb2c493c462c38ed89df71a7477d4f038aa6274a3b6c3fd262a14bc3b64efb87d20fac06a84949def47248c784e123a93bae29a85390a5628a4afb8a0e9dcb0f9c8e4918f09c6401276cc15527213b5e75d89369d9b0fa41f586890d1612544f14ebbab8202b448c80b31d67281416a89749d070fa41f580bb017a3a0a758c0b32b753a863be84670b893a76789873b06121da274cc0d524113a5e0e8811b03193a4e4d58d8913e53a0e4f19209132939f639692af0f321b0c4459296829f053c08bc117031939eea5c90469ce747dc9c74e6ba92e0c6a65bc1d1196d397e1428ed29ca7394c5d68539172d394e29d8535173539461be954c9b9f14ec29a8c82990f4da49c793b88183373c729805b07d203049c780d5255207bc9b4863923ee2f2c31a8e5100e200e472f93b704ba321c14986110635397e02d83e91b9e03049c781ef01aa4da48fb86352552394403880132566341c9d540c19b9e030402d93b92bda387c0d981ab01920f2495b80391cb304d40a24ba785ba2e0256ecadd174d39562cb850a9ca30f240ec806b1ca221ea729c05b007656ac0648e531c3f4e3c70f82b29ca70f2402d803b2b560324a7981d910f607b41f495ed23ee4aa431a8e51810e4f1a725c75d0eae1e5271bc6111ad138ce36e87249b9f373c71994491a0e0b02719cdcf2892373c6838a4a873b0e7496846358c6a1c0ca1c420f8dde083a6fdd2210315373e6fd84af1b9d38c60ad951090b31e9c321853b10b1373e6fd8dcf26be076406580e91c62076406580e924761df497d4e31815e367270dcd07277d383e8c191c309f23fda700cd07041537ee02d84110c6a49b49dc4df5826a502a6f9cffd09c646f26f7c56f03924be26efc4b31321373e6e795f7095e4ee26eec6350dee50e26e9c5d3098d373e9e681d91b9e03a406593b92906313a6e7c0af28d537164af8949058e2542561ca5716fa0b745614da58cd219ac3ca4d9d9b3a51aa06bca9d01ad0d6639783589b3b4edc0c98c5a9587322c5d082d715853666341867d0bf1363615493512755360ea189394992f2b4416b8c9698bf317c0ed8d758ef649026b6c2d9153d323e16b8c8e9ad349d42fc866f2415) (ReplayFast.packedGroup 6 0xfc62f985e107ce17a430086052322464c1848efd21b22c14802871b220a422c19b831f135909062378002801f000c1f3905123120fac8be83e922e210142378f6b005a003c2e585cf0ba607fc3f887bd10ea133c00582410811003e1f39051000601e464f846f1ed600b41f881e523120fac8be83e922e20f7400780f50982436418491930c0a07fc3f8884f11520ffc21d44058006327c1f883e720a201e426881e523120fac8be83e922e217cc2f083dd0bd2100c1fe8405097612e4639843b10ce219441587ed0c0218148c8919306122c1477e90d9220a422c3838da098e70f9c1f5917d07ba172c28c8c72993f000c1f3905103ca46241f5917d07d245c41ee950f1fba03c41f88c9f001e172c2e981ff0fe221d47ff87ba993f17cc001807909a223ec1f38efd200a462429e84b7193e27941f3918907d20fac231950b230635c6ac284a91235327e1f383eb22fa0fa48b8824188ea118c8c1400f83ca090420083fd001e1eec43e87f1193d09060f2843b0482219c43184050ff61f0c64fcd71099d0fc61f383eb22fa01dc6394241801e219c21d409d93ae44e203cc3e70482464c04e82e320a2000c2f985e10bd20fc4300919100f213fc5828efd21161c6c8828337063e26aa03cc3e7231203d40f2950f1fba4fc41f3918901ea1abc1f5917d07d245c401285ef07ba204c43a82eb09960d3c20287bb00f201dc8578c9f1ed50fc61f39189013a03d4357905103ca0fac8be83e922e20f74715950f03fe1fc443a8ec50996100c20283f1115138ae1f382412326000c2f984ff220a0c3c89c89d71df909061f3809d05c641442f085e90c0a441471581f90482562c58291909c570f9c8c486af05c617842f487f10fee204c45c82e91b660c7c8c88bcd960a422a28cc1e5179902761f3905121b2027428c9192979b00b403b93428a330f9c8c486a90c0a441428c86c511961fec11e81f88a330f9c383870b1cee46421f8c4310f7502761f390510612543c7ee8303220a44e41f889d701390fc61f3918901e22f3204ec3e70bd218047469190800700841f3801907d63c0c04e807104620fc48be918920a214fc7bd83e723120fa48b88019004201c411884dd09be464c7ee91ef061243640018601232209248458519063e200440c82e880070f9c8c48021003201c426e919309be3f7418490d901ea47bc1f5917d0a7e08c4715800307ce46241f5917d0a7e0fa48b886af03f21fc44278875099e0ff421a4e2b804200641f3918907d245c4038823103f61fc43fe88750a32422c12489d10c3e0c2486c86af01ea38ac7ffc405099d38ae40981e507ce46241f5917d07ba1abc07a88a905d61eec332834f00ee38aa28cc0530c4e085c18f830921b10fc600c8021013a01c41188f0307ce0fa428c904f09b613cc27a83ef07e2468c8e68fff224a07ec20d87f123961ff4124909300a6189c10b831f0612439a28cc0190042027403882310a323b7483545198032008404e807104620fac28c8edd20c1146628c8f029dbb181c76e45198a7e14645a0c3e711cd027678183e707d20fac06c809d20a24184835905b209e105c83180e71e6200bc03b809b0f961f44427884d16824d8a7bdc5190a061414184830f21b244e476286af01ea21f440e87fb05d607dc1a78351005a38ae8578bd31ed514661f589f70a324e4476c85531412069c3bc85c302a1027678185e10bd201bc32a806f1ef603641f383e907d638ac80b89d1083e106c300824129c245f48c480e70a7e57bc4ad809d0a3215c44b3501780de3dec1f39017232209044738956a02f181c01a83f3047a4c72715c3e707d245c48d191a90c0e00d426d82411c553dee2f083e70bd20fa432a92329e070f9c1f483eb20da463c8d391b5006a105c20d91bf23a63c0c06c80e71ef601dc7c1c09b0f9e1fe47784f0387ce463c01a860707d2469c01080250bde00640388231049207ec89590970fe2014c31388e50ffa0a8485d821704e60c7c8758361182645826f7cd81101d304e1e693ef101d2d062e58077086e2c6423a906d13c3118c83143e18d521b1c43a884f102607ac07a8ec505d650641f08c131b6a4dea4edc3eb2366138c7f849d786ee0f344e9cb43101d272e4ac83fd12a926de30381fa92e30f9c1f5917d09c246ca499c6272a8d23ee1f38f99232622fe80484e3239922ae1868311032122864da8d89142d11267bc802507ce167405684488a27144c2a6480f901e037c037894a901f037c8ef46ad826a3c0a194c4af2a150b7e2b781c90f3a14a495793570b71037e19480df05be05844f0880f136e1cbc49986ad13b63bec4e58f831682275c24f8dee901f0ca42f085ef0d0e037c16f832902c21ab44f089db12663bec4e583eb262e274c5a089d70392127c9c046ad81be0b7c194816113c224cc064837707060e2c4db897126120964156878506de0bb42fb8201015e0a7a31fc957140a1914503442f8afa146216fc2df06531a147c142df81be05847c180c9266e26dc93d849704ea3bec4e585a911f6036415083dd13c21cbc4ed868b0f363c444e9814d1682275c2b083290b6a226c44e88a11116501446388bf25fe15343a686a5085e1ab42fe863f0c8e22ac40782dea023555496d4f8381be05847c1806f01bd3e0ea2e89709d43341c49640df81be3a8468395ba9aeb)))) (q (q (ReplayFast.packedGroup 6 0x37caf8409d83ce000c13a92c7046200942f783dd07d21abc1748815103248042ec89330426094c150826f216501e60018275258e0914118924b07ce0fa48b8918923224414845861f00a601e418390d9063e0ba43ff821680f3000c13a83e7220a492c8c883e923261c94385800f061644e41438a2f1ed61a8c23394e0801f23ec84a8a0680070f9c001800f00f2092c8c89105013a464c392870b0402261204ec003061a0f9c007809c80f30f9c0078079013b44e4202910480f30274001404f80561f6a007c00307d6003c027914d00f2027614c92c680f30fa41f5800f2332000c125841b236d013e00783eb080a4462007c003001e092c0c3400f80f20274007800303ea043442488b9009e1c940f58103061632a4658915b21ee1aa42708db283d7000c47d909512ea080414c863f22c5013e007809d00f20434007802f109a1f442a28077009e026c04f81c5109222e44228079013a000c1f48405224a444489784e107c23ef418290c2821b02e49b1407980060c3435e809d001e01dc017808f03ea0f741f48307062201e4658915b228a433407884e31a7607ac422884d10261eec3ee82e900a6043418e8f39048a17da03cc00306220c3404e800f00ee0f3c1e887d1109a4d8c342807887a3003c02784051f7901e618885f30bc2134403c43cf8bc217bc34380030622003c04787610eaa1b8c455947b12ea24b42b38ee4813b000c2ff809d04961fd4896830d080a458a04ec0030bfe180c0fa83e707d2061c6558405246501e604e86e6801f003c010807900064b1c00c88f286b3048c284409d87ce199c1ac809d09c6275c8ad409d87ce02721acc9d7197507962f085e90cad01e603c8f7d001e061a03cc3e707d218f4af78003253a003e001802507ce0fac125800f22fa46247b59191009a01e48c1829b273e119476c918f0a7e25e203cc00f07ce000c125919107d22f8a026c3e707d245c4073841f2305003e001824b07d20794001824b07ce0fa4af7923329c2101400793af2289003e00183e7061a0a5c2328ea7017225d2001c003001e013403c8359245a44721acc3e9082e4442191c02100320fa403891111eae105c91a4079809a40ec02683eb2232003c0178021003201dc03c823100e203647c1407980ee003c191802f136e1fc43fc87fd0f9e026c00c802101b201c402683e707d248cc124907d00f23aaa191c04d07d244420ffd4e103cb105c21291a8830f17842f48654820b416c20d906e81730f9c1f486610836472c27091d6809b10140c3804d017217340c3800f006a08f40fd87f10ff21f3c42585cd001e04148ad86a90d5e459486683f309c60c247e741058b9a003c1f9884f0bae174c00780030aba0f741f481e52346105c8dd84651eee01dc21b8439013e026c200814b0e6215340e287bb1122041495841e58ba60f9c1f486a909c612f421c8077079e11940f2841706b219820f2d1c3061e3fda0c3c00f07d641848a68607006a08f40fd87f910960fcc4b889db061e46e2026c405000601340c381ff03ca1d9c82341e5801e00bc1ee81e50c0e08f40fd87f10ff2213c45487cf10960c8a0ffc00f00060f44303803503fd0f461f4905b1e62105c232906283ff000c3b3800f00420f741f49047228a3d8c0f2823d082e106c0fd915322c61fc439488a90492189c8414187809a07fc202800f000600841ee83e9017207943038035047a07ec3f887f9109e22a43e7884b0646061c8a28f63082e106c313915322c6420c1248728830f0f9c1f483f3030e105c8d1866109c60d661878fe8830f0d6420d83ff0c46100c31283f309a210cc29e85a5079e061c232859f23763b2cad086ad09c2151ca158a14879f3ddc40384e3061e3c821acc3e91ede11948ce4323801e000c2ae83e900ee027c04d8439086e071424e80db02960ffc348847d234621ac69d897c8173003c00183e90171090683584e309c232c2026c00f00060fa402680b9a0b6105c4f0404d8006003c02683e92346105c23191ba809b02e407a800d001e08f401a85cb03f61fdc414804d0fe2213c32f86650cc607fc20280030aba0fac76984bb097e10d42d4824107a21ba44c18a0b262e3de44de8359142d02e6007823d021e000c1f480b902863fa420b84631fed02e600780350b9608f40fd87f110ea3b4c26884e100061574331865f0fee20a40288241079e043c02681ff080a17cc2f083d10dd2260c25c80b906961c1c37686e7135a4ecc8b240b990ea01442ea83dd0de20c8c2678a1712b215242188e2f00de1eec47480b9123512e6001855d0b2212e42dc889d0fc21ba44c187f110ea000c2ce8f790c3a130425b8d5d1271130626786ed144112e63748983141e18747bc86ed096e28821e8c65f0cc615742f985e10bde17a445b88b1118e228c3a892ad07a216441f8c68506790f464b3806f12520d1e16e8a32848301340ff8405004217842f480df101e0d341a38d8103b61bbc18e9241116e08bc3d888c70ca21d44126896683ff1e5c1e8923b101d01e6010801901b20b14038880f049a360473b40518b4e1694267404d877e0eec1a3400f800615741ee83e707d20fac73a8e7122e245f48c4905100f2134464f8103001e152425b84bf04823dac016807707e214640ff910500a201343fc87cf013e026c0e287c70fbe05bc202c3771825) (ReplayFast.packedGroup 6 0xf441ff9137218e3f1426b830922790d2e1c48591142d0d2605f821106920d2c92e880f070a0e2429583f087c33bec4ca434b8b1602fa1a4c21106960d241ff841907d2397c82140bf8d5a084405f83dd07c210061a4821707ff0f4426a84ed21963f34184915e87c30f845038b43101e0e241c283f194121a144ba43e18be617842f785e90a5228a45a1880f07120e141f88a2a87bb3bac4f943d187ce13642779136817f1ab42ae83eb017e0f445078a0b03924c5c2c089bd142e1cbc991879d070629bc416810311be425435e874e87a302fc29783d086930f9c1f4834887a315fc50d4349a26e144489940bf842202fc1a48a2913d63bec4cd8b43101e0b1c5134349817e1ab410883490a5e279477d8997058e284a1a5c3e91eba14447b0432387d2145428b9142817f134435682110aba165c05f83230693203c2978b4314290c8e2978a1709320e243d581c9029640a42dd8103113a425446386bd042502fe0a583dd07ce0fa45148a0f11fa28ac39689d30776071c1c4832306921f8c42d84c502de05c42a68477005603c48219133017e21145ab434987121e7c4748750866f16940d287e911622234289432387d20fac89f851122950bae06f880f1686268215cc68d13dd09f64de93171415094e0e3814b02dd084e396879f0e9d084612982110426048c18086ad13e609f41f48533083240b486e8f4d21c2181c354908f26c509f61f383e921ae1444869425384260c6484a82112b1a17cc01385e10bde094c17e83970d0d094e1f48d89026627cc0a281dd042f14bc4fe421384220c3c18183e70426085c288825320563d2c7d490c1005a567467687d510ea132c2e6823d2429094e1098419042f0f9c1f490d3205a3eac4fd86071a764994676421387ce0fa486b841921b9084610884d509de084c18783031f59084e10884ed09aa0f9cabd830121d108461f382112af60c041f390d709ae436a108c3e7061e0c0c7d484d921ad079600181e5051209f47a241e580f2000c7988281204904360db8794801f0434007807907ce40ec8829125225e181c35784e10d8a2324465884b0ff64d8c04e823106450436007810d03ca07ae18790f683cb01e481d82830005043600791250d5e03d403c903b07ce441430383e92222000c13a802507ba199c08690050dbe27cc1e881e52982255c3f8840304921ff4663907d1a063aaa0f2c00305960adc1e7410d87ce003c1f49233001e449435780f500f240ec1f391050c0e0fa4888800304ea00941ee81e504620924a60907d0fe2189c13b8cc72141003e03c800f021a043e11e82392029043600782310426000a04ec6072981003e03c800304ea00942f7800f013a037c1a4826f104a204c174906b04ee42e204ec00f013a0b8c00182d3057204340878211042e09240f54211801e01e483582e9102a209c1a5410d80f20fa4108906b021a416a108c607006a0844a60410f80f24054849860705d234c4a60400f80060c7418f810f01be0b4c0078962821f01e40018275004a17bc8f5826f202a09dc83a400f863e0274007807900060b4c1e682530492426c80a90932106043c1878f9a84a701e41f48105042f000c13a80250bde181c13b94c10fe21fcc40987bf04a6472c85e80f50d5e085a129c00304ea00942f783e90836192c8d190b30ba203d410bc271069e0baa04ec079000609d4010802507ba0f9c2f483e922e2462482880f50d5e027410b831d063e422c2fb822f0492037c8c8827705a6187c30090af0c96331c459421787ce027403c905123120fa48b882e300060ba440a92010f7e209c4998349211607ac12491910c3e1804169864a83d72594961894e813b0f9c03c823d20a1003e001800f013a07ac109d2c50596037a0f5c09d0d5601e41f3958b0c0607ac18f823520d60ba440e88cb1bd507ae03c823d2029027600786ab0d7a0b8c03c89650e4a02740f586030426405484994c109c25052109c5e10bd22c120f5c5e107ce17a45e6409d85c6083418f894f0df20cda007c00f07ce0fa4118809d22e246248c8824921160c7c086c25305d10276118800f0d5601e4301809d09c21b1446288cb10261fec174831f29824054124906e813b08c403c83e9234641ac8e58035049207f484987f1063e1ff4499400f8d561af4171807907ce0fa418a800f2346106c8c4404d820a4142007c6bd0c7a1c94007807907d20134270841b1b66416c46587fb1645013603c800304ea00941f39051050a3dac0268181273d01e600182752496084c39283e107fe01e404e870b001e0c2c0f582170219027603c83ff07c2084c0018275258e09148e68217213501e61ff83e100f2000c13a924b04261fd4963824507d2472c8d490990c4e02721ffc3e1000609d492582130e4a0ffc18582ff001e43bc38590ec87ff0ffc1f0800304ea492c109872522c64594866870b060a003a1ffc3e1000609d42f085ef079a203c99d868687c3000c13a924b07a30f9c1f49232879f037c4ca421380f2000c13a924b07d2084c896841b2221084e0018275061a4b1c118924b07d207ac109810d063e085c17491a904a720549008932821b000c13a92c7048a00948418279079a043483a421780f217fc310809c8427000c1868307004a433413c83cd021a427204ec31f013907ae001802522b609e41e690b9021b)) (q (ReplayFast.packedGroup 6 0x49c2a6434b915a1a2c34683e113c5049e2d2834b017e2d94453889b039a0fa42c685d5115a1ba429381270fd602ec05e85ce8bab1a2c34685cf87a23bec10b458d817e2d9444f88d328da0d222c1c68b0d26267a2a6c54d134228bc05f82bd0005153651780df05a6152605f80028a8f11d41f383e91fda13847eb4537804a006497a93210d0a02d228cd55518b5131632483432a45130624c84a513dd12ee4f5849b144d0e1e3d7858c815702ac1f386e3024639521acd25b101d0d261eb880e868f0fa437683488597129451940ab87ce048c6a584c101560b2c1a3835909760e1c26282d105a601bc49244c59df617cc2f080250bde17a44bd8973299e0d044b5821925560bb4138936a870f02fc1c38002897702fc1cec27500050d661e5806f23bd0d1e16584c1101e076c1ea8347101e037c1d2838f07461e741ac893f133e2714a78898086b31e742d180bf0be617842f785e9094a536444e88a3118e0e744bd896d0e5e0d621cec79d057a24bc5da898c868f203c06f81c927de341c1d2892d125e0bae15e893e859702ac0378929068e037c4d18109859228ca055c109146a1ab450b84c10f46259c05f86490156250c0e482cb068a037c4d182eb065227c41c2c6931a690b2e0e486ed07d20faca389523254a27c449484972a1502ae4b380ab19de0b2a055c12305d6058c4c483af073a02aa175c021003201c2084c4c10d5a008400c879d070a12ec084896512b6158403880bf07d20fac175889b0b6a125c24c950b12a90bae4ac80bf10d221fc194895509325344345896282130424175880f05b228ba175c3cb074a0baa084c5e10bd2192432b8109068a0d0c06f880f258a493c3bd920513660b0c4c5410982c6048c2688cef101e073c1f383e92122449c7e0849701e20424a3992a50faa1bac6a44385870a24ac26282d9127d131649580df125e0b0c49f438589821e7435680bf039215bc2dc889f11a613141bb838b0712037c40792c503b60f643bd92050a320e144a3451981be0bac28c8997133e262c1a182a68a3302fc32482c329de26ca175c2eb058628ba28bcefb129514562f9802701be203c96281db07460f6418b877b240a0bf2262c123098215bc0e480bf07ce142435e875289831ab450784c11452257451384bf05b6248419488c313d5130651384c101be266c03784c4898301bc26045138972144c05f84bf0c8650aa265c2012a5912ee2c18ed889730fa437686ef1d1510161cc938c8807169c2d28a0a87ff12cc1ff432987d20fac19443ff87ce0fac23880af2b750f761c192bc87a30fa44d48d8913c90eae1f4890a86b325a41e0868d11621bb4377946686931bbc450421787d2262c6c4899684230fa437686ef122504960598d62817f1ab41088359042e02fc108900f13fa14ac092421184220d2409242178b66500c09285290b660d6410b4125817e0f9c09288e713e5084605f8b40824b049449c80bf0be617841f584d10a6a283c6cb81dd0b86203cae587970ef21ebc0e38a150aa6285c3738a0b071215c43619569297d04961088125017e4f9c1ee852b017e4f9c0928216842304941a48210824b02fc0924211875605dc50740bf8d5a084429780bf0d5a500c775835913f90d2629995b8817f0d2405f84652b410d263568211017e023c2ae834907fe15eca8c85910b1628844078a35140e052c0e392af07124c1219bccdd09da135489440bf8d5a02fc2d9940306b202fc19b83d10d5a0eaa1e8c5290a62281a1d5c9f30a6e285219bc0bf0b66401429783dc817f02fc2c586ad141e14cc1ac8a2886470eac40740bf880602fc20284bb097215742c8857b141227dc396814b0a66281cad08b430a2e12cc256880f0646246450289e30776071c3d48336817f12e405f859105fe0f42202c405097112ee29584b98d5a12e2201ceeb13f91006214917485970b2c40740bf8806100405f84cb0976144c25f85a70a1e0b8c2ae94031dd627f496185970b3215fc4d78a2b127a286c378879b0e5a22dc46385150a2f0ddc1c489d28a2b1e6c3a8451387760f0406f899a8997100c200852f144d1316164892089830b7449044bf8d161a344f58efb133512f616e82c901be203c6c089a0897714bc2004403880202fc2c882e30b160f4629585330aba281c50485930af64b0cad0840307a226ac25984ad02961cb41df812d123228144f181c50f360cde05e868b066d100635682118802283c10884b993e614e450a95a1142612cc23bc91b06970b74164834a8803084429a89f284230d6410843f182460c4a108c58b280502fe35680bf042224e42cc89f30b263baa1cec5990b2e250a108c0bf042210141ce83f1127a0d64298894087e3084405f84050b320e7623b83f1073a100223bc4770a52167449b44778b3a24f21cec39d08ee14a42968a2888ef0e7449b8477140d0fc6515852914110e765a1880f06fa0e1c1ce852907e224da1cec5f30bc217bc2f4893d13820cf40e8839c87e307441f844778a6227f408e843983a20624218c1b1028910162c58593080714ac49b43ff8b2625021f8cb43101e0e1c1be897513760e7608d839c87a314ac4fb435987ce1b7c1ac40bf817e0d26356834921610e16683880e8697037c4cb43498b16557205fc6ad042202fc1a4834b0b1627ca1a5c38506964974407438587ce) (q (ReplayFast.packedGroup 6 0x15742a680ed0f321cbc1de80ab017e161c0b7814d075627f44d585a3042e05c406f89e3024e26520a6c55d0b0e05342a680ed07d2065c15c86e90a410ae62ae82b90b461b0c3cc872f077a22b446f874c85730b2c40780df0d8615743cc872f017e0fa41f58689057258ac24a8497037216d4293889d0ef6231c3a78377259d0ae62c182b913250b2e39781cf1ca1085e1be8341247d065e076854d0e5e286c2d28a270d861e64289414d82de03b42a680bf029a065c50784b9143626bc10885c10df5065e076854d02de0534361872f0be6178405580a10dce0f9c2a483812a9a073c08d880f074a3f520a6c4030a9a03b43cc872f077a02ac05f83ab13fa27dc4f989ab02e205344f18197107e22c4349899501be0df4165416f8a9a03b43cc872f077a02ac05f83e91b12100c0b783ab13fa27dc4f9814d02e2278c0cb8831107e22c4349899501be0df4421834506ba255c127936a832f228c443885b0b7216d4974819708ea147a0b8c0bf1df60ca44ca8919140a2d94346925882df0fa46c484030a9a03b43cc872f077a05bc50784b914361bec42d88b1097e289a0b7c0ed0a9a1b0c1f48d89063a1e64397816f141605342a483812a9a1d3c0e788df01be20b4993821682df100c07685f30bc202ac05086e7069e1534908816f06fa0e044bc811b099614520b7d2110dda1b0c3cc872f2a9a1d3c0e681cf11be247406f94050652266434989e681db0284027894307c20284027894301da15341a380ab14120ef42d187a307fe288c2af816f113622b429b89f11df605c229bc68b14650ffe050804f1e22250a1f0c17714550b2e1a0884282e30f844d1416f8f4602fc16585b481db0fac39587331b5e288a027c04f014214dc407854d02e228ac0e480bf0f460ef40558a0901da16e444d88a710820ffc39583eb0e66288c2ad81a702de0ddc1ea416f809e02842a683bd0156282407681711456072405f87a30b7222743f081490be61784373816f020623ea29bc54d0142013c0b88a2b039202fc3d183bd0156282407685b91136229c42083ff0e560fac3998a230ab606c40d3889d0fc22ca495f43ff905a1e8c2d1834702920ef445683e11346037c1bd884306820d741a289b5049e4dac4b343e18d1a28ca0b8c54d0142013c1f081710f4228ca1f0c3eb0e561ccca7e8a2282e315341de80a1009e02ac50480ed068e0fa41f5817113e23bec2568db9134628ccb15840314461a341f08a1682e302840278a330b5215341de80a1009e02ac50480ed068e1a2c458885b02e224a41ff857b1446238c0b9c6ad142d05c62d4854d0142013c1a383bd0d1622c443880bd0d5a4b5450b40ed868e02fc1f483eb0aba159c2b68a2314564e442a98db907fe06c43c1872b13e224a451985270b521a2c25187a1142e56f4458404f82c602841de854d01560fa41f5872f0f32013c2ae81510ad215c41ff89f70756246450293910aa636e40d881b30f06278c7418ecd0a4e16a4458881f13e5013e0b980ab009e07240e381c513fa203cae78918809f14dc7bf81730156278c1d583830a9a1e643978149077a16344ca80df009e1a243478171106603b496e87ea82e315343cc88eb16bd03b61c181490fca20cc0b883dd266201d401580ed04f60954405810a809f0e0c3cc872f02920ef447693a70fca210441986c102e20f74a58804f2645163639783bd0d2622dc4638b5e8a6f05cc055851d9df60ca44ca8919059228120b9c0ab0be6178405086e70a9a05cc1f383830d863f543cc872f0e9e237c416932305c6058c1a783190a3a0f2c14c83b68a3b17842f7880f07461a1a0b9c0ab0be6178405086e70e5e15343cc83830d86579c3a788e90fc6040c0b992bf101e147418593ee8a3b02fc001827f20e102867bc80a0864724645028eb305ba0c8a050c0a10a37164425dc7af25410f866eb88e287a305dc49a43ad896e27921d5c54d01560fa42c6435987ce0fac2c8853708e1049e34988ad113612642da40a18a9a02ac1f480a1140a289c50f92110abe284c6c489b3069202fc1a0923f06f21a144c040a181420d24169868512f102864d383bd0a9a02ac05f83e90b4a1ccc05084b913fa12fc4588887024e27ac1ac89af1b12283c25b83fd0a350d662d289a7097e153425c88ad119e02ac4fe83ab06b202ac4fe89a70a9a0f9c73b84bb0c86144c270918486b302fc25a946d06b10eae2d284bf097222c442d88ad11761b6c1d58497097e190c35243ab927a17cc2f085ef0bd21124490868505aa0cf2108c4b70a39049e19489211df60b244cd40a1934e153405580bf024e0eac19482110d161a344f189932422157c06f83d106824ab444f86a1014108464d381270756153405583e907c2127c10883ad0b1b1bb43778e92875b1ccc2d283bd017e22b46f8889b126e54dc2ce8ebb075a203a108c9a7024e0eac1f0849f06521ccc2d283bd0a9a02fc2af85b5113622b42c684490422190c0e480bf299116362a680bf1cee190c23189d087c30ca439985a5077a153405580bf13c648442af83d10dde22b46f8889b126a16d424b844887571ccc2d283bd0a9a02ac1f483eb123248442af891b07561bbc1a588ad1136277424b849f2c56245a1a5c68b0d1a245c77d8906824f053439985a5077a153405580bf039a12ac5b2889b024e1bb46bc834a824f) (ReplayFast.packedGroup 6 0x4a7a108c07d01d107963c1877b071e38341b8419780062fca0c3c7a31e1906063178249252905369b486352409037e37a863a817f3e6447b957b117d01e601e8070809f13b426b918a804f13a427384d3231900962b385710ada33aa010cf5f22aa059c7e540198582292a007cd2119e635b452a4003817e000c007804f05a6053400782bd05aa0b4c06f8906801f00641188181004a013c38380bf0be6009c1f383eb00f2401400782fd262e449481d91050c0e00d40fe8a132b0a287c3fb84d10dbe130c45c86c5225d003e0278707017e003c01290c28033006449280bf004251740014021a79a013a00cc019004203640384181809e29841f48025017e17841f385e9246605ce124865482e31bc4108416f892a12d2012c04f1bde009405f839d02de240c169892482df013c38384bd05a22602012c3cb00de252c1e5806f0a2e013cafb81d902de03241e4804f0e0e02fc01285ef07d2000c03c800f277634b413a89cb25b60acc1388e9b21be0cc42fb416f80de061a0a6d3cd101d049e3d69552817324cc055c2e50139028641387f2812b1be419d404f824e053404a80b90be617842f785e9009e1a1419e8a2701720b4c1a4404f865202ac05c804f0d0a25cc05089ee815702fc1f383e9093239dca7080e701723de402780ab017e0f9c1f4800300f25384af78463297202841428a05292a0904829414d824e025405c804f0a9a02ac05f83eb0b120ca42249283092e26ec4e089bf138a26e44d3855f29ae190c345943c824f05bc09380b9009e1674342814d12d9049e13a80950172013c2a68171121e24849408127124a49dc1a594cd01bd05c605c804f0b3a05c416a89c482e3053405c4127812a02e401285ef07ce0fac2ce8471096a3bec093818082df02fc04a83e707d239dc0b78efb096a2ac4a70416f804a006405f800304ea02d403c80b90bde060413781e521520e548ef40958d5a02e41ac809502de02e4217854d015612b42c889e307a2279c4f78e770ace190c8e7416f812a02e421780ab095a278c1d689e6812b02e421780ab012a4c842c895851cee0c8c2a68643139a0ff423b40958172013c2a680ab004a00640b783fd13e6065c4de8685264216444bb891b0cb639dc5098939016a190c2b380951f0105be1f480bf234502e6027854d07d20fac0b980b902de271c98b8a230d5a285c25b8a331cee190c1fe91a482df05bc0b985f30bc202ac37381710d5a085a0b7c54d017e17cc2f080ab0dce05cc361856523aa153405f85f30bc202ac373816f02e61b0c23191c2842f02e402783fd032f0fac13e419585da4c32084c38f27dd02e60b9854d01721b0c08489f0817305cc2f985e101561b9c05f83e71cee02e48c941099df6268c19481091251060602789c5131a0b244874173815605cc28e89e282e705bc0558a09030202ac0b983eb009e26ec98b89f70e5a16942a68799075602fc458888710e2534435689f283031a2c502417387760f041e7416f815605bc24b83e907d605cc4f1950b140a12a448c41738156126c5024171817e0f9c1f4866082df05bc2f985e101561b9c05f83e707d2105c330416f82e205cc2c3817302e205bc2f985e101561b9c2a683e707d206043618a230b2628ac0ca916f08ea27c41948929095628ca0cac6c3092e0fa41f584e5096e285cb15811b0a8e27c20c0c5f30bc202ac37383e7231a05c40b983eb092e0fa48bb8195096e164c0558181098227aa0c0c49707d20fac194962b123606045074195892e02ac1f483eb13ce164c194962b143624740c0c4ab2b0905ce0b8849707ce0fac758847082e305bc24b85f30bc202ac373854d07ce0fa41f5817102e606040ca86c3128653742b3918b22e612dc23a8a172c5627c20cac3e7232a463429f893b0ae253720c0c5f30bc202ac373804f0a9a0f9c4e389bf0d8615948ca41738be6178405586e7009e15341f383e907d64c5c9b889c713721b0c8bb417182de17cc2f080ab0dce15341f383e902e246348b786c308ea27c41948929095228ca0b8c4970be6178405586e7009e0f9c1f483eb02e245dc0b9859f262e26e44e08329121e12ac4e2417387ce17cc2f080ab0dce05c41f5849707d245dc2bd86ad030212dc4f3832902e624720c0c3e707d6125c1f4917713ca0ca46b84173895256120b8c04f0a9a0fac0b8416f8be6178405586e7009e15341f383eb02de45ec8bf81718d86271c98b8a23096e05ca0b7c3e907d605bc2708417232d05be2f985e101561b9c1f483eb082e466a0a8c6ef06821c4a0a6c15307423a5a093c26f250103b63c1876881430b4c15e82d501be203c4838abf1319013e0278177024d013e09380ed029a203c1be854d0156013c49b86c30be6178405086e7069e02fc0a8839d076d054605f9164829b013c1e580df125e49741d182eb1259049e093804f0a9a03b449e80ab126e0b2c40786c302a21e64397814d1a0e24b41c0954d0e9e06548fa414d809e1534076893d015624dc16580df125e203c1288ea0824f02ac0938ed9029a065c4fe414d824e3b64076804f0a9a02ac05f814d1dae27dc2b0816f1356085c1d2880e829b3b642a680ed0f321cbc2f985e101560284373834f017e009c01285ef07ce0fac361856b05964a340b780df05fa09cc87890bf06a245a43a7818111d211c445194e8824f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2d680250e56157c2b28b3c8e5716b42d58025167215ac59942d38db616ac2d682d30e561ccc39887390e7a15b4673473d8b5616b424c8b328e73157c2b38b3a8e631cc42b385ab0b5a16c458e856d195d1cce169872b0b5616b42d887330ace15b424d8cae8e670b4c39586db09361cc62d585ad0b622c7c2af8b1c8e571cac26e84db1dc6117c743472b9dea3b24279845f1cdd0b4e36d855d0f0e1dfc2d585ad0e26333c3b486850e562c9c57782d3074e2c3a395c77f0db61c4c66786850b5616b4395856317d63314169923b161d1cae36d8713199e1e1c3bf855d0ed216ac665868517da16ac1d382d318fd1c4e36d85ab0b5a1c4c9338b248e2716ac2d6856f0ad2330a37dc1bd035e1032378c5ab0b5e14ec375c53319791b6e0d7811b037a0512362c01b00e11b063bc87830e451ab63c5877d0d321a542f887228d4b539410c8bd50406081409b81e58a2617820d4c1e529fe0ce43bc81a88d2719e433f85b88be31b7436784a088ef033c069811486a309f41a88477124e0e9c1d8869288ef0d4412882bb058a11dc13e83a30762277a23bc27d08ee25ba1a8c7490bc617c4343827d07460d42192c1f303de0c92350c1d125c604742184693a90e2402331c4191ee11986304868680c7018c70a465f8ad2569a32dc15f0e8a0e5ca2641d383a602b42cc85c10315195e06980288c970dd40e182a925a518fe05693fe8b0314942c0920e8c63016c03c454f829607242a746258efe1df410681070386477409984bd1d2a08ba311c78b0efa1c8230fc579296a170a2fcc62f03de182c38e92132bc619d425041738c5e05ca2fbc6312ba9000e0018d688be7000c71b45ef800634aa2f4c0031b31178600193928bb3000c46d45d78006206a2abc0030aad020600180808bab000c39e415980060562203c003080d173e00195c68b83000c9a945b98006577a2dac0032635164e00195428b1b000c760458980062cc22c1c0032a010be600182f88a9b000c47745498006391a2a3c00327c5150e00193e48a6f000c9ba452780064fa228fc0032709147600193c68a2f000c99441158006045228ac0032479144e001927489cb000c92644d78006497a265c0032439131600191d88987000c92944c18006491225fc00323f512f600191f88973000c8fe4029800600a2250c0030bf111fe32193f288fb2a24a49447b88f609dc7a1447ba04609ec7974477874e261a086c1b502190df60e4837c84270e24109404f89d2013a224c6ef09890e7e1cf9340854f1e8415342e7806a0b9a194c7b3065110be01a89b685df180c6364137826e0bba201c7ab2b2d04f609e8d5a87ff04f473343f1827a3b6a1f5c13d1da90fa609e8dc087cf04f470543e1827a38a21e8c13d1bd90f3e09e8d94877b04f468f43ad827a3ab21d5c13d1d8d0e8609e8ee0873b04f47474395827a3b3a1c2c003054209449644099805602621bec79d26490d763d2946c86b714bc1c243598f3a53c21abc79f29d90d563798aa286a309441a882c5059227621a8d52104a10d2e0658802867b0474ad1427d867a09f412882c7058a01bc491427d867a09f4128806f13b20b244884349827a391219ec27d064f0cf419389d904a20a84ab1433d84a20a846e24327857e09420d4c1a907b10c8e2f185eb0ca909f65a1832284a309440f781f1288a09f2192d2ab12990c8e0f981ed07ae0fc44084321826a29fa175c1ab248109f6128832305d612d4128832704fa1dac1a483550942248a13ec32704a20cf40f981ef03e21daca0082ad0f161a243be8785124602dc0d981ab273a0dd492087a7122209f4169890084fb24440e7890d1212168c13e83250762249c19083af11fd0c8639781cf077e168c0a492e70ade226c96b882d0f8e0c841ad4325877e07cc0f781f12192429c192908084fb0ddc13e834a867b0cf41a8825103de07c4a0082ad0efa06ac1ab895107b2178c2f883a3074e1a1a1abc251067a50043c5939d0efa0d5c91d89a486af0944193833d06ae0d640f881ef055a06e4a0087850f221df419183c90bc6489494395d30eda29fc4e74359a80207c40f782ad03564eb21abd40103e207bc15681ab0efa0c8c92089c8867b0c9c1a8825106ae0b741a783cb06aa257c1ac837d067a1a145184359817a073419181ef03e25004156878b0d121e140d981b9273a26c41ac8341244a28b49438a7f0eda28421acc7ab0776210c96b883f0aba21c423e847b07f610b4293855914222874378812d0a850d5e12882dd03e607bc0f89401055a1e14a7b89c286ab0c8c4f6432785d6094451281ef03e21daca0082ad123e1df40d582dd24822752192c35506ae0c94193922e86a30944191876b06a20d641a48923094227b21acc5e30bd608c40f681ef0caa404a1a8c2510ed60bac51282db123d0d26175825106460d441a4891e86a30bac12883230956128c4f4434b922224341bd88fe8693127c48a4347a0fa08dc896433d92fe27641bc89c28663159c47143298b1616fa191c0d50d3a11fa175c251280207bc0f882ad03561df42e18251280207bc0f882ad03561df4231920c85cb3ca413d901a859709dc1428f3c85731ce43b4427d81665522128c251131e267416c82dd129201bc482426f83e607bc95542138ad2084a128cd0707ae09062f185f10d0d085e0f981f10736) (ReplayFast.packedGroup 6 0x13f402a862900ae0ca4081814503b60b323e7c23d27f1025609980948d5309d427e832902065034943860d007a117c236846908aa203c118824b0d5201bc1a881f70f9e207c2e286df0da6209c28f84c504b606ac26b4827a3b614cc550481f8652040c234850728191f3e91c93ef0526164a0fbcf73237e46bc831802b02ce01dca1b81f68d53203c22f940d00de022219dc3a30889025604a833b0c5619422a5c54b093a2f9a288d4e714e113f631782492b0d0ca6a069287065213f422f85110d521404897841d22291aa67da841d1f7914467dc8501224513f6194880f049608c4a0684d1250e1f3c22a881f08be3ee4887903909fa181488e911f22361444354853f098e21f423687fb1eaa208e0168dac903f117c88b47cf86524a1c3e7881f083a1154886481f88aa44623e7c329101e092c94387cf206e107481d47cf901e08c430285cb06524a1c2368f53083a3d5a194d40d02460ca223ac28508e90ca622f83288b970a1440f4475903e172c3e74329901e092c118940d09a20ca423a8f8d1fee3fd428884691ff211b422a8f1f1fde00b4142853f103a07ec3f8884f10ea374c58c481d8a7e172c2e68b19240e131a23ac329101e092c118846d08aa208c23a8285103911d641384750b96207440fc0dd005a508440f4827883a3fc223ac4750f9e207620e8f208f9f037403b8da7103d0ca6407824b04624a1ca068fe51fce3e2c1948fed09f63fac23684551e3a3f8c06e802d050a207c3e587cf109e1fe440e8b188653503441292871fca0ca47f486bd0e1a141c93f858b27410ca61948ab0904b01bc4074823883a3e3a3c3c66f0f0d207e0168de4903b172c0fd481b8f1e1e043914089ac6e2ac2042c089010a16c240ad555076d204681d823320f9203e0e980671017074c02a80590c52201e32c8d81003118a631482b28fff294c1fe8a568933126461847f58baa15623f9c36b04e51fbe80786588f8f019c0e9c1d3281a1b0636f86588d230764347d4830289074e03c940d007a561c2f5812303a618ac31785e703b21964530940b0d821b5c39184bd0f6a028c348924b0fca0c641db83610d1d1a4625e80a3025e54e417e831706320a2c347d4830896164a320c15700510d4e8cf94e0865707440338543038603140708517031503ce37687a525de1f1c9898341025a1a44347888910fe208c42088cf065654349da87170d5603cc1a986410fdd1fb61e3813303851fae089811f07091fa60ec80c903851f9609186df0636492c39247e18fc2129424d8a5b2c3e2e3a3f0cbab14ba1264b0f8b9083530bb41c781a88fbf09940ad933524151f6e30980028fab1ebc2c885c28f8f16a41df8533025a3bbc98947bf8ae207023ddc1dd1cb10ad61c282b480c3018402e81c28f4f00ec5b847958f2a1e9c80184f31fb51e9e26d84dd1fc11e567ef900a8f231b4c2f9478d810e070a3bac72f07061dd20eac1d502a60e4c0c44787852650d2325d49b0dcd001e003864a80c7001c03145f9800e17e22fbc0070bed1dfe0038d8c81af001c06b4765800e37ea3a9c0071b491d460038cb68e9b001c725426b800e09aa39ec00717e91ce60038a188887001c2214733800e574a389c00715391bee00395e28d6f001c95b45b1800e48822d7c007242d145600386b689cb001c28a44c3800e139225bc0072525122e0039088882b001c26143e5800e484a1f1c007244503de00380f687b3001c3ca41c3800e070a0e0c79929d506f60a4872f091506de2dc8722835f001c03184108233001c0f787550eb619e494984a081730d841768b36800f105400385af0b62105c21193b91d35027627c8f16800f1ccc0038f07082a3b4438983ed0b6216bc9dc8e9b07c604643bf878d0e46196420a8d270462092c6cf809d0ff2212c77484e116ad001e20a83ed0b6216bc9dc87331d360f8c08c81c1037a06bc0db8b2b1ace38b4003824b0492367c6e483090df602e2003c733036e07040de81af1656359c71683111b3e08f43bf81af000e0f943998b2b1ace1d942d885af27723a6c1ec81b7038206f47168e4d09fe3ba425b83fd079a2df205cc415046a02e2399c41508321ccc08c842708291cce00383e50b624a1c2318e908e63016412492f68de30e2496b4415800e0f9423486f1000e0f9423784151cd11cae2f385df0ca916b62978cc0896f16bc2d685b1171a2e2425b8b8a8e27001c23283e48df70c7c70946f1800e118c1f246db8c22127a266c84f10ea1332174c31f05d1001e0de8007035e502a33bc62f0ca916ae2f292fc893f19bc3b182930d0d0b4e2ff803307e50a066a1809c800f16b42d580070db61dfc0d79241161e07040de81b70502127c16986f11c5a0f3472642d38df60b4a24fc0070db616ac2d6887286f30d1462a428185a61b64389400785a61844003828107f239ba140c71305a61d8c0038e490d0a1b6c2ae877f035e06dc27a8d6107b23a742d585ad1612157c2b68b1115e60de4583400789be134c140846d1a4e5034003428189be136c14087130d0a0b4c3b186db0e6215743bf85ab035e06dc2d68e3b1cc6353c29f831107b2361c33b8d1308ce39a474e8b09093e525233bc28902d62bca140c7130d0a0b4c3b186db0f0e06dc33b845b08aa0dcc6f18e3b1a9e344c184828102d6559c70247138db61cac3898cce8e57)) (q (ReplayFast.packedGroup 6 0x6c08b426d8be602ac13a826d2ae6004c9d5839b09f9139625b822c84db02ac13683a704ea0e3c9d580cd1a2a006c41985f3277e08b40ed87ec84db19bc2f982a104a20f24055827509ca0e6c3af87590cfe4eac9db86cb003609b41ec84b70dfa08b2272c2750be6139468a80c911e113962f980c109ca23cc22f866291e7016415485f301821394a2580790cc5139627280ab17a60d8413a89f90c220c62272c27500fe02ac5e9839926ee032468a830f277e0aac064807f0792045c27248efa582407213dcf2d04f6407a476c4f50f2923ae3ca84f92519236e0808028919f19ac39f84a0822f004408b48cb982e1bfc25048a195220d04552410591860412331c8a111860a143318f6708423db2464d04d08524152462c4bd27f5198e21386629187230c825842120a9230e213841920b922fe54f8abb06822a3a45dd4a725b5188e2f78622916f22dc27a84f7221522de88384f922611d462798fbe8be717cc13a82a104a200ec122875086eb0dd41cd95a48dfb1c0437e84a086c70a8412883c904ca0d8c25e81c28c4b00dc0be923b03b61892459c1590ab122c630b86df07f122ae2f883188be7093410d8219043a09d41508251050e02ac45588b10be51d960e8876491630e6c3af83c910660aa49d585b100461cf4ac748aba416229e0d581b90fd605122f9c2a104a20f243378833055227e42f985b10bbe0c6405c82fd00464eaa450d5ef050a0132382c70507b1221e13682ae90ff4aa455884b508f513960728bd309ca02e418c486ba04e09ec799484382020e12419c363010e4eaa101c363038502ae13a80ab04065622412c3c9097a1fa23bfc6970a26511c13846cbaaaa518a101c0ab04ea492c101437f962a0dfc6324203840601bc435425784ae1b2c8b5870d22c51b2e385870f22c9197e0e8818887170e2c89d842122650e2e20c8427228d0a0e2dc8720840709d413e80ab040a0a0c10186cb048a02aa12bd0fd21f61c2487b40b5811e02d423793870962095c1c544b1816a095c1acca4515322b245688359150d0e2e15d8c411606197c61c40b5896202d415d8c4107162c0a05aca4507162b4203ec07d01691d4614386cb856617840d982af09fa09b41798f1289fb18544fc4333841a041c28a83330ea6128212bc2d5057a28ec5458257150512c616a82bd14760e2c545428789620a0e0c98b450a25045e00e85ce815702ac419827505060a1ca3784fd022e52820c6c1b303560632172c60902e50a0e02c80ab106609d41418e9505ca13f2319c7830ef21c8227ec03704fa02d40e8851710850b9674a80370b9e0f2413e827501ca1b2c96d42cb8356053a143c0c90ea10a0e13e84b1032619a4172427980b657b470f40ab815609e4419827d04ea0b2c143828309fa117c79582fb271e3cc420c92871e5913f605582cb050e20cc14186331e56015c27e938e8c6702ac16582871e5e0a0c13c883304ea09f417d938f250e105c79645f3879217ca141c28301560b2c1438f3308be221c795428381560b2c1438f3305063cba2f9c6110be618cc34342cb815620cc3bf938f0596209422f904110fe4a1c821487f8156106473d482581560b2c419877f271e411494380572086105c820477f815609e4419827d04ea0b2c17dc6090cde0bea165c0ab20920b2c055882510fd0b2e0559045050710a473d40ab906609d405580c905060b2c3a842fb85f61a1a3a8c27d11410b2e41982cb01560a0c155807f079209f413a803701ca173c365c4bd0efd0a0e41980ab01920b2c337827d04ea0a0c304868705f6555415942fb87920aac317886e850720cc05580c9050a0a0c13e82751eca0bec68a82b30efa1e1425881930a261b2c3b4846308d24f7c7af42fb85060a144538f6482a70bec25040ab859620cc13a80ab0ea2045e03f8bd304fa4e7c0a9846f022e228668a82b30cfe064c28986cb2979045e01b81ab022e0e12437c651082b16e420a475184ea09f405582cb17a601fc41982a9006e4e7c25e875081570a14141883310de4e3c45080ab00ae3d6a055c283050a3cdc1198833271e0a849438f5d01563aaa450c83310de4e3c165866f050a0a0c13a8f6511423d6c309868708be3d7c55892f30356107c15995811eb9228614182851eca21bc12688a090df0b2c3378285050620cc1e4827d04ea0aac4538f650c1218bc34386510b7217e443748a7850a0a0c41988251eb6117c22a8f5f092257b420f8f5c904b109c41248a1850a0a0c20d80c11eb9223617a83148c671d6c37d42cb850609dc165846d214620cc954846724aa10949348417250e4292172d4630c6617bca5e427985ca09e41438f249113077c0744887884e39ea43fc45f208120ce419886a90e74fbca56486ba7de515a432c5f10c45210e2e08c88906711140379484904b52e459f481f8b82070a36bc0fb00511aa602a8bda8c5306cc0dc81008a9712f491b45118a961442194c31b293e0c620fbc7590b5d015e234845f1e9218a436b8e8d0c56416427e882508aa11a4236845f00ae08c4354924b06524a1c558881f03ee20c62908bf8903f040c23d826d28521cec1ec875f0eb60c6a36bc6290cf220941a8940d0c1a16e436b4629904a1aa427e860d0c52518c343866f0f8f0abca5646298c1a4efc6c0865080af1f1c02b41d3a79a196202bc6a903a6) (q (ReplayFast.packedGroup 6 0x191c4a04943928648ca4a7c0c928891c863d68720929b032c444494b828e4b6ca354949a072440489194811f71251e121823d20cd229628988a491e323c481c44ab895629b24a1c9432212106488942838d020a0a163cb73058e2d6a4a1c421084e43fa323c6490c8e32524a0c647170524fe1638b66927b1eb414148f7878e23da49dd1551eea05947fc49139ce64ea2158c91305620b6456a4939a55249f474c45dd8bca177432a49378be2078249ad191200e13e48eb492385b6248a497cc2316c104167698104925b016c9e244ab97da12ac5f7491392262c52495c78b0f0a1aec17c49298b161432493c4db2399249630983f892470b6455246e78f5a1b9a490c5df0d0d246e48d8ad2923f3364189491da7761f1248dcb5316b208ac5a3491995c22ecc5d5822b16e9245e17c8492922b144c15946478c8e190c5c2491395aa0afc58142b195aa0b0c57f40c9a8120164a0380c90561244698f85e890ff12bc1a547db818207fa3d0c1e9240650ca082c3ed020900262d980088a9f1dac3ed41198cfe0462203c5630a9d000e3b58002842f09f420341518f4a05420cbc217032d11fe3d0847e8bc350042f045d98bba17622c4c7030b11147e3b5851e898b1dac262462590fe18923f4c1c9244d13f614784fc8fbf03343ef46b987921fa2173c0ab05cd0da635c836890670a4c41941398272313a3b5c76b06a112de10684b68e730f2439c490f8f163bb2486c5671cf921662528858921700ec70049098706579a0a3c0ab028d054e0ab8152920f0744052854a86f30de46248343190524168ac913509f23f2a481c28123051b1600986c483ef07dc831490196fa0ff45bc48ffaa2a1e7464c44bf86724f2425f435986b207bc19a48fda08a08fc8ab44df89be23b48c648fb8486455a478c23f22411ac63cc86b08b6b4f242da48ef97362dac5bd48cd8bde1c8a0a9c27d02a60dca07fc0ff0385232e00084191c4121fe11c81068dd71bac666441d883a440420c910e8c4b1894083486b84fa149a3f0c113028911ee09a847a847741e411d90fa8f471f843d14811838e5474a4486ed16d91f86acc838906f62dda3d1cae315ae2b62338c671003632d20a9c26102a60dc23afc4b90a491d6694688eb25761e522d6c5350a7616b2385d28706410df646583d884570e0c1be40619796076403087e904551b9e2dc82830eaa0f62331c08704d918961198d7a821f043c40844b1896214d429c8c048abf047c08980288a3b055c2a3441d8846107487f44b7820e12da258cbf10a762fb20c7c27d031e064401c85c0893f05642aa4499973a2b6a1b4c36901fe0bf2200c56d0ad62b8a1a9c6fb0dcd07fe1a9840103fe45c420f9190880355fc20e840088f757a4af584a086eb108c91442bb8abe2ce213bc5db0bce1b9a136c4bd005203dc0a240e181c21074211904a83ef51fc82640b58d5641a2055c27704da0aec13a80ab016a07dc478944f0f6a49040d5955b241509de13682bb04ea02ac05a81f711e21ed4a2783c90c120d4433789f90b7209da136c0b50c120aec1a880ab04ea09241ba847b04da0abc3c5877d1a1e1d8c391447da01e118cad0447b879209aa1bac0b5057602ac13a94ad0786360413543598dfa0ce2167c6fd26190b360228123081d0af63d192a727a102e618c80b9076d0aee05a80ab04ea01bc30481f7279a52141e48c710d0e1d7c3ac85af0ca907de3048afd25461d7c6ce83c303ed0ade043827083ef07dc57e42778eb2556c1ec41f783ee4ad2136c66f13f2127c2dc875f0e4509ae3048e8d277e1d7c3ac8732801300242b78561166907863c5877d0e45064e25981e082fb1cfc3a185d681cb18b4af540e1a0a2105c82d40b5815609d413680b504d600dc07082cd02fa0f0c0ed86b681c302d413a958904d611b4136927701c2039c06c80c108de52149c190b708b6123c07281930fc20b3c15b84991875039613580b501ca09b4921948484d702d4136827504ee5122101c20304d509de0ec80b504ea5624060826d0156198c13b845f29064e944199429018a070a13dc41f222109de435827704f6107c22f847a816b09b413a80b500de3604a5642858ea61a1a05ac26d015609d403794ad074e02d413a826d00de52b41a880ab00da0a14185861509fa1a1c336859324710a1613a826d00de52b49df80b508fa54d46ba826d015609d41c783030e1502d613a826d00de52b405580b50ebe48ea05ac27500de02ac01b817d08b611b4237808f04da52b41e1847d057a119c3cc9383050a0c2c30a830d05fe56941ba83a50ab20aec9cf84b100f602d41ac850d03b621ec0e28b20850b09d49df826d00de02aca56803706a2093402c822f0c4a48ec03d877b0a3909ee435887f083609de13d8277050a3d021bac9f906e91c2e9978f3510d61c2c79348bba4564da243fc8ef04ee0a1479f486b90d609dc1428f4685ab110440142bda91a0b5415e8a8a857702ac1bb887f06b20aec61d8c4116060df460f487f81560ddc16a82bd14762a2c53d837d150912c616a82bd150a12c40e48a3a80c7018c20945f380c2089a143c6ef119909b62f9826d04ea0a1c45d8d810326045c15780711a3a00dc1ed887e850f17cc13682a104a209d49db828725b523de37e83d8800f0bb400344e587920abc905805d09c923ce02e822c822f) (ReplayFast.packedGroup 6 0x28c2a340c7815e007e0c981b9003e09f406380c5022a07640a2419383b2159400f819300de01ac13e85ab03b2048c0a2812f097a142436981c305fa0c4c3e680e9089e164a0e1ce3108ae14120c9c1d91bea07642b2801f27de064c037806b2ae6007c0ec81230fca516c0a281bb03851ae664e85928acb04cca054363937a27e20e1c6110dc61592065c1d90fda0d8c39c401f80de019c2d581d9038606e406280e30196051408a85eb0bc6007c32a81fe83871ae4037806b10220764074833b052622240e1844f064e164a444c1bb28151ae603588110b561ae444481b9028225ac9df89210482142425e86db139d22261e1806703b2070c0a280c5022a496c12046b99112118c40885ab0d72050428246b980de1ae2444c1d92b210d6e5c98b6906b62e92408c1b103b2502a348c15b111116ae23681230d2207640a2850708ba520a1acd2ab0b560d62061c8110c8631e46268c8d018630b2408cc771856312c0618c8a8b7b16f440895072af916f6408956d28fa191c2de8b8490232eb456f8b811756190c40846b98d7251aa444c759019301bca03929501921ae42f282b68d2314040ec814503721a44236845f11111a4628081d9028a271c22f8690938f01ac03780a3064e12f228ecc01138d056e0ad851c8acb518c9df85648b7b16f4952889f16da234c0c34101837204042d649cf993a02324e6c147155652b24e5c219271d25be4b78a749363051ca5683c907b125be0558bc11811251e5e18ae5176e08ac5de43538c220d4a314c6110c9618a42da491583ae265c36191da91e3168c2d385a9194d15fe2bf93868c83251c4784401880225bc5d744d589de13546af44438bde16e422141538046054c139436d86da35cc32048cf919e1d1a476c67b082923ae25c85228947328c55d84a319a10a0e33d875d05051dfe0f8877e918b25d493648b7936254ea3c8c76b12291c16475855d0e091a963b586a487270e4c9a546d78f6622da2ecc76b0bb107ce0f986d681e714cc0794007878e001a2fac5f511891dfe3bf9508866707cc199464b8ed61e420fbc60b0c95038607081f68477421411d48eb87da23aa382c3ed11d90af629d82bc8acb2484ad287b90e090aee69c82bb0ac9272617a8370938f301c5fd856915e927162488510938702ac5e18a770592302a25cc1b1037212e212ac9c102d605a478c407580ea508c939825480074efc4908002927702ac57282c915ed0086010893a93833ec487c81671ea126fe16e8a38937b19bc945932e8f8f051c3e349bb94e2300c16e8bdc85731ebc2be82b893730864a4545b5870a0886289920a82430484110878b0b6926de1648a9692eb1dec4ba49b5aa7a26c4a9f49b38d862b3a4d8c70d0e1e471a37ec84f0869163609986fd0b1926be1a28343151926b6aa78a3d15360dec52349ab9006123c34c841293530b74a95407980b201e2384d15322ae1c248ac405da3ee3a6402e498389224d7c4c1498d8b5a0be4401449b9572126c5564021931a008207cc0f9192e2eca460d1b120ca42d48e288c11ff114fe29f8ac6934f11dc24949a5843614da4d1c537045d0e2e1c593c093431294004499f88ea3fca4cec25b1311240e481906285ab00a42d682d492f300bc1f9884d0fa21fec04d8dcb085e25e24cdcadd093126664be8cfa932f54a4a8d497da55225f24cac4c5261626224bec97d2bda176ca51499386f631aa4c7c0e514fe3a324c6c16902d63c7a4c5c7550eb61cca200c401093126261c282ac873f07242de4197832e0e7a4c3c0d3045d0afe158837b130e2d8c15f8c1e930f0b641634985987a33c24c1c48f091a034cab0498196161e8c07c82db147925f695495ed098a56d41564843855a06cc0dc88428e7b53142f446bb855e1314156878b0f0a0e1407d86ba84530e14905405da6be089c114805d0929195e25384a514b90cf62cc833c8b5b033c32b40fd81fa1cf2076c77b01d905fe2d685390a5633820bdc17f02f6070a493ca9f157a0e2452044b9811a12e226ecb2709522902027c1651f01009e0278027124e13cc26e4927804e249c8c9449989322e5a027cef7009e465426a91d092f705542aa4565967a1594599416f889e05ba47bc8f7119125e603b902092ef00bc79749758f061e2c3c7837c8dd716b437544dd89ba46224b9c2ed032a1e0c1b74971871e2d0a477c37911dd25be2b88ade92db31fc628834119991e3637e920484072f1c5f8834117ad020e041878c8163538c10140a78162029c25e48b78dee1c9a3a8c8b71f661d447e1496b8ece4b9219bc3372bad256e4ad8e5292d30c54a13831a82bb1834a09405f80be05723cacb0d0f2902861a680a103f9259e316849492cb25945cf852b172d259629785351729258e5268a5e80c718b4031495d83c2182c9ea4043808655ca4adc3790a6a14e462e8c90827704ec94246198c3249224acc0fd05f9255e94e831a92ab15a4562495185f212321b8c36f06e2099432042bb804a15ac15d47958f2a319c1c18c98924317b44904945ab06108c8f348f7884e419a05ac0b5205d230e07e84ca8f2b2c3458b455b8eb61d5447b415982b2156a07fc0ab01fd1d66a35814718b50b0e1e380fd273103fe1288945058625fa07ec0fd01fd0dfe800837f2ac9137e3ac879509ee137a026c8c3009925063d989f48c8f)))) (q (q (ReplayFast.packedGroup 6 0x2baa0c7c0a915e9061625695a082ff0784329417b852627e20bcc7ad0d2619e446641618c0a181c885415ba20a3b7481d40618c4e0182088c4010931006e00d801300e3007c03841018c1221ba07fc4db1a7d03de2bc861f0b861e0c3e940e3820e38d46d08e1681bf05fc37540c9805a07ea062c59d032100762688edc802b005400e8070815b06cc08040a9894a2bda051c02305e64eaa037c8af17bd01ae283845d0a11019e4c28c9280c30a8c0298214803f028c08d801f036a028c31f806f003e041c10683c301460ebc3ac401f814602b400f81d900de0184191806701d2028c0ec81b9018a145c0a2406180de007c051832301c6150c2d8865f0152037a00fc0a3015a01ac03380a3003e076403080f702820444064818f065605e42f585e31c0e06bc1fc81fe81ef076434780618146046c03580670146076410b80ff19720ebc1d283b30482150c07b806f0f4e038c0ec887b092e01ac033801f015603043ac894b00c218dc13b872724e21ecc9de81cf128608f402640f783b2038c051806f00ce01ac10b83af076609042a187ed074a007c05f80f7125e47dc70f40ff8146007c1fc845d0bc6397419540c9830a21ac0bd40a9875e028e00f81d90152028c3c081bb020e012c90680c900de503432c881b028a182c188959f06422594465823501c1028e05180c900de0c8c03580a903b204bc07f40a3819201bc19181d9028a028c0ec8145037202a4074412f825e1f8207fc5270a8e08442d840c980d6007c207806f01521f6a061c539050d02a603780a900960f241e1801f125e14d46ef40a983b2019c035806f01c602a432c832303a609b4afb8db10186032206fc06f03a60764033806b064609b4064c759129618bc04380608187030c07181d900ce01ac03780a9064609b407380c901970e5c12f829e819301bc05480c90c1605cc071872b0f22074c00f81d900ce01ac191826d0bba196438d93d50e3a0f6406186d90d7a0c843a38447096624bc4c880cb0a6a043a064c06f0152196407181d900ce01ac191826d0046074c00f940d03c214dc11d40c381c60764033806b00de02a4191826d0bba19643078b132b3e19542dc861d01861af4188830d060e0f946b99261088e0322065c965058d032600f806f01521cac07186592b3e0c840b9879103a6503407384b3056224bc4c885350cce3ce411c82c68187007c03780a90e56038c32c860f0bba0c8c2dc861d02e61e440e9940d27d6030c0a0854d0b3e009c49740c38152183c0b9806f01c61cac00f879103a650342d540a980de030422f80c301c601bc0ec8193019202a43f6808718be252a064c0e3018601bc0ec80cb028216c4064840d27de1592064c0e3019616c40a080c3032601bc0358067003e076407f872504da15340ad80870192253c619946b07b6496c4cd859f1ca64f0a065c0e30186064c037806b00ce007c0ec8145036204bc07b81611a5a49c49218e330db21b3c065827d062609b446182fd280e0dcc06f82690941032e0ec8145036201bc03583b7019651aa0b0c01f00de030c071819303b2051409780f7036201ac131946b02c21dac41287df2b61098e92d8c4282c3007c03780c301ee51ac36d894e81ef1c9405f826307b6058407b426391de250a0c9c06f00d6019c0ec81ed0f4e082c13685db0046098c0a2935d291e064a131c1d900de01ac03381ed04da16c4185808727de252a0c9c72503b2051405f81b103264fbc3ac4193803e064c06585e102c220520c9c92f07b603de05581928187171406180e301ce01ac033801f03b2098c0a085b101ee0c7418082bf0a820a2a15fc06f00d6076405493b3066a021c3c5870104524bf2145c1d900ce01ac07380e30186098c2d8831d061e0a2c15f431d84fa198c14f428b80de01ac03381d90ed60a2a15fc33b00de007c11d4263818601ac00f81d9028a4d740978263102e177c30b8f3a84c707640a2812f26ba0cec06180e301ce01bc0358067057e0c746968537280e037c19386cf04da17c413186b8863b007c06182bf063a0c4c30886851b210c7606182bf03b24d740a2833b00de007c1cb83b104ee523c61984b300de038c0ec806700d6007c9a4826d0bee1af472984af058d0afe0ec8145025e06c49ae833b00de01ac033801f1e7617d405f85f7125d0a2e2fb826c8187171407181d900ce01ac0f6826d0046007ca17806f0676082406181410b620c441828087051653ec2da8358851717dc11dc92f08c6009a061c0e701c6007ca17828b04120cec0ec806700d607b4136806f028a4d742fb94070b560c1c6b980c31a5a1b3c06f84a104c619b42c940c3892e12bc259823b12860ac415f895b01862214af7423b8476394c2de8c63063a458a2fbc25b129d0a2e19d81d900de007c185830d05164d744a785ab817e24ba2b2c0ff0d21100e2fb841286b7203c39342c793220ac4163956d08061dd41ad432588c6137a163c2c716e90c7649f864685071d84141410d810e043433a87f2858755acad4419383262fb42528bee839f2d245a68b53169e2d1c5a881cf1af1064e5a6819317d9083e6428c57068233520e1d0190635064e5dd8bc7041e2fc2063c74526de4fb2054c06b00ce0f1c0ec826d03de01bc18e81d9058630cc19285468147028c05484bc803f048c063801f00de07640a2812f01fe) (ReplayFast.packedGroup 6 0x2f84a56864317be0d043528bc8888b2f2418f888e880734740a74401822e01c21d3c24509fa053c1eb94ac87370164122807087330e9c7c8824b07323ff41cd8fe1007609a420043a7874e0e6c7f083991ffa030420043a787363f841cc8ffd074e4a1c200c4171fd90e9e1cd8fe104923e7417387f1100a02ac9c783a71e4649dc7d182a303d2116c7f943a7849211cc1cd8fe11f3a0b9c3fc884b04620e647fe84751fe634fc22b870487370e647fe801f00ae202c239823104963e442368455133e3c8a1ccc37d0732092c7c880ab04623b742318704873303047f6841920110e162268e9886fb117c7f04373849a12dca9a43719ab2520476f4367804202a2199d22b0666522a19cc1b9067223ca004c0092b290d8e2b7895480fb24ac24a407b94d6259c328403f8536046c9bb807b007e01f400e85b086bb171409a852508221e2cafd4359962a26a451f433b8402006200ec1ad0f02545c025801d103606ec3c783c907861494195c01f251e2a8429891da86470f241e1801f06450ca600f8a928647006410094ac863b007c413401d8622007217ac3c507920f0c60f91e1183100761e483c3003a060e00f8018803b007406fc01f0f121e043c783c313610076118808f04ea4d6c0008183003a041c106824d26b600041188275011e060c21787f710520c243c981bf0f0206b43c782f50b860c7406f8a430925037e025801f020e1e3c06f431d835a1e042e1801f08a212d43c981bf0f1e290c24a42f5a6b600041188275011e060c21787f710520c2422c84650096007c0838793037e1e043c796331006037e943852101be1c1c5588e091b42389a179c21f0f190b2e0178d44806700cc67b42c78c22262a15fc06d0ca9029e0e8811b028a32e400f8351014d0ade64393a8856300b413f8dca854f34b4373428b92462b22131d35511b9097e9fb81fe848306ac0dc81448087091c33b4041803e0104021825f21e609048728425083e436c870824d0c61097e131825f21b50a1e1a889a684d3007cad542638482439421190ee84bf010c83b8041206208cc12090e500ae11b422a84731e9e11d48714241808641dc0209031046602ac22f90db1dba118c87884e721dd010e0209031008643cc11f86010482436c22f846d21ca3d3c22a85cb21c5090602190f3084e43ba021c62f0492010c95a423b849208d602c81c3806e01c2074c05900e1010e9618180808303a40e180431e9e0a6c020887281d3070c86880431e9e4a7414d90c5046a091c22290f301560f345ef86a301d108d60218f4f0536185436581c320ee316c1b1909f21a243142228df68387010c7a7929d0536010493b909f0156007c0e140e988ce4392021c0ab003e010c11a80e9048a053c43940e9846a007c02180e9213e070e925824521e641dc0a782a3295a2efc531838f074e0e941ed86a312762edc4e1835f1779010e11a8043062e007c9db83a7038508d6074861504020a6410383171216007c00c8d1d0d7503a6055828f0c2a27e4074888f07661d9c054816721e103a614780e9010e18544fc8f13265e02ac045823b003e08d211dc31721a20a3c05590f102d6046c054423588c616444e290e481d302ac147808f0c2a57c49d589f928ee3c4c1cd80a9034e06cc868816b21e2118c22b859121ca03a44e2422f86fa100a0ecc7b1276d070e0a3801f2892070c90581ab276e490c57e8d8325520764055958907b614443208b5514922d2c5a9868b039a215a0e1c01f276e51249df81db021219bc0a3888723e20adc3f69294831f00b46e180c88147118c05183db0c22007c3098ea7004e1652051c1d9031e007c30a86110c12177c2ed84b50cfe09341068059020e08ec120822f01aa4aa411a81c301460c62120c5db0bbe1824308861518be08ee126823b29ca52b211dc20d020e016411780d525520ca411ac039046a20cc2d8423592d20c5417983670995076600f81d3096a07640e74215a89208460608e9883b34fbc362838f27564aa4a2441d3803e0f6c9db41cf803e4eda0d7ccdb0e1e1c34839418f803e118c67793b70bc6074403680690b82119cae64157803e00ec12595aa829f053c0a38886829f00ec30a876b2ae6053c3c2851328c60bd41cd806906e1053e30a89950bc2055c0518f1309f9010630a876b253a01040c7814f17a619bc03f873b0736073c28c961b08de1dfc0d741cf843608744e484a0835f221c2f082b307320b2a0c7c615253a24844fc82450989053e808846f028e010474a920b0452586c0d583b3029d02a657b80a915de063c57a81af07b62baa0bac249271d0546106938e8153007c51c80a915d60b7457b40a982ea02a4a3a8af4815302a429d8150835f007c4df418f8b66063c29a815182a22bda0c9c06d0709054600f8a3902a20b741eb8aea82a30544573801f147206bc57887030326514c49d41af82a22b9c00f8a390592311c5728aed1396064e00f945082a306bc57c801f14720734a6c889f11a6220c0a88af126220fec153834115d6007c51c82c9188e2b9457693ef071e24e20a8c13515f606bc57c801f14720734a6c889f11a6073c0a88aef024648e40c9415186ee007c51c81cd0d8655340a8872f15d60e3c57441cf826a2bec44f88d3039e2bbc091835d24722baa0e7c6c302a24fbc57541af9b02064e00f8a3905ba)) (q (ReplayFast.packedGroup 6 0x8c400f80150c2a1f344858989058106be0e88216835b0004304871d0e3619343a985ef050906263b0845709f61344231858b0dbe007c3058659046217247468a6b0d0e18ac316862f040214842468ab11206341c298882682a71cac3c8801881df09f425082730e7e054a004c00901de118c7e540ef801211bc78d80ef1f8a115c7e484251fa6105c7e3928702ae062406040ef88d2002600480ef1fa611b478d845f08aa203c02b85191f963f240c4c23108e611d47c340ef8012117c7e584291f9d012623984748013002492e8189028e01240d68f8701de3f2c25994ad1a3a0aba0d6c0491f4206240048fc5035a03bc7e541ada4ba3f440558467089e12cc0c88fc9276e52b4054823105423b742b387a080930624004925d0156007c9db8231074e01220c4c00901563ec40778fcb08ce113c25984ad1f9206241478f87047a16aa0c4cf1b00ee3ec40558fa1053e199468e8f95047201847e387bb277103be7e280ab08b2105c7e387d702ae08c4024c5ab1f0d00267e880ab003e00247e58ab10092116c21e8f1b0322037404d86851342121c1b18acc8137530c5394049803e00247e58ab108e63f140558fc908e2124493b8fa11b6a219c40687fb03d20a8c7ca8983046210bc7c3824708b1002600f8fc51fa202ac233844f096a3c6c0c88fc908e601dc00480a9009236d421a8fa10ac6159c5388c0305b602ac76e8b53074e3e1a024c0ab10ce213c3e487fb108a0bbc11b8215046210bc7c3924b074e34741838faf1fa63e847ca80491f4d00267e480771f8a00bc2398fd101561a147d881891f0e13f47d080ef1b6a4b341ea88670ef2069c40687d10ab207a404d82c90011062603b80ab0c0e08f4083c18f085e3b743f885670df903be03b847301563e849548db5251e265c433856f0fa24d1a071c2591329037e24b85c7092e05dcb1b801f09ba038c24b93e12c6e037c2548cd281bf038c0e280df092e5684b1b801f01de06246688c810f320e241e9800f293a272c08341898952038a077c0e301be125cb1b80ef0952038c24b9637198a36e4083c49d194103be41d88c7107e216c24b95a1003e052c2b492e9085a12442518799095232041c4939a81c7007c24b963701de2adc9f08abd02ee290406f849b2b7e10b497588911082171c00f8abd1482249c07140ef892e58dc00f8db90935038e00f8a9f038e125cad088d5001e22fc4e5849a81bf125cb1b801f07b6075a058c70b0dad01ee0d78d232075012e2258494803b124c02b4001803e00040dd8781035a1e3c025807b2836007203dc323020e08341e483c3049a0062025c01f07920f0c00c832300021e243c083c7079250341b9401d800218340df805700f632ca000c0b101de037c0c48001011e007461a400187920f146df801f009638f40718001060a38642e08dfc8003342c00f80ab00020f241e186251afe181c76e818f0b96390c3428463132e15c472740e3809602ac00081071a8e50fc6bf82330a9a3b72025c1b501c60f141e383c92882008c18d95af009506d600f83c507920f0c342899702362c2c4d682c913520e0c17a418981be376c0da829f003e0dc41828188836b023c17080af06e106261e281ad036a0f241e1829b0312007c34282c1099503be07780b1035a0f2406f801f04020c92077c0ef049e02c41e483c30522023c14f844481df093c058801d06460a7c06f40e387920f0c00f833a8163038c07780b086e337542e08dd8816302ac00081bb035a0f241e18291003e02c416084d506e2075c76e850b0b1636a422b8463251e180c4bc84a71b250dc614880ab00020fbc2cd84df0b7a118ca4880dd06e11356181804b803e02ac00083c707920f0c1608a930b863b7426a804a8b83041c1e383c907861702071c30b01c5170e0838d77063e35ea071c01f0602041c1e383c90786038c6bb8d7b0b830c7c54940e3861e189405583010002041c1738edd0fee20a402584ed0a72038a2decd3d290237e209dc62f027516d62d787268b573f147e88fcd09b63b722c6c5ad091d15964ba875e8ab711ccaf6404f809e05a40b38f64809f013c8b3454d9d4600022a3d5ab0715150e01080ab015114c645382b28a4f00f407445198496203a28bc01f1a39132e10087a2894b003c4d980f88933007c403426f84de16321f1c01d07c5089e1558670844308b42f381ef0bb6088411342fb83e20bea02fc62d00bd1176308855a877307749bc4255877e1e64377877680f7183402b844b00f5047608e854a82f319fc39985af02f1059612a89c11eb205947df40b18cde0a4c1dc80b085d71ec417544599f8a10947e9437d8abe0c6a1a5d63707f10a7634c834b09220df4a5685e50bb60a721bec699100606ac1a5849106fa2c0400c437d8d32123431c862d2a250c961ea80188087183c0214237846e3f84055837d1f22116422e8ffd064a3b7222cc37d1f2208fc22c445d846e11747f04445803e52b21ccc01f14c508de1cc8445003e117c7fe84551fe640341be8f910c02172c1be8f91201a08c411b80791f391176212845987324032223c03d00e111162368f2286fb11141be8fed040203021bec399201a107c20d837d1ff9111601d957301560e6480682451f863e7400f8725088e0f6c9f7923b0ef6481422c938f088a190c4b744598a2212d47fe44478156) (q (ReplayFast.packedGroup 6 0xd841c695fd1b221a9c13f438d80ce016c1ff892d089e3984afc88670fa201cc1a786110f6a0e349df89f927ee121425784dc871b3984afc88670ff639d473c85a50b460e3471c816b0aea134c736438d8532585a1b0c3531bba1c9a1a7c6110eb619e43aa822e8507118c1ff427f955e380a093d35b00cd025e033827f19ea025c9ad8d10812f049c2d780971a2d049e0938d28812f34942738427012e34ba028c6af01ea014213fcd25069e344413f8d25069e34440938d2909d6025c20c8d16812f019c30583bd012e055c68d8cf91a7e21343eb87fb050608c413a842e869f117c1de42ef8cd60f1a158c4511cc109fe2138d2e8487055c00f8d1d1d3e07bc6e641f18b4a169c2d18ce30b0a335a0f7c5a90b4e531a07fc0770b52169478a8270813f113cafc8e6080e707c40f683511bc2361406c82b080cf090c03981ef00ce03fc04f82ef01460d3c13f860306c204046928d29084e34bc1418d3f249633e21b0c4ed2c2509fe17780a30b4a168c6888d4d1cea39e427495f910ce218c3fd88970aea15cc0b587491c720c2c6c2860504fe1b2473f427f93f21a1c6f085dd04fe08c4064434f813e03fc0f7824308c60bbe1de83ff072a180c2768100848707bc12180ff013e346c1d68e6105de118c75c42ef89e60bbc42288752c063aba039c1ef0486019c07f809f0b4a168c1d08073069e398427c83d0869f027c07f8067048607bc03983e90bfa0e841c6848907d217f4039838d07c20e82138c5a50b4657d2039c3a10b5216942d18d111a3613e4231921f1a5221144248813109e225cb038435086615d468080730cba05a41388d0d069e0d849e58d0487d30e8427b83e91a22346c697860908c6487c6948283908a212442788972c0e0a0c680874913f10fa627b85a50b460fa473083d188c6487c75c83d1109113de27c848989ee118c73c43e987c2180c08043e18b4a168c23195f92c1e39e21e8c1672c190e861de83ad07fe180c1c6c4f9020107be12180ff013e117c30983bd03de0eb2121c06701fe027c22783bd048611541ff424387420fc41c685a50b460bbc2798243109a21243a587fb112e0d242ba8167027a0c2c36483ce874319b4330874904860e3622b83ea848716942d182ef09e6211a033c0ff013e019c22f83bd08aa0eb430981ef87f21344afc88630f86580c1d5406781fe027c1d08067077a0ffc1f08603005e04041d6824307e218240f78231047219dc1f4424380ce0e8407f83bd07fe027c3018101075a00bc1f0824303df180c13a85a50b460fcc76e845710920f3c1f58897053215cc3a58348820357e442e936280cf019c04f81011c3a09d4231844f1cf23984afc88670ff607bc1e884891c71040603383a104ea027c2d285a3020107be3a5816b07190406301802f08c6113c1f988451092213c44b95f91c4a3ae40808575053205ac71f4101805e180c22783f3108a213442787fb2bf20f446c7406784ea03fc688854500ce19b433785dd1a363404118960710ce1fec217824b19f1019e07f83a10a8a18240f78d1104ea027c2d185b10fae18b411884a11d1a1bcc9f581e10e4604043da84631a523b7467c828f053225f4686874b00cd16c607f8d111a2e16be20c8d248a8b027c07f8275074234446848d2f04863b7467c828f053234046868463089e34a468d874b2c0e3c1414141ef83e207bc1288d01054633f21d0c09f07420ffc231809f074258521c6c2750ff620d41e88d85053238e41e6838c87a3181411e80c8874313b4b05412788c60ef207fc09f01fe049a141c5a50b4615ca093c5a50b46119c22d846f08da0f441d683ff07d6581c2798863109e225c4228573243e34fc3a5813d079e0c2c1a440ff8156119c93b82950b52169422d849117ca2f4c23792de813f0e8422f8e85013e36ac0938ec308c6119c7878d332bf2213c42280ff1de5049e22783a0813f0e8422f8e8501560e842318467089e3c3c6998ec300ee00bcafc88670fa2027c2a281671cae0c2c11b40ed85061b6407681268583007c1a8806d00d20b022d5c01f001d15662ac854c8b370e8caee4559a7de02ac1d18bba8a9b007c0eb45158c461052285c45f27c113760a3920b2959135e05481c7038a29a2000c0010b6905e6000817889ab00044ac42a780020a9a163c001058d0216000808481070004041422f800208ba080c00102010d4e00083528987000447640fd800203f2031c00100c509b6000826c84d7000413544b3800217ca20ac0010829035e00080d6894700043b2449d80021d3224dc0010df5121e00086b688eb00047034459800221ea1f7c0010b610f9600085ae87b3000428a43c98002130a1e3c00107c90f1600083d88577306c29242ab80020aac2fc402585764cfc0128cc90ade330a18bc2e30d7a040c18b43c38cd21a7a1b8c65714b612a45d54119800204621b1cd8106c506be00081d10e2606ba1b1c01f276e52aca56433b887a3a62192c697126d098e009802304c50a6e009829a86471af418b42f5907a20e4410882d29520cb2170c6d10dc21282160c00103a2207a14dc02313390a46000806d04d90a160ee84d684e70ec436c95dc84c726942f04247a8a608643c58193856604dc0c942338c860af210bc39704c508562b786f083d300f413441bf803e0d4448341bb89da55e20dacc330076) (ReplayFast.packedGroup 6 0x17fc1f982cb108a21240b288b905320c340c38237048a0bfc7c98fa503ce188435588a90d8e19743a4868683b3118c7df8fb309b63eea0e9cf191f7e3ecc303842f1dba063c3f8875102ca159c42786110ec650cc0bd8f9e839f3ecc2118fbc8093117c23684551f723c647db81cf0a32015c0248f8481d303a40da41cf803e3f047dc86a308d211b422a8f1901ba3edc7df8351007a107c7da805b1f76127c29f4187839e3604055818703a607640e783d727de33bc1c7891a83b3074c055818716a6007c29d8d82830f076400f8d8303a6073c05582db14e214ec32282db015608e45328343030e0f5c46b8cef14ee228c3f480a8847302ac1eb81a919de29dc533822b015107660558b55039e07641c781cf015649746018d81181208e45e484490477007c5394239839e06a40ecc0ab03b202a467781ce83b3007c0e78d810156360c5e881d3180614ec0e781db0156300c92081d90456302a0f8c117088d07bea45821f066505f60be9270834f069c21841b1803e0d4446241a58cfe19e428a41078c0e01dc08341a181f614da0cdc3850969063634e95808317015424a41579f1e13e4838413180721592093c4cd0f963742080c9a92a61031630583e50ca901fe15082510a2501ce1d9807f02360c4c0e880730dc21b44062801f06a21d8494d818d080a1354452867908b901fe06283b500e60c4430c807e800b001412a40f5800a1f9a075c0050349039e00288ac818b0ecc2ce8582813f07cc25f40738b3a01cc1d985828137026c25384a91805020672e81d1031606cc1604073823601cc03fc3b3018901ce08d83b312ad0146305849b09410016002805100e5019e45d899880a3119c1ca4005800a014404f842707e100160398037003e001407a810304d236c409a92390f760924943938f0b464a3a014c0ab1da500160028e2300e601442138ea5047636ec1ce80e706a200dc07a84ef0472019c034824b1b16181c17392150fe203ac4278029010201fc0804067800a01cc02884271d4a08ec033860b073a039c07a81030e5204c402a814503b6054a080cde72c0e3a22028c15700a103d6039810101ea04040938050820304040cd84271add066e0028d51027b18b46d895f71d1904062138073000a027c1f8839d0c5a016c6d8801f06ba03fe1a8855e812f0b1c3aa83c6801715243058e8d05de1282002c09f075601cc005800508c20e52002c00500a3027c1ff400b800a01cc00584d309b203fc09e8051012e11842328e7880170014005887710a204020abc46d00e504f643b8851000a0406039846d03de36dc0398421047639fa005c00500e6019c2d485a50b4e57cc26484c7001a002c2e985d10812214c430843b01fe4d6c15883fe81ff01cc07acd4d08c204f2002c41900e6001426d839508ca3be204bc28300cd001600288450f7a025a002c5a50b4e03d426484c7000a17341f940f590ee214404bc1ef0836025a04fc46700e5025e0398dc704763bfa039c349033601cc07a81b1012e13bc2738d6a812f025c07a81a12bf2213c422885f10a2218c44b81b1033601cc0808d3f0832027c69b81571aa1027e07f8243013d06860d880f5033601cc04b85a50b463ae46aa81a102ce15d444b884905a634fc20c8ebf1b1e055c74441b181ea066c04b807303623ae46aa84f504fd06c607a80972bf2218c44b81b0820301cc04b81010bfe066c78582711add06c60cd8073012e3be46b284f504e106860cd80731aaa13bc75a419b82060d241a783610362066c03380f51cca154c3bc87852bee0d4a07ac46301e9066e98b80670d7a1dcc0d0819b0ede169c2d18cbd18de0e340f8858705110e3698b85a30b4e31bc03386bd0ee606840cd876f1cca25ec671828985122cba0d8c361069e0d2407a80670b4e168c27f85530aaa1e0c3bc81a70362149447884af1582337c16e8e8086c3048c1a785a50b46330c1a785a30b4a169c66b80672bee33a41a48097061214e475a8ee71c2257e49038050869f16a42d285a706c20d3c65285c524da1bfc9fb434f80ce0d241c68361020615ec98b81771cca154c1a7878324d90e3627f895307710d8625680f4869f019c35e87730b5206840cd876f0b4e326c58d8cad051231a215dc01f096903de07b877b05750d2622780f485130e0ca3c428386120f9a07ac3ab05060d3c1a48067027a0c241f38073012e16942d380f50d5e133c43e87fb06220f3c1448ef0869f019c187813c85070eac04b807309c657cc43c8861112a16942d195f9075a115cafa83ea84ff16942d18eb91aaa37a4757409f9b4603fc6c7407380e611540398097013e117c1d6409f80ce4d6c04f845f0279027e22f80672822019c26884fb01fe0faa039c361071a36dc04b828304fe39fc04f889700ce182c73c83ff1cc257e4433885f0fa221441a7807303de396c316892d1d1a0f1c359866b0baa233a1c6c27f1cfe019c305817286c3113c1ff427f8506025c13f8361013f218c04f4361912e39d42688e7907fe019c2d285a70b46108472d805b089e3984afc80ff0aea219c6a6816b0ff600e471c8e6d00e20c3440e82311046361215dc77905750d3e03385a50b461d243b1857702d638e213fc09704fe224c427809f813e0ffa13fc3ff1cea108472d892d00b618f4141809700ce18442278e612bf2219c3e88073069e))))) (q (q (q (ReplayFast.packedGroup 6 0x5fe3a1817e869302ac3e74347803e0d421a1c6d30c51031e0af80c6867f09f41b6433d8d02130a0f2c76b03c90bb617683348677020400c43339a0e061a17fc685030d0bce0c38d0705df007c56742e798c22d7463e42d38d9e1b7428f42c1875e5512158c6f70b010a5e1c893ee851b00fc2778042851352b40c38147002e09f408987eb0452178410d80878abe021c1f74287880652b2141d087126645b213fca4f16e60b745ba427b84e20ada112c6d50885005e00b80130022157a086c0ab12dd0316ad08035818a1ecc38e87b5101e04340918035089a009c2d5410d818a1c743da880f0a1202fc2d540c5803e09ec36e93d52b3e0314120827e818b1cac00f801504f61b74acf93d506a217742f886d9018a1c6c36281430792157c086822484ff11f40b7410d821a0dac3a38551201e09c2112c225093109ee00f85dd06a218240db426183660f24120417f84c20dba01ac03900e200d44ae815a806b177400f803900e2016425a860908e202bc3438d8102fd00b613d8035005a3da213dc9772099082e21f8494831f1eb434983c480970d4402584b483171b3417c83c682d7007c5f04077815601dc53240ef815626ea03bcbc505ba2f22030c48d0b1a03ec49540218042062c22a846d08be184c01e8061092219f413e829d053e17a4a62943924a203bc2c64061807a117c22a802103161a142368613124a09f427e86a9023a164c40189ab2b260be2010c46908be00847a481d88043015c0c5827508d21154236845f124a13448ab8f5f22920184853828f208a23f4300802d031e082c01085d326b61c24a0b915880c311b422f8f5f08aa452403b8057031609d41278665053e145c0b5908100c2450410081e884173d7c8aa80c90fe2213c58c9150831709f40c5845508be184c01e880f00ae04e40f381ad121d062e234845f1e9211a4236845f03164d6c12b8725003e4fbc5f0418b82f2007c0ae41798322150a0b5c8fb21e902b64a8848f0d6a02b20b4d5f72871059e305865082b7016c0c5404b8b5a012a098c27d087200dc2a5411d88ee090208cc60d008a007c02b813106a2243c09c40f5817a220c07a410f82de124a083c49b023102be3b3933b08c6164433f86790d0a007c02f827d0eba1d5c3b08179036e057445b8be080bf1d743ab805f015e182411b40af88c611a4044c03f2aa20dd4214910880bf0224231805f0d0a051a02fc4690eba1d5c1f286090ece09f424e84150dee00fc336805f083902263b3827d0ec21a4c39040818102100415980390481020600f8187002a17649c7876b0f161df4aad81b52476020401e861306b6117c234840f1312038c56786851e922ac4462829317460cf448c89810c86455a040c1872ab61a6c2ec876b10ca007c3be923b2ab606d43c5920501824e3c5678081039e318c16e8b792b6e14845be40818d3a560432c8942807f022422f803f030e020405582310bf602240b99105007e025c81d84671eae113c2319119020e44aa04bc03b19fd020600f803f030e0d440448463225608c4044845f220a020401f824d0156051c0ad84d109e644bc0d6809703ed020604484670112118c7ab85fb007e02ac01d820b2256059c05480758236020201fc03f207609d42fd808908be119c03a844f08c644140ad8f57223244ac303816a81130474882846d011101d6118891d0cee043a01fc03b073601d413f912d223a1a8c20f811d22224414044846b015e0a5c059828d007e44ac87b8d0312fa010c0b48b0280eb01d40f5c24b040d01d600f827508be1a142338463089e44147ab912b223200bc13d81eb02ce13f48508d030cca01d20f5d12d220a17fc895903b068e056c0b5c18f09ea13cc0b5804303d644ba13dd10504ea347481d87c5020f041c2ad8942823b447413f8374811309fc896911d0112030413d408984fe489400f911d007a17ec08e8089102d047688e827f225a1a8c7ab80dd015629cc01e85fb102e107c888834b1592047414e94390cfa231208ec03d088210f4229811d158e2ad4895427f803e0d4413f9105281a015c01e845502720a740f386950aae078213fc01f223a02ac172907d04fe08c4125903b05ce1fc43fe8283050e52b41ed809a850f447413f8231049602ac1f6801f06a2105c888862d1d1a17a40ad86cf066d0a0e83e82a1271e3aac943911084ff007c060849927521964ad08ab082ff0d4400c85310bb21a6c32985f102fd04e609c81e682cf059c0b58043061643da138c33b0969095603f920a84a352746408cd1068a2e641238245aa822ae207bc57901ed090e09a934484730ff423c423787ca1942103c60f27aa061c24c82070801073e4b189af039d04e6246880300be04e42d641e78c1a540c978865083b3007c55841d3926219620aec0ab013504c60ae83510c1a015c042843f121e04c46d88286834300e40d041cf94be2aa419f8a94824f007c522402b8056059c09340498a4e06d2021c1d30092076411881cf008507660248fb301823ed420c8fbc80930124118880e83a73f040e98fb5083e106c6ab8fb883a7030411880491f663f04212804380863ee20b2c01f06a2176c2f282f28087118c233844f1f6e010c7c280ab03a5010e7d98615007607640b28fc10496010c39587cd098a12620b2c0ab0c2a119c78c844f1f6e01dc017846307be) (ReplayFast.packedGroup 6 0x2e640798ba100de2eac294856d02c6007c52e822b17661b641eb8b8316c61eac05581e308162d5406e81030762249448240c7819a2e640798ba100de2eac29480c712e20f5c5ba822b1765031e00f8a5d038a03345cc80f3174201bc5d585290ada125c2db889b1116031c5ba88e300322ea46438270818f007c52e81c5019a2e640798ba100de2eac294856d092e16dc44f888310122dbc0b880c7175101be0798ba1019a2e6429583db17060eecad0900f003e29740e295d116de04b42bd84ad175201bc5c840f3abee03cc1ed82f30502486c6314281803e29740e280f307b62e0c1408bb3019a2e642b886c307121ac43b885391a310a0628d80f381e609e613c8bb284f7065c00c4279815604263428b5481e72eac00f8a5d01e607141158b75019a2e649598b6f2bee0bcc75e810918c508ce5d48109022b007c055823316a903ce5d580cd0a6a2e62066c0f317560334179853b04f2076c0798bab05fe2ecc08a822b15662dd213cc0f317560334179853b022a0bfc5d98b8301e62eac066801f0fd222f4631818700324c3c5ba839704b225ca08ac01f14ba0454011827905a22e0a13cccef15c103360668b831262061a066c01f01e60dc40c380cd022b2b842cc827a819b0f2c17f8bb301e62eac00f8019019a0d7c5ba40cd830e257c13c930701a20904066811484f31a5c0f0869b0aad08ce5ae801881ef007c1b840f3870e08cc2ae8f4901e651d45c140f3803e297411984ad172202f424b8bb30aba25841e581cb02ee2b842b480f703ba403c17980f302464d745b74233846609e213dc0b3058109e600f83db003108ce2c58f49095a2e441198ba10487162c37292a08467143c64383fd201e0bcc29991a6831b001400f818d04662aec1a28a55048e075a119c00505ba063600f8a9f031a02ec05e855918ea57240a6863524d9063600f8a9f01be063463a84ad283a272c34e95c92b5a0534107c0390f750636641864305b62deca0e89b918f652bc96a88552571001600f88bf031a25b41078c4904861564a4e8005095a31d405e82330f761fac13c85c4846731eca578898841f007c45f82dd2939063614088ef0402007c45f835100d2083c1d8949d031a09ec131837d0d7a0b746418c490dde08ca13dc01f05610636477801f041e16cc3be87850d0208dc1fc87850efa08041b9818d0d3a12d40ff420f803e22fcaa0949d003e22fc16e88ef0b660d4c107801f117e129c034820106a2320c6248dcf04f61bbc32183bf17720af444d86bd01ce1a24345826318ea0df414992a88563550445f4291803e0d4408d83af03a201a412080a505210a06055820284a7007c2ca4005848615649f0820f11de527406f801f117e0de42ca82dd190631243218253000a1a2c63a8181271d001613d879b2876001213dc72d0e5e0b9a129c643040201b48338281081e4612121d49d003e0b2445f423b872e22320f1d2bf248e4ab2080c10106b10706a5b8022832702ac01194ad07ae33bc1c783db138602a44a3871f06be078a080c1011aa504de8f18c1f058a2a6207ac0ab004503663168e8c80df05c40a580f480470364601802307b6061c0a3801f139a52b4066821900da04dc2e74023979203646018187028e25fc1ed8bdf003e0774a5680230682302429888a70436087426e82910302099c2f887248047036460183db003e52b40c980a900462fbc11d806f0b220364601819307b6007ca5680a900462fbc11d84bb00df040c05480d918060f6c5ef8c0b00de15c4a58883f107220ec3f1882d118e070412994d317f908ee0c980a901b2300c1ed801f295a008c5f787bb17ee14ac01f41c18152302c2b88bdf0f3e01bc0e38bd1076e1cbc1ee9323062e1d3a011c0d918060f6c5ef8187028e25fc14283870026008c60582292962093c132883927462f420c9c36b01b3051c0e080d9015233bc0c98c090476007c1b694ac84770364054818719de051c0c98c090df24db4222419381b202a40c38cef17be090c0a3839506822f2410c819281b308ec0e0814701b209eca5682b118120d8c1b6cd7d030214c2158d4ad17be090c0c3870706822f240b28e8d0d4909ee13d93ef24761ec4605822b28a909ee1ba852f2bee2fda0e0c1c11b022fbc0e08bdf003e0d8c53994ad179214d49e9889f110657dc29a85b317ee321c0b8931517fa09ec5f441c197de30240e0839517be007c9f7923b14e60ddc3d881cd18160dbcaa641c197de30241b6801f14e6073447a889d118e0ac45ef93ef24760ddc3d88c0b03820dbe39794548563007c60481870796090c1a08bc9114e2732121c5b307960dbc1b68bef048602a42b1856f17fa302c1ca801f070a0e34a6f82b106fe51a4604439587961112121c55d00e6302c2b08bfd088a16cc00f8243071b0e145fb8c8704e24b8488783fd17d10e1624b92e10a210db62b6856b06da02a21b7c03f06de0dd629d8c0886df00fc1b7853517dd0dbe2d9801f01364b5c1bb87e486db01cc605405f80be1da21b5c177180503de07b8b7f17520b7452c40f781ee2b0a1b0c36b01660d821b5c01f02ee03ba1b0c17706c20ebc0558bdc86c3046c21c424382aa090a1aec3130d6a135201ac0350cb10d6e125829e86a71eac47f434f803e1f1a112c01f021904863d68224820f1d6c083401180220482000c6f50001)) (q (ReplayFast.packedGroup 6 0x10c640805f07ae334a02fc043190203ac0598b2707b64fbc665839106be31aa021c0430176017cafb8cbe80bf0f2c00f8ab92a82017c66587ab0a1e010c05d83bb01662c9c00f8ab92956314c0968091190e14bc3b692191942331413893a880bf010c05d805f01da024e3278e3280bf0f2c098404380be334405e957100be33443d28093107a234c05e8cbf276a1af437687170c7a20840598b27003e0804021815519a64e2c1d880a680bf0f2c00f8ab92a822804072864f0c9a03b466580b70f5a0ec436c84c100bd03b61aa88a70a3d03961238c53040202f465f80b3164e2804076824d19a608349e794b0817b57dc05e40b799a602cc59380b7042902f60598b2719a21e94049883f114603940ee80bd199503966688093107e039466887a51146332c0598b27017b02f429d839e81cb03943ea8cd281cb334409a80b3164e007c02180e51d19024e3d283cb003e2ae40598b27038a52c41e981d70126334a059c0b3026a046c91b40b382ee332c65f852f003e2ae40598c81039601cc669879f0216040c2ae85bb113e220c08a8c530eda4c4465083fb024a0b142ac412583360ada08ac11b03a24d72059c0b302ee332a059c0b32bb63342059c07319a61e7400f8ab90a764f4444d889d105a231c0398cd30236040c1d4855d0046161c0598cc503aa1cb463583810b1e1d3c17183a5064502ce05980f4821705dc05e4103823602ac0928bee81d7037c05ec0b7199502ee00f8158816f007c2538ab88127065c4c940918122341c64040918332067c55c80bb0ab202f4650936718d64e3c10692a9049e0534593820104361a741318115016e28041bd809102b20b4c2af831904e60b8cafb8cd327ba32fc197882e8123280417a88d52a1a334c19e8cd080872ae4a58883d1042055402186ef034602ec05e832d0ab205446504043a96220f44108155008606740a4814b1d6e31ac66282e3072e2832021c155296220fc3f183891572072c1dd8201046209d4075812b025204b465f804302da4d9408187bb1995010e4ff8a03012602443e08f090fb240cc0858043061e01ea095c12b02ab055462940ed876203b20acc3cb04a1055635283cb03ad05361d780a48263007c1224115843a4e3a056c03d0c224d6c1a886a9053a02b439e8412821306ec70740f383220d9a06dc7370e6a175c31940a785c60c52028c0510e3a059a04fc44f08c601bc0c383270cfa1a0c2dc809f057612bc1088018813f007c3d995cb0e4e06ac33b815280df0f5c0ed92410ef60f5406d8e1b00de341c05394630d0e19b40ad887f13f24aa44908d811d1a48941ed806d013e031c401943908ce12e4292409f8482033c04f830b2a69036e70d806f07b6007c0ed8351002a1b14920877b0efa49b4a1c8261021d03368fb921b26d1031e17c816f122d01be19980ab1b023a340378455089e097a037cd811d1a48949fb806f014e341c1ed80c7019a117c1fc846d007a4d6c00f851102f21b6c181834311d62fe40c940cd803e36041ed8e8d096a097a037c46900dd031e683801f07b614449fb9225014e360491d806d00d2569425a825f0ef622cc4da83f908da20c460286a1180246fa053cd811a0e176c30986110146182433f806f014e4ec43be825f129a116c43f40a787b6097c0558023013626d40868c0d180a124497093890f3610b422d8bff07261cb420380a880df360468380af00de118c22b846f0b8e4efc74680a7018e097c24880ab021a026c45b8088818f3a34931948303be11d412f40a7a77e3a34308946304be0904401406f9a0e01bc2cb846308ae36040ed93bf24821dec3be926d1d1a555c12f406f80de118c2e38d07015e007c9f78d81061e4efc74680ab095626d45f8406f815e118c2e384d100de341c22b8cef0b3e047c91d8779003e0d440ac8069030d01be9f783a327de118c2e38d810ece13442318c430156008c05584d104d612c470786a31269002e1a3800b0c9a029c037845503ce015a037c347001601bc32682770312239a053c06f068e002c231864d04ee117c473400b9d1a1b3c00540a582360744052813080df0b1c342876304fa06b2003c00715c2029c5ba806f1752007c52e8177175607340e8811b019a2e641b88d791cb22e82037c00715c2055403785871d2d01be0038ae1075e061a003c0cd173203cc5d0806f05e614b40038b75018e2eac1158278818f001c0798ba100de0bcc0668b9902c6007c52e83db17062d8c0638c6301b62ea448682d117662d541d88659029a24941c540db821201bc1ed82f317061e940b1800716c62dd40798ba1003e29740e280cd173214f408a8bb30ae20d5c0de82d1121223a443882c51b72037406d87a104722e4208ac7af0afa16fc2278e64821301bc17980cd17321b0c5d983db1706007c52e82d10211031e03782f307b62e0c3d28163000e2d8c5ba80f317421bb40668b990a5a007c52e81c507a621b468c883f17661af442d80c706622ea2063c2b90762061a003c0f3174203345cc80c71766001c5d582df0465001e0638bb301e62e8403782f30dda03345cc852d03ba0f6c5c1886d0712318c4868133032a0bb45d487830c6e057c00340c7830e0f5c00f827a80df03cc5d080cd173201bc5d5856d0a52031c4b8880917062dbc956889f110605c408a8ba8818f2dd40a480c7019a) (q (ReplayFast.packedGroup 6 0xee00f8a3e80430c0c1868052803307ac00c804f012d006628b81b5009e4fbc02a803b003e080410481bf0142008434284cb01c60062010c0210715013e28b801f053201bc02740558616015404b82010165015602a8097a7de007c143405582464fbc08d803b0a2e50bc182820100e20154103801f036a151c3d182170031023e6d89369049902366d8862d2bee025a02fc05f0c5e023202fc05f0275013e0558023029e4d62022d5c9021d00cea8986390be100be22f90450057007c0224009805e0024010913b0066118c227846722ce3d9427a914f015600ac8ae402f804200e40178269071500be0278033005e0c448b5404f8462013c7b280212276412430380ab01921fe44258021227600cc08a846322cd013e2338033803e455c022894522ad00be010913b021a00bc0198008805f008489d810d005e04640278305219d013e35e916304ae13b4672940e806713e408c803322ae037490f884d0fba1f4404c8b8722ce42ac05784fc806700cc00680ab011e013c1654033811e00cc027c463009d046600f86032276011422f9156822b04643018607022a45aa08cd16309ce0fb49b18f65128a119c8ab411586224122086c4671ec9021e1a8808681db01d40c3404784824d74110401580da0774034826c801f007c00a86c5001e00e40f981432b56121c02c830901da0c049f780191312097402382fd0e5607fa023c683008d03b600f829706ca006415a81e101d9003e007801f0fb6196430586771b0209040a9400f805a003c6f984e109f23fd2007c01f021a19642848d81001d0436284802d003e09d439282c31ff6471c0ff94810142419a056d1c308324682050c03b2b5501f639787be80f3048c4404063836a08f428b804c80c31d5425b404786a21e32022c0450a161a140ae4045892e018c023804500c2018e2d0892480c319f449283f7156211541a884970c2602b4354829d021a50e44d580610481011604d861308aa09d44908063008a4efca3184971562555c40181ab1cb101161a88497008a03ec4c68ab080c70b34029c31906262494029800b0d81014e36d806f08aa249400f835108da0fdc031824d00b209040d3805280c70fdc03c8843003100f622f845500ae00f409c404ba6b6028200ec04b08d2403c00f801d096a112c08a935b008a007c1a887250c1a507c23b95f71b6201f200ec03d003e0d44092860d283e00743c281e10316015a00ec1191cb2069c1208063003904966be840e809704542a0811501f60114234900f003e140439281e12bee04646d8804a8233140408c41159162117c0a282410e4a078409a8db1003904361fa88c482170fb4052410386a20a148f9931881ff19342eb82f711550396072815720a103ae47b906281a3193439240b78c860bca052c2cd0059028645a8724812f1834328408d8e361b3c155833904a9014e046859311b500de08f81f2806305d4943402d805a00c406c8031005a57dc6d84031805a007c04b803112fa0a3c060805b049a1a14154821d051e0a4c12d835101fe0df432582d3123d00c60188097040200b4018824d19f6025c9b4813f043e007c1a8891080630304016c1ff012e00b4018801f03a60062016c1ff012e08048269101046200c48b680ab0e62029484381f90c4e014c3f887fd0506509418f90ad21aa00b43c3809700165772016c0310e62421c8808231012e080482680ab014a07e43f887fd05060c7c86a916d00a6189ca1290ad06020c2489a9187079a0a548c1802d0e1a0282018c031006e00ec00f80970412034405b81fe81a30a3c04b40b7816e06cc0d58486816f0ab412a94fb030100de0188201012d00c60ff80eb00d203448b6904d014a08c4150801f06a2025c05580370492421c14d862700a612f447280b70062050c7ec40eb81a208d404040d181a203ac076c65903fd03ae8269101005a45b40ff823d054202ac07540d1a09a440411e802d054245b405581ff01a203ae05281fb0fe21ff47558249210d03469d4809712624134880823d22da007c190800712020b743ff40a58c0a034204bc01f012e0294880918523061c3c0378be0812f029404b81ff2bee4da2068c00b230d029604b8249030d025e0c38147012e092c05282b3035606e406880b7a71e0a84826908704624404943916d1d5620043fe88190fe20d247ec8017016e43541749180814b007c0558023295a0f6c38f91831b0214ec0864097803e421c04b90ad0546051c1578187049a081411880ab14c6008ca5683db07ae33bc38f89c30d0e02a40e6856f267a19b41af889b22f221a48ff8d9b11c1025e0c3824d003e0e9a023c0970a32011c00f8725285e58dc0758517036a0292075cd07012d02961008371136a2b3a023c61b008e205c04b830d014a341c04b820103d21b4c18683070c36146402381ed01da1e0c3c280eb1ae605fc25f84a10c760164a038259067d03c600f898081db14040d3874101d7007c371830d0042025c1008980812f186c00f8147012e14c403794ac81cb06ec7c484f120ad02f609b8c19136e04dc63240bb8c12090433b955b0566126205bc0fb03e6020c4c44085828600e400f8351010a120413640b38072007c1eb807100b20cea04fc00b013d029ea7d81ce8123002c32c402b81e200aa02fc6f92509010e02180ab1a0e2fba021c5ab01ea) (ReplayFast.packedGroup 6 0x19f4341814505e206fa015c07f010a33ea00bc01f002d009601b8001004a1a043d6867b02fe002c0cf4025804a00dc000802b008a018caf68249011900ae015803700020a440128d810262057c080835f017a20240be8033001634b40294033806e00046c0802b0262057c148810106be02f401980d104760512029c001078e1b7c03f806d265a33ec0ff402b804a00dc0008d810056076433e868304de018c09884a700aa014a031c037029200cc0008045114e4aa400f826300ca0b4c0314033806e08040004025806e0004100867d057600dc00080970e4a34b403f80250276047431c810e804b113c01b809724e20004034846300da05b403f87250cfa119c03a868508be3604012814b0066087419093c3026215342948136812f00dc000800b0cfa04fc233846300ea1a1434182bb092e36040b9938f0262057c080835f047602f2031c2930311014e392803303fd00de03180370cb2014c02b80b5271e0aea029d1f700ae02d400f82ba806f1a0c01b807f01b201a40058b2d046209d404e81d9057600f412580e1005a3b7405684ed09c246ea01bc03700c61a1403787b9012e014c00f80990f0a29ac100837280a7076415d8173003207fc08580528133025c08780d30131025e33e81b126d100de031868500de1ee401b807f165a036482c823700d20da404b809d818e026612080cf02e9025e0ec82bb049600340a08143023606840ba8131012e035c065403780de1a1433e803703b20aecaf6817300da07fc1f6846d08d2103c052807504820264a8f851f0d6a141a04cc7b907b2054428f832b0262057c080856f237d00de342806f0f72018c034809907b2051431c8037019e031a04cc69d196900de00f8cb5021e00dc120406380c6026405a8683013902d63ed80570a4e020204ec2bb0cfa055c066801f00ad0266341867d04dd021603f81ef26d1018e74681650cb101560c08055008b14c434d804480ab01540a483c280ab00046c0860900aa002c326820105220afc0b380690cfa051411d8063012e057424b8084812f04a4042c10102be0d7c05e4063822603fa02ac0630132015404286090b92025c01f806f04de06e204bc533012d02160318099010a00fc299867d0d06025e0d88096810b015403180991a0e04c4aec81b880ab0154037817880c700040318085003e076415d808d00160784131800d022e05d2046c72500fe07fc308821d07f219f409d40859b0204c2031c06300de04c203fc0190499018e4be866f006200cc392401f8d3a035400f402f805e410202ec0010cb1015e0c38d07030500a639783c1105a039c15293308003061c000893103050046014800680030044938818700fe4aa49c7805700ba0004489405d84ba088c0a540018022015c03f938f2552061c12e869d00021e5c090818504b2093c06a8d810d7a01748fb8117010a069c22381c30336250c251850500c60232000c001029501fe02b8011030e34b4938807f0f66250400084e504ba052a03fc2bb00fd023607880f9000e068c08895e5005101fe06080111a5a07c40ff405780221c9200bc2bb03fd004610380570176005c07d80112ab608a2008c05701760c04184818704b6096401b80110e5625a202fcba700a9015e02b83190c161b3c02f807f0a61015e00b955b080100a608c82dd15b1003ea5880dc801b00f40148187001e003401482410cb2182c6c092c30302054a014c00b001b00f40168109005200f40168057003241a4006906280af006401e80ab1291003627686030e1a0fb400c95751e020fcc426882b0ff6015c006801900523e32006c6bd0c060064aba83f3108a213c1f6809d001a00a435385d30032038405a928708e610dc82f843f027e003c0c3405780321964339823103fa0384943834d271e012e1e5812c807b012ca81803c8097203c3068057281a11a4326804b023a07040e285ed011a04aa0e2c1b1027e36c438c84948383193421f813b0a0d04ae086812b041505e60bc8155191d01161a38324803f007c0224033868e00ca043c01f010d03fe1a380fe8207007c08141bf868e0b3a01ec347007900561a38014814f007c05340bd803e02f2087c01f021d01461a38050818f007c1a380c681b70d1c06d41bd803e24520ddc34705c1064e00f81928373007c45041b7803e07020d6c01f0511069600f871e81df007c077418f868e063a03bc01f00ed068e00f827e823b0d1c08e417d868e05f20cfc347036d066e00f819a833b0d1c0d24199803e135a0cbc01f09b906561a381ac8137007c04d4153803e054a0c8c3470509062e00f84a48203007c08040f9803e03e20c4c34706f905fe1a382a682f3007c1454175868e157a0b8c347045d05be1a3893c82430d1c090416d868e22ca0b3c3470679058e00f89c282bf007c4cb415d868e0b520adc3470b59056600f81ce82af0d1c3c64155803e248a0a8c34708f5053e1a3826c829b0d1c3fa414b868e17c20a4c3470d59035e00f80d6828b0d1c2f4413f868e175a09dc3470aad04e61a38592826f007c5504131803e4a3a096c01f23b504ae1a382f88253007c7204125803e29ea08cc01f146d045600f8a50821b0d1c25040e3803e2a0a06ec01f1475032600f8a788167007c54540af803e29f2050c01f1509026600f8aca812f007c5604055803e296a027c01f1501)))) (q (q (ReplayFast.packedGroup 6 0xa8c2ae8397121202f2016c3db007a24a40fa80ab007a02fc7698043031a01aa00dc02d046207d40198059000601dc0ee812f003605d40d3935d096608b42ed93bf02f60964ad94033805a0164118800303ba006c0ba8046805b08c402e81b4801f00b41ed800f0ab2048c019400f89a2003c0168077185e30ac2d9804f185a4d840258c2508fe235c468885b118e00d495780488097003c0278c2d00ee13449b0804b026a003c6158643015e12a403b8c2f0f36015446b87110dd249b202ac83708560fec291404f809600b43d9800f185602bc02b95d1030a01a4608806118421044a7c83211849012e016800f0a7214ac6168c25030a02c2024c055184e534c0314033801e00b401986bf185900ce007802d0b6600d403b8c2f0066309c2b48c2b0c861c1c2c580490a661eec6124049a3a600f4048850c806700b402b83b90ef215fc0c8402d8092003c0378c28801f003c02483cb0261003e03b803302ee00b400782dd016500b601982dd01b9003e025800f03ba048c9ae87bb0066071c1c480810192013c321802c801f156404286c30066022429c82dd0e2a23640bb8841001d02262ac8539068200cc04482dd019102262ac80850d8600cc1e5817705ba005408083cd0112234446380550426049432d80e2811300cc32181dd0ab2021436187a908fe1c4402786e90f7648ac9d9830922c9021603b83cb02bd012e025804900660b74055805707320214050408185ba00ce0198077188100ce02b8081182a059401980f4810302240248c3f18760d04040855900f200fc09a8533186d022607a8057000602163d9806106aa024c33e810c8103030c0248b0302ee30ea031c0bd009230743db952f01562eda024c5b30005007616b82dd000d005e0d5812f02b500060018001002e00743dd80190c8e19640558049295e41bc8038c592395012626880190cb202acb1b84ad2772041200bc659002e00e4074401d802e00640ee80490f66350400e95d100c649c42458aa680c7403c23280c48093005c02486470cb2006482a8017047a008a00bc0030102018c00180170b89020601b85390a662dec1218b7c80c7045400384a9006e1c1c3238659238212b4480806323510086383802080fb01a40ba40778d0a0052010c649004100ee0c680428023004401d8b1505ae049a01dc2db05b200ea03ac28d0045014631685c900a1018e6438056806b0d8457f402d8a665472011c00300c600640158023005a01dc035803508ca1fba035c07507b601ac19b854c80ef00ac00c806300ea162c7534075804600b400a83db007e07743ea809f0cb207dc08181231cb20c72011c497004658dc9f095a103ed008e24b96372216008c1ed801500d65684039c685037901ae81a8161049241ec118801504ea0a840188dbd21fd008e1ed800127c258dc60780231d52442a031c02b003201ac044800307b644243218063006d01ae0449109206a08fc0038063849a000c25695ed12850126118803d0091018632686f50e4d017e0aa805e80ab0e0c03e40138236004a029c08100ad00de00082ee8057184c001845f0695004e00981ae804700040c54021816e001a00ac147030e00dc0108045114e14c4905821d04360064043802b034e00541ed81db15660aec22c94391271005601181870042051c298821b114e482c0438019043a011401b86a5002a0c6418d8e6b017207440bb87b901f900560118021006e061c0a385310436229c90580870d4a000c00c88a702ee077400a8265076e0d72011c1870042051c298821d114e482c02280370d4a02ac03983d70152008c0b580770c861bbc02986bd03761b8c1338253002a23e40774053808a061c1eb8021006e006401581470a62086c453920b010e01ac129845f017d011623e8002806f02ac011803707b64fbc6c08045044a069404d853b032501160a38187049214c201bc03704821fac2224037832e11140a382fb056500ae0c380ab00fe539402c806d006e00ac04d81b703ba035495484910116053a01bc5c7000500ae055802302d601dc321912123820d0429c85330a762f64101824317b900962568002803f05dc0014017841e09a2001c045004a000c330866f00de4efc304865504920d3a001c025008a005c00193bf02d1000e0018025008a4efc00b8c4501aa0082001c017004a011401b807f2bda01bc3dc8003003e1844055816b013626d2001c07f0906028c001802a803f1a1ca318bb0802f007c012846708c603b400b401f802e00940c381ff08da11a403a40178156005c233846d03fd005e012801f008a24849df8053002e153c0d5801c80a70094010c06f0889007e012809b004602a4022801f030e01fc10c822502c60694222864306be14ec0e48bcf03521a345db401f804a026c02293bf030e051c03f801f057607fc1f684550c2611a405289f901e6008402982a1000606cc0a6851d00322302029c0252a66061a00fc01f130e043a022c053008a0094135933b01b202ac0d6805501360aec0064053804a02ac04d803700fe014c33c867f008a01cc0308055057601bc4da816a80c301640558023028e0fec6ff81710f6205ac077819910b101560128147003e043c175844480a700940a38106808b00dc3d6804500fe19fc33c819d00c205ba022c037004a065406d8147031d00de01281868067) (q (ReplayFast.packedGroup 4 0x12026c0190099008e01a803f084e008a02ac42300a900ce1508032800f001c0724031800e03aa007c031001d01a615080bc80c7001c03d40618536003a02fc2a1020101760f2800e80b30a840af4057800e038202ac00711910136003804c80a71a94007404fa71e003a025c2a106510126150854c808f0a840964043855e003a020c007206d00e60039034806b001c81e402f800e41ba016c00720a1008600390468037001c017400b804200da003c02b002a006c02e801b000e341c13a81230286050403e824907c6020c14d835b0006002c02280d90c12263c1808043012a0cdc18e80730652010418f909a8037001c01c801b00e20164029401b800e341c13a8123028605040fa807d00fe0f8c33e8083053e000c0228683061e010c01a802708c607fa003c02b002a01dc0fa800706360c4c35a8045008e57f2003c00303ba566c13a801b008a011c021802d000e00049ae807505ba0562016c00304ea566c0228047008600b4233806d017e0774149844f02721032023cd4b0005010e00d8edd0076008a016c1f5005a000c3ed81ff0f76023a01ad3690b122662008c00701ee017c00881a306be03e2016c04500ba00f4596800300ee00b46a58ea8806705dc03b800f007a125c06f963703ee0c6c7cb84df002a04b4080815f037a) (ReplayFast.packedGroup 3 0x36015804c800f000c0a0804506ee0c041d7839707460cd4003806100f9001e034804700b2017c025872f0f321bbc01488df0f7e048c0244005800a18e49b480650006047c180839700ce48ac11381131345001602280d900fd000e1008045000a00f400380032a0a014402b40038b36001c002831b008a19cc006800320b20a4c0198042800f01140028091000a00f400380450ce601bc284800f0092013c15d803b007200fc20c8040801f001401e850900de001c024800e800b001401180250c2e0d2c00140258062015401784250059008e015807f009a0094af640058056001c2cd80450046018c02380530a12))) (q (ReplayFast.packedGroup 2 0xc0228005024607da002c045000e2cb401e80050006047c339831501f604f402b806f0c12118c02e80270a060122003c003023e001c9ad824d0612013403295ed00ce005c0434007800a000c00680070012109c00d400d8042001e0068141008a016c031818900260f8c68380cb0f290016003800505ca) (q (ReplayFast.packedGroup 1 0x341c00f8001006e0f3400e83450012056405383b1072e04cc00880792bf9001e0018d070015001600c8003008a19646838063006d000e03b8201000e) (ReplayFast.packedGroup 0 0x5400c8045000619640038005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34025 : (runProg 6 (evenMask 217) (s34025,get4 s34025 0) p34025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h76 h88 h90 h92 h100 h102 h105 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z7159 u105 105),(R u1 Z3 1)⟩,⟨(R u90 Z901 90),(R Z4662 u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u36 Z1772 36),Z5411,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7346,(R u65 Z227 65)⟩,⟨Z1084,Z4807,Z1084,Z1084⟩,⟨Z2007,(R Z5735 u120 120),Z2007,Z2007⟩,⟨(R u118 Z2797 118),Z6560,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z455 u105 105),Z3986,(R Z7645 u92 92),(R Z455 u105 105)⟩,⟨(R u90 Z1320 90),Z5095,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2182,Z6043,Z2182,Z2182⟩,⟨(R u127 Z3062 127),(R Z6680 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,(R Z4304 u120 120),(R Z7748 u105 105),Z714⟩,⟨Z1509,Z5264,Z1509,Z1509⟩,⟨Z2380,Z6192,Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z7031,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7194,(R u65 Z27 65)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨(R u36 Z1826 36),Z5456,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2598 49),(R Z6458 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R (R Z7429 u92 92) u108 108),(R Z273 u38 38)⟩,⟨Z1129,Z4853,Z1129,Z1129⟩,⟨Z2039,(R Z5820 u120 120),Z2039,Z2039⟩,⟨(R u24 Z2866 24),Z6588,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u76 Z500 76),Z4036,(R Z7670 u92 92),(R u76 Z500 76)⟩,⟨Z1344,Z5172,Z1344,Z1344⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6078 u105 105),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨(R Z3119 u92 92),(R Z6896 u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z734 15),Z4364,Z7781,(R u15 Z734 15)⟩,⟨Z1536,(R Z5300 u120 120),Z1536,Z1536⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z7071,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7238,(R u65 Z67 65)⟩,⟨Z985,Z4761,Z985,Z985⟩,⟨(R u102 Z1901 102),(R Z5507 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u36 Z2661 36),Z6504,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7568 u92 92),(R u15 Z318 15)⟩,⟨(R u24 Z1188 24),Z4890,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2093,Z5841,Z2093,Z2093⟩,⟨Z2976,Z6620,Z2976,Z2976⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4184,Z7698,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1401,Z5192,Z1401,Z1401⟩,⟨Z2301,Z6120,Z2301,Z2301⟩,⟨(R u127 Z3164 127),Z6937,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4500,(R Z7824 u108 108),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5325,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u108 108),Z6267,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3323,(R Z7115 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R Z7267 u108 108),(R u65 Z128 65)⟩,⟨Z1058,Z4783,Z1058,Z1058⟩,⟨(R u102 Z1963 102),Z5656,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2713 49),Z6539,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3874,Z7604,(R u68 Z380 68)⟩,⟨(R u24 Z1204 24),(R Z5070 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2144,Z5858,Z2144,Z2144⟩,⟨(R u90 Z3009 90),Z6651,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z669,(R Z4243 u120 120),(R Z7723 u108 108),Z669⟩,⟨Z1478,Z5215,Z1478,Z1478⟩,⟨Z2351,(R Z6148 u105 105),Z2351,Z2351⟩,⟨(R u118 Z3220 118),(R Z6986 u105 105),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z793 79),Z4552,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5371,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6311,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R Z7166 u108 108),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),Z4672,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1791,(R Z5415 u120 120),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6422,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3724,(R Z7356 u105 105),(R u65 Z238 65)⟩,⟨Z1093,Z4811,Z1093,Z1093⟩,⟨Z2016,Z5739,Z2016,Z2016⟩,⟨Z2806,Z6571,Z2806,Z2806⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3998,(R Z7649 u92 92),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1324 90),Z5134,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2186 u105 105) u108 108),(R Z6055 u92 92),(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,⟨Z3085,Z6690,Z3085,Z3085⟩⟩,⟨⟨Z718,Z4312,(R (R Z7754 u105 105) u108 108),Z718⟩,⟨Z1516,Z5285,Z1516,Z1516⟩,⟨Z2384,Z6198,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7043,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7201,(R u65 Z34 65)⟩,⟨Z965,Z4716,Z965,Z965⟩,⟨(R u36 Z1835 36),Z5460,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2621 113),(R Z6467 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3765,(R Z7439 u108 108),(R u102 Z286 102)⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨(R u36 Z2049 36),(R Z5825 u120 120),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R (R Z7677 u92 92) u105 105),(R u15 Z524 15)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2243,Z6087,Z2243,Z2243⟩,⟨(R (R Z3123 u92 92) u108 108),Z6906,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4440,(R Z7788 u108 108),(R u79 Z743 79)⟩,⟨Z1540,(R Z5304 u120 120),Z1540,Z1540⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6230,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7097,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7245,Z88⟩,⟨(R u68 Z1006 68),Z4768,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1923,Z5601,Z1923,Z1923⟩,⟨(R u36 Z2667 36),(R Z6512 u105 105),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7581,(R u79 Z334 79)⟩,⟨(R u24 Z1192 24),(R Z4898 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2105,Z5846,Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z6632 u105 105),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4194,Z7705,(R u15 Z621 15)⟩,⟨(R Z1416 u26 26),Z5197,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2313,Z6128,Z2313,Z2313⟩,⟨Z3177,Z6945,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),Z4522,(R (R Z7833 u105 105) u108 108),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5349 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6276 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3680,Z7277,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1069,Z4788,Z1069,Z1069⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5681,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6544,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3878,(R Z7622 u105 105),(R Z403 u88 88)⟩,⟨(R Z1259 u26 26),Z5076,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2148,Z5864,Z2148,Z2148⟩,⟨Z3018,(R (R Z6656 u105 105) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z690,Z4256,Z7729,Z690⟩,⟨Z1492,Z5221,Z1492,Z1492⟩,⟨Z2358,Z6154,Z2358,Z2358⟩,⟨Z3226,Z6994,Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4634,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5394 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6320,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7140 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7178,(R u65 Z19 65)⟩,⟨Z938,(R Z4682 u120 120),Z938,Z938⟩,⟨(R Z1814 u100 100),Z5432,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6431 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z249,Z3741,Z7380,Z249⟩,⟨Z1110,Z4834,Z1110,Z1110⟩,⟨Z2027,Z5748,Z2027,Z2027⟩,⟨(R u63 Z2823 63),Z6576,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4006,(R (R Z7655 u92 92) u108 108),(R u76 Z486 76)⟩,⟨(R u90 Z1334 90),Z5143,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2191,Z6063,Z2191,Z2191⟩,⟨Z3092,Z6700,Z3092,Z3092⟩⟩,⟨⟨Z722,Z4328,(R Z7760 u108 108),Z722⟩,⟨Z1528,(R Z5289 u120 120),Z1528,Z1528⟩,⟨(R u102 Z2388 102),Z6204,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3260 127),Z7052,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7226,(R u1 Z43 1)⟩,⟨Z970,(R Z4726 u120 120),Z970,Z970⟩,⟨Z1891,(R Z5485 u120 120),Z1891,Z1891⟩,⟨(R u113 Z2632 113),(R Z6480 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3774,Z7454,(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),Z4879,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2065,Z5830,Z2065,Z2065⟩,⟨(R u113 Z2940 113),(R Z6608 u105 105),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,(R Z7684 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,Z5182,Z1381,Z1381⟩,⟨Z2248,Z6098,Z2248,Z2248⟩,⟨(R u63 Z3136 63),(R Z6912 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4458 u120 120),Z7799,(R u79 Z747 79)⟩,⟨(R u90 Z1544 90),(R Z5310 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6246 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7107 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R Z7252 u108 108),(R u1 Z103 1)⟩,⟨Z1025,Z4773,Z1025,Z1025⟩,⟨(R u102 Z1954 102),Z5634,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6520,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,Z7587,(R u79 Z343 79)⟩,⟨(R u24 Z1196 24),(R Z4902 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,(R Z5850 u120 120),Z2136,Z2136⟩,⟨(R u90 Z2998 90),(R Z6636 u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4210,(R Z7712 u105 105),(R u79 Z646 79)⟩,⟨Z1452,Z5203,Z1452,Z1452⟩,⟨Z2331,Z6135,Z2331,Z2331⟩,⟨(R Z3201 u54 54),(R Z6971 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4532,(R Z7839 u105 105),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u24 Z1624 24),(R Z5360 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2515 49),Z6282,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3686,(R Z7286 u108 108),(R (R u68 Z190 68) u100 100)⟩,⟨Z1074,Z4795,Z1074,Z1074⟩,⟨(R u102 Z1972 102),(R Z5706 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2739 113),(R Z6549 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,Z7629,(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),Z5082,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2152,(R Z5870 u120 120),Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R Z6670 u105 105),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4272,(R Z7736 u108 108),Z695⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,⟨Z2367,Z6166,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7006,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4648,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1727 36),Z5401,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2536 113),(R Z6328 u105 105),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7147 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7190 u92 92),(R u65 Z23 65)⟩,⟨Z948,Z4694,Z948,Z948⟩,⟨(R u36 Z1820 36),Z5443,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2576 113),(R Z6450 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z7389 u108 108),(R Z269 u38 38)⟩,⟨(R u118 Z1120 118),(R Z4846 u120 120),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u36 Z2035 36),Z5752,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2849 127),(R Z6583 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4024,(R (R Z7662 u92 92) u108 108),(R u76 Z496 76)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5147,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2203,Z6070,Z2203,Z2203⟩,⟨Z3097,(R Z6889 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z728 15),Z4352,(R Z7771 u108 108),(R u15 Z728 15)⟩,⟨(R u90 Z1532 90),(R Z5295 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2392 102),(R Z6210 u105 105),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3265 63),(R Z7062 u105 105),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3614,(R Z7231 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z975 24),Z4752,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1896 u38 38),(R Z5500 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2636 113),Z6495,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R (R Z7474 u105 105) u108 108),(R u15 Z305 15)⟩,⟨(R u24 Z1184 24),(R Z4886 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2086,(R Z5835 u120 120),Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6615,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R Z7692 u108 108),(R u79 Z551 79)⟩,⟨(R Z1390 u92 92),Z5186,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2256 36),Z6104,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3153 127),(R Z6927 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4484,(R Z7811 u108 108),(R u79 Z751 79)⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨Z2477,Z6256,Z2477,Z2477⟩,⟨(R Z3316 u120 120),(R Z7111 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3656,Z7258,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1051,Z4779,Z1051,Z1051⟩,⟨(R u102 Z1959 102),Z5638,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6534,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z353,Z3864,(R Z7592 u108 108),Z353⟩,⟨(R u24 Z1200 24),Z5062,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2140,(R Z5854 u120 120),Z2140,Z2140⟩,⟨(R u90 Z3004 90),Z6642,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4232,Z7717,(R u79 Z657 79)⟩,⟨Z1469,Z5207,Z1469,Z1469⟩,⟨Z2345,Z6142,Z2345,Z2345⟩,⟨(R u118 Z3212 118),(R Z6978 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4542 u120 120),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1656 u88 88),Z5367,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6302 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7130,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3701,(R Z7332 u92 92),(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),Z4800,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1999,Z5730,Z1999,Z1999⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6555,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R Z7639 u92 92),(R u65 Z437 65)⟩,⟨Z1274,Z5086,Z1274,Z1274⟩,⟨Z2156,Z6035,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6675 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,Z4296,Z7741,Z703⟩,⟨Z1502,Z5260,Z1502,Z1502⟩,⟨Z2375,Z6184,Z2375,Z2375⟩,⟨(R u127 Z3248 127),(R Z7026 u105 105),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4657,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1762 u100 100),Z5406,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2540 113),Z6346,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7154,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7162 u105 105),(R u1 Z4 1)⟩,⟨(R u90 Z904 90),(R Z4663 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1773 36),(R Z5412 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2549 49),Z6411,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7348 u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z4808,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2009,Z5736,Z2009,Z2009⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6566,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨Z459,Z3988,(R (R Z7646 u92 92) u105 105),Z459⟩,⟨(R u90 Z1321 90),(R Z5099 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2183 u105 105) u108 108),Z6050,(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6686 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,Z4306,(R Z7749 u108 108),Z715⟩,⟨Z1510,(R Z5265 u120 120),Z1510,Z1510⟩,⟨Z2381,Z6194,Z2381,Z2381⟩,⟨(R u127 Z3253 127),Z7040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7195,(R u65 Z28 65)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R u36 Z1829 36),Z5457,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2606 49),(R Z6459 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3762,Z7434,(R u102 Z277 102)⟩,⟨(R u24 Z1130 24),Z4854,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2040,Z5821,Z2040,Z2040⟩,⟨(R u24 Z2878 24),Z6590,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4038 u120 120),(R Z7672 u92 92),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1351,Z5173,Z1351,Z1351⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z6082 u108 108),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6900,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4368,(R (R Z7782 u105 105) u108 108),(R u15 Z735 15)⟩,⟨(R u90 Z1537 90),Z5301,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6219,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z7081,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7239,(R u65 Z69 65)⟩,⟨(R u24 Z988 24),Z4764,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1906 102),Z5587,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u36 Z2664 36),Z6506,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R (R Z7573 u92 92) u108 108),(R u15 Z320 15)⟩,⟨(R u24 Z1189 24),(R Z4891 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2095,Z5843,Z2095,Z2095⟩,⟨Z2977,Z6627,Z2977,Z2977⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4188,(R Z7699 u105 105),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1403,Z5193,Z1403,Z1403⟩,⟨Z2303,(R Z6122 u92 92),Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6939,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4502 u120 120),(R Z7826 u108 108),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5326,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2503 u108 108),(R Z6270 u105 105),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,(R Z7117 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R Z7273 u108 108),(R u65 Z129 65)⟩,⟨Z1059,Z4784,Z1059,Z1059⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5659,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u68 Z386 68),Z3875,Z7611,(R u68 Z386 68)⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R u90 Z3010 90),Z6652,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z671,(R Z4244 u120 120),(R Z7724 u108 108),Z671⟩,⟨Z1481,Z5218,Z1481,Z1481⟩,⟨Z2352,(R Z6150 u108 108),Z2352,Z2352⟩,⟨(R u118 Z3221 118),(R Z6987 u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z794 79),Z4624,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5372,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6312,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7137,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7169,(R u1 Z9 1)⟩,⟨Z913,Z4676,Z913,Z913⟩,⟨Z1808,(R Z5416 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6423,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7357 u108 108),(R u65 Z239 65)⟩,⟨Z1107,Z4812,Z1107,Z1107⟩,⟨Z2022,(R Z5740 u120 120),Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4000,(R Z7651 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1331 90),(R Z5135 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2187 u105 105),Z6058,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3086,Z6691,Z3086,Z3086⟩⟩,⟨⟨Z719,Z4320,(R Z7755 u105 105),Z719⟩,⟨Z1520,Z5286,Z1520,Z1520⟩,⟨(R u102 Z2385 102),Z6199,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3257 127),Z7044,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3587,Z7217,(R u1 Z40 1)⟩,⟨Z966,Z4720,Z966,Z966⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z5461 u120 120),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2622 113),(R (R Z6470 u92 92) u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z287,Z3767,Z7441,Z287⟩,⟨Z1168,Z4858,Z1168,Z1168⟩,⟨Z2050,Z5826,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6602,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z529 15),Z4124,(R (R Z7678 u92 92) u108 108),(R u15 Z529 15)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨(R u36 Z2244 36),Z6088,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3124,Z6907,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4444,(R Z7790 u108 108),(R u79 Z744 79)⟩,⟨Z1541,(R Z5307 u120 120),Z1541,Z1541⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6231,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7098,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7248,(R u1 Z100 1)⟩,⟨(R u68 Z1012 68),Z4769,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1951 102),(R Z5605 u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2669,(R Z6514 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z335 79),Z3849,(R Z7582 u105 105),(R u79 Z335 79)⟩,⟨(R u24 Z1193 24),Z4899,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2107,(R Z5847 u120 120),Z2107,Z2107⟩,⟨Z2992,(R Z6633 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z622 15),Z4196,(R Z7706 u105 105),(R u15 Z622 15)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5200,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2315,Z6130,Z2315,Z2315⟩,⟨Z3196,Z6961,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),Z4524,(R (R Z7834 u105 105) u108 108),(R u15 Z766 15)⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6278,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3682,(R (R Z7278 u105 105) u108 108),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1070,Z4791,Z1070,Z1070⟩,⟨(R u102 Z1968 102),(R Z5690 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6546 u105 105),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z406,Z3879,(R Z7623 u108 108),Z406⟩,⟨(R Z1260 u26 26),Z5077,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2149,Z5865,Z2149,Z2149⟩,⟨(R u63 Z3019 63),(R Z6660 u105 105),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z691,Z4264,Z7731,Z691⟩,⟨Z1493,Z5240,Z1493,Z1493⟩,⟨Z2360,Z6155,Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R Z6996 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4636,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6322,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,Z7141,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7181,(R u65 Z20 65)⟩,⟨Z939,(R Z4684 u120 120),Z939,Z939⟩,⟨(R Z1815 u100 100),Z5436,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6432 u108 108),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z258,Z3742,(R (R Z7383 u105 105) u108 108),Z258⟩,⟨(R u118 Z1111 118),(R Z4835 u120 120),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2028,Z5749,Z2028,Z2028⟩,⟨(R u63 Z2826 63),(R Z6578 u105 105),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4008,(R Z7657 u92 92),(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5144,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2192,Z6064,Z2192,Z2192⟩,⟨Z3094,Z6706,Z3094,Z3094⟩⟩,⟨⟨Z723,Z4340,(R Z7762 u108 108),Z723⟩,⟨Z1529,Z5291,Z1529,Z1529⟩,⟨(R u102 Z2389 102),Z6206,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3261 127),(R Z7056 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7227 u92 92),(R u1 Z44 1)⟩,⟨(R u24 Z971 24),(R Z4728 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1892 u38 38),(R Z5491 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6482 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3793,(R Z7456 u108 108),(R u102 Z293 102)⟩,⟨(R Z1180 u88 88),(R Z4880 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2071 102),Z5831,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2943 113),(R Z6610 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4148,Z7688,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,Z5183,Z1382,Z1382⟩,⟨(R u36 Z2250 36),Z6099,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3140 63),Z6914,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4460 u120 120),(R (R Z7803 u105 105) u108 108),(R u79 Z748 79)⟩,⟨(R u90 Z1545 90),(R Z5311 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z6250,Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z7108 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7253,(R u1 Z104 1)⟩,⟨Z1027,Z4776,Z1027,Z1027⟩,⟨(R u102 Z1955 102),(R Z5635 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2695 u120 120),Z6522,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,Z7588,(R u79 Z344 79)⟩,⟨(R u24 Z1197 24),Z5057,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2137,(R Z5851 u120 120),Z2137,Z2137⟩,⟨(R u90 Z3001 90),Z6638,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4212,(R Z7713 u108 108),(R u79 Z647 79)⟩,⟨Z1453,Z5204,Z1453,Z1453⟩,⟨(R Z2342 u105 105),Z6136,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R Z3203 u54 54),(R Z6973 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z786 79),Z4536,(R Z7843 u108 108),(R u79 Z786 79)⟩,⟨Z1629,Z5361,Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7125,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z194,Z3688,Z7291,Z194⟩,⟨Z1075,(R Z4796 u120 120),Z1075,Z1075⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z6550 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3883,Z7631,(R u1 Z423 1)⟩,⟨(R u90 Z1267 90),Z5083,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z6671 u105 105),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,Z4284,Z7737,Z696⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨(R Z2369 u38 38),Z6170,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7017 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4652,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1737 u38 38),Z5403,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2537 113),(R Z6330 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7151,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7191,(R u65 Z24 65)⟩,⟨Z949,Z4696,Z949,Z949⟩,⟨(R u36 Z1821 36),Z5447,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2577 113),(R Z6454 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z7391 u108 108),(R Z270 u38 38)⟩,⟨(R u118 Z1121 118),Z4848,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u36 Z2036 36),Z5817,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2850 127),(R Z6584 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4028,(R (R Z7667 u92 92) u105 105),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5166,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2210,Z6071,Z2210,Z2210⟩,⟨Z3099,Z6890,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z730 15),Z4356,Z7775,(R u15 Z730 15)⟩,⟨(R u90 Z1533 90),Z5296,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2393,(R Z6212 u105 105),Z2393,Z2393⟩,⟨(R u63 Z3266 63),(R Z7063 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3615,(R (R Z7233 u92 92) u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z977 24),Z4753,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1897,(R Z5503 u120 120),Z1897,Z1897⟩,⟨Z2645,Z6496,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R Z7479 u108 108),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),Z4887,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2087,Z5838,Z2087,Z2087⟩,⟨(R Z2961 u105 105),Z6616,(R Z2961 u105 105),(R Z2961 u105 105)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,Z7694,(R u79 Z555 79)⟩,⟨(R Z1392 u92 92),(R Z5187 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2259 36),Z6106,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3154 127),(R Z6934 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4488,(R (R Z7818 u105 105) u108 108),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5320,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,Z6259,Z2478,Z2478⟩,⟨Z3317,(R (R Z7112 u92 92) u105 105),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3658,(R Z7260 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1052,Z4780,Z1052,Z1052⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5639,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6535,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z3866,Z7596,(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),Z5066,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2141,Z5855,Z2141,Z2141⟩,⟨Z3005,Z6643,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),Z4236,(R (R Z7718 u105 105) u108 108),(R u79 Z658 79)⟩,⟨Z1470,Z5210,Z1470,Z1470⟩,⟨(R Z2347 u105 105),Z6143,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u118 Z3214 118),Z6982,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4544 u120 120),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5368,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2525 113),Z6306,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7131 u105 105),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3703,(R Z7333 u92 92),(R u65 Z221 65)⟩,⟨(R u24 Z1079 24),Z4801,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2001,Z5732,Z2001,Z2001⟩,⟨(R u118 Z2788 118),Z6556,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3930,(R Z7640 u92 92),(R u65 Z440 65)⟩,⟨Z1280,Z5087,Z1280,Z1280⟩,⟨Z2179,Z6038,Z2179,Z2179⟩,⟨(R u127 Z3056 127),(R Z6676 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,Z4298,(R Z7742 u105 105),Z704⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨(R u102 Z2376 102),(R Z6186 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),(R Z7027 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z887,Z4658,Z887,Z887⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨Z2541,(R Z6402 u92 92),Z2541,Z2541⟩,⟨Z3496,Z7155,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7163 u108 108),(R u1 Z5 1)⟩,⟨(R u90 Z905 90),(R Z4664 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1774 36),Z5413,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2550 49),Z6412,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,Z7350,(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),Z4809,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2010,Z5737,Z2010,Z2010⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6567,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨Z466,Z3990,(R (R Z7647 u92 92) u108 108),Z466⟩,⟨(R u90 Z1322 90),Z5126,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2184 u105 105) u108 108),Z6051,(R (R Z2184 u105 105) u108 108),(R (R Z2184 u105 105) u108 108)⟩,⟨Z3068,(R Z6687 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z716,Z4308,Z7751,Z716⟩,⟨Z1514,Z5266,Z1514,Z1514⟩,⟨(R u102 Z2382 102),Z6195,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3254 127),(R Z7041 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R Z7197 u108 108),(R u65 Z30 65)⟩,⟨Z962,(R Z4710 u120 120),Z962,Z962⟩,⟨(R u36 Z1830 36),Z5458,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2608 49),(R Z6463 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z281,Z3763,Z7435,Z281⟩,⟨(R u24 Z1133 24),Z4855,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u36 Z2047 36),Z5823,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2880 u54 54),Z6591,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4040 u120 120),(R (R (R Z7673 u92 92) u105 105) u108 108),(R u90 Z504 90)⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6083 u108 108),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6902,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R Z7784 u105 105),(R u15 Z741 15)⟩,⟨(R u90 Z1538 90),Z5302,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6220,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7095 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7241,(R u65 Z70 65)⟩,⟨(R u68 Z999 68),(R Z4765 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1911,Z5591,Z1911,Z1911⟩,⟨Z2665,Z6507,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R Z7577 u92 92),(R u79 Z328 79)⟩,⟨(R u24 Z1190 24),Z4894,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2096,(R Z5844 u120 120),Z2096,Z2096⟩,⟨(R Z2989 u26 26),(R Z6630 u105 105),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4190,(R Z7700 u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1412,Z5195,Z1412,Z1412⟩,⟨Z2304,(R Z6124 u92 92),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6941 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4504 u120 120),Z7829,(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5341,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2504,(R Z6274 u108 108),Z2504,Z2504⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7274,(R u65 Z130 65)⟩,⟨Z1063,Z4786,Z1063,Z1063⟩,⟨(R u102 Z1965 102),(R Z5660 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2719 49),Z6542,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3876,Z7617,(R u68 Z390 68)⟩,⟨(R Z1256 u26 26),Z5073,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2146,Z5862,Z2146,Z2146⟩,⟨(R u90 Z3011 90),(R (R Z6654 u105 105) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z688,Z4248,(R Z7726 u108 108),Z688⟩,⟨Z1490,(R Z5219 u120 120),Z1490,Z1490⟩,⟨Z2354,(R Z6151 u108 108),Z2354,Z2354⟩,⟨Z3222,Z6989,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5392,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6314,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z7138,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7171,(R u1 Z12 1)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨(R Z1812 u100 100),Z5417,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6424,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z244,Z3735,Z7359,Z244⟩,⟨Z1108,Z4827,Z1108,Z1108⟩,⟨Z2024,Z5741,Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z6574,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4002,(R Z7652 u92 92),(R Z484 u26 26)⟩,⟨(R u90 Z1332 90),Z5136,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2188 u108 108),Z6059,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3087,Z6692,Z3087,Z3087⟩⟩,⟨⟨Z720,Z4324,(R Z7758 u105 105),Z720⟩,⟨(R Z1526 u26 26),Z5287,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2386,Z6202,Z2386,Z2386⟩,⟨(R u127 Z3258 127),Z7046,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7218,(R u1 Z41 1)⟩,⟨Z967,(R Z4722 u120 120),Z967,Z967⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R (R Z6474 u92 92) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3771,Z7446,(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z4876,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2058 102),Z5827,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2926 49),Z6603,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4128,(R (R Z7679 u92 92) u108 108),(R u15 Z531 15)⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨Z2245,Z6090,Z2245,Z2245⟩,⟨(R u63 Z3127 63),Z6908,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4448,Z7791,(R u79 Z745 79)⟩,⟨Z1542,Z5308,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6234,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7101 u105 105),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7250,(R u1 Z101 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4771,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u102 Z1952 102),Z5606,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2682,(R Z6516 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z7583 u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1194 24),Z4900,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2108,Z5848,Z2108,Z2108⟩,⟨Z2994,(R Z6634 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z634 15),Z4202,(R Z7707 u108 108),(R u15 Z634 15)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5201,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2318,Z6131,Z2318,Z2318⟩,⟨(R Z3198 u54 54),Z6962,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z767 15),Z4528,(R (R Z7836 u105 105) u108 108),(R u15 Z767 15)⟩,⟨(R u24 Z1617 24),Z5352,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2511 49),Z6279,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7122 u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3683,(R Z7283 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1071,Z4792,Z1071,Z1071⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5693,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6547 u105 105),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R Z7624 u108 108),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),Z5080,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2150,(R Z5867 u120 120),Z2150,Z2150⟩,⟨(R u63 Z3024 63),(R Z6663 u105 105),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,Z4268,Z7734,Z692⟩,⟨Z1494,Z5241,Z1494,Z1494⟩,⟨Z2361,Z6156,Z2361,Z2361⟩,⟨(R u63 Z3234 63),Z6998,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4638 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1712,Z5399,Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z6323,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7183 u108 108),(R u65 Z21 65)⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨Z1817,(R Z5440 u120 120),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6436,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z261,Z3745,(R Z7387 u105 105),Z261⟩,⟨(R u118 Z1112 118),Z4836,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2029,(R Z5750 u120 120),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6580 u105 105),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4018,(R Z7659 u92 92),(R u76 Z489 76)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5145 u120 120),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2193,Z6066,Z2193,Z2193⟩,⟨Z3095,Z6707,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z726 15),Z4344,Z7765,(R u15 Z726 15)⟩,⟨Z1530,Z5292,Z1530,Z1530⟩,⟨Z2390,Z6207,Z2390,Z2390⟩,⟨(R u127 Z3263 127),Z7057,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R Z7228 u92 92),(R u1 Z45 1)⟩,⟨Z972,Z4732,Z972,Z972⟩,⟨(R Z1893 u38 38),Z5495,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6490 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z294,Z3794,Z7470,Z294⟩,⟨Z1181,Z4881,Z1181,Z1181⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5832 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2947 113),(R Z6611 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4160,Z7690,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1388 u92 92),(R Z5184 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2253 36),Z6102,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3151 127),Z6916,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4468,(R Z7808 u108 108),(R u79 Z749 79)⟩,⟨Z1546,Z5314,Z1546,Z1546⟩,⟨Z2475,Z6254,Z2475,Z2475⟩,⟨(R u127 Z3297 127),(R Z7109 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3652,Z7254,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1046,Z4777,Z1046,Z1046⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5636,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6530,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,Z7590,(R u79 Z346 79)⟩,⟨(R u24 Z1198 24),Z5058,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2138,Z5852,Z2138,Z2138⟩,⟨Z3002,Z6639,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z648 79),Z4224,Z7714,(R u79 Z648 79)⟩,⟨Z1464,(R Z5205 u120 120),Z1464,Z1464⟩,⟨(R Z2343 u105 105),Z6139,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u118 Z3208 118),(R Z6975 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z787 79),Z4538,(R Z7845 u108 108),(R u79 Z787 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5365,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2520 49),Z6298,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3412,Z7127,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3697,(R Z7302 u108 108),(R u1 Z200 1)⟩,⟨Z1076,Z4797,Z1076,Z1076⟩,⟨Z1978,Z5725,Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z6551 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R Z7636 u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),Z5084,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6672 u105 105),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,Z4288,Z7738,Z697⟩,⟨Z1499,(R Z5255 u120 120),Z1499,Z1499⟩,⟨(R Z2370 u38 38),Z6174,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3242 63),Z7018,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z864,Z4654,Z864,Z864⟩,⟨(R u102 Z1755 102),Z5404,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2538 113),Z6336,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7152 u105 105),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,Z7192,(R u65 Z25 65)⟩,⟨Z950,(R Z4698 u120 120),Z950,Z950⟩,⟨(R u36 Z1823 36),Z5450,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2594,(R Z6455 u92 92),Z2594,Z2594⟩⟩,⟨⟨(R Z271 u38 38),Z3759,(R Z7418 u108 108),(R Z271 u38 38)⟩,⟨(R u118 Z1122 118),Z4851,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u36 Z2037 36),Z5818,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2852 127),Z6586,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4032,(R (R Z7668 u92 92) u108 108),(R u76 Z498 76)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3108,Z6892,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z731 15),(R Z4358 u120 120),(R Z7777 u108 108),(R u15 Z731 15)⟩,⟨Z1534,Z5297,Z1534,Z1534⟩,⟨(R u102 Z2394 102),(R Z6214 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),Z7067,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3616,(R Z7235 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z981 24),Z4756,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1899 102),Z5505,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2647,Z6502,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3828,(R Z7480 u108 108),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),Z4888,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2089,Z5839,Z2089,Z2089⟩,⟨Z2965,Z6618,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z4176,Z7696,(R u79 Z556 79)⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6935,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4492,(R Z7822 u105 105),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5323,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,Z6262,Z2479,Z2479⟩,⟨Z3318,(R (R Z7113 u92 92) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7262,(R u65 Z126 65)⟩,⟨Z1053,(R Z4781 u120 120),Z1053,Z1053⟩,⟨(R u102 Z1961 102),Z5648,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2700,Z6536,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z369 24),Z3868,(R Z7599 u105 105),(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),Z5068,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,Z5856,Z2142,Z2142⟩,⟨(R u90 Z3006 90),Z6644,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4240,(R Z7720 u105 105),(R u79 Z659 79)⟩,⟨Z1471,Z5211,Z1471,Z1471⟩,⟨Z2348,Z6144,Z2348,Z2348⟩,⟨(R u118 Z3217 118),Z6983,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4548,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1659,Z5369,Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z6308,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7132 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3706,(R (R Z7338 u92 92) u108 108),(R u65 Z225 65)⟩,⟨Z1081,Z4802,Z1081,Z1081⟩,⟨Z2002,Z5733,Z2002,Z2002⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6558,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R Z7642 u92 92),(R u65 Z446 65)⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨Z2180,Z6039,Z2180,Z2180⟩,⟨(R u127 Z3057 127),(R Z6678 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z705,Z4300,(R Z7743 u108 108),Z705⟩,⟨Z1504,Z5262,Z1504,Z1504⟩,⟨Z2377,(R Z6188 u92 92),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z7028 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4660,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1770 36),(R Z5409 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2543 49),Z6406,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7157,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R Z7164 u108 108),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),Z4668,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1783,Z5414,Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6420,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,Z7355,(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),(R Z4810 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2015,Z5738,Z2015,Z2015⟩,⟨(R (R u118 Z2801 118) u120 120),Z6568,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3992,(R Z7648 u92 92),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1323 90),Z5133,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2185 u105 105) u108 108),(R Z6054 u92 92),(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,⟨Z3071,(R Z6688 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z717,Z4310,Z7753,Z717⟩,⟨Z1515,Z5267,Z1515,Z1515⟩,⟨(R u102 Z2383 102),Z6196,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3255 127),Z7042,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,Z7199,(R u65 Z32 65)⟩,⟨Z964,(R Z4712 u120 120),Z964,Z964⟩,⟨(R u36 Z1832 36),Z5459,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2610 49),(R Z6466 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3764,Z7437,(R u102 Z282 102)⟩,⟨Z1142,(R Z4856 u120 120),Z1142,Z1142⟩,⟨(R u36 Z2048 36),Z5824,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨Z512,Z4046,(R (R Z7675 u92 92) u105 105),Z512⟩,⟨Z1356,(R Z5175 u120 120),Z1356,Z1356⟩,⟨(R Z2240 u108 108),(R Z6084 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6905 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4428,(R Z7787 u108 108),(R u79 Z742 79)⟩,⟨(R u90 Z1539 90),Z5303,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6222,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7096,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7243 u108 108),(R u65 Z71 65)⟩,⟨Z1000,Z4767,Z1000,Z1000⟩,⟨Z1912,Z5597,Z1912,Z1912⟩,⟨(R u36 Z2666 36),Z6508,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7578,(R u79 Z331 79)⟩,⟨(R u24 Z1191 24),(R Z4895 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2104,Z5845,Z2104,Z2104⟩,⟨(R Z2990 u26 26),(R Z6631 u105 105),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z618,Z4192,Z7702,Z618⟩,⟨(R (R Z1415 u12 12) u26 26),Z5196,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2312,Z6126,Z2312,Z2312⟩,⟨Z3175,Z6943,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),Z4512,Z7831,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5345,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2505 u108 108),(R Z6275 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3327,Z7119,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3670,Z7275,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1065,Z4787,Z1065,Z1065⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5661,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R Z2724 u54 54),Z6543,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u68 Z392 68),Z3877,(R (R Z7618 u105 105) u108 108),(R u68 Z392 68)⟩,⟨(R Z1257 u26 26),Z5075,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2147,(R Z5863 u120 120),Z2147,Z2147⟩,⟨Z3012,(R (R Z6655 u105 105) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z689,Z4252,Z7727,Z689⟩,⟨Z1491,Z5220,Z1491,Z1491⟩,⟨Z2355,(R Z6152 u108 108),Z2355,Z2355⟩,⟨(R u118 Z3223 118),Z6992,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5393,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6315,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7139 u105 105),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7176 u92 92),(R u1 Z18 1)⟩,⟨Z922,Z4680,Z922,Z922⟩,⟨(R Z1813 u100 100),Z5431,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2571 113),(R Z6430 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z247,Z3739,Z7361,Z247⟩,⟨(R u118 Z1109 118),Z4831,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2025,(R Z5747 u120 120),Z2025,Z2025⟩,⟨(R u63 Z2820 63),Z6575,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4004,(R Z7653 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1333 90),Z5141,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3091,Z6699,Z3091,Z3091⟩⟩,⟨⟨Z721,Z4326,(R Z7759 u108 108),Z721⟩,⟨(R u90 Z1527 90),Z5288,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2387,Z6203,Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z7048 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7220,(R u1 Z42 1)⟩,⟨Z969,(R Z4724 u120 120),Z969,Z969⟩,⟨Z1885,Z5463,Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R (R Z6476 u92 92) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3773,(R Z7448 u108 108),(R u102 Z289 102)⟩,⟨(R Z1177 u88 88),Z4877,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2060 102),Z5828,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),(R Z6607 u105 105),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4132,(R (R Z7681 u92 92) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1367,Z5179,Z1367,Z1367⟩,⟨(R u36 Z2247 36),Z6091,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3128 63),Z6910,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4456,(R Z7798 u108 108),(R u79 Z746 79)⟩,⟨(R u90 Z1543 90),Z5309,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7106,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R Z7251 u105 105),(R u1 Z102 1)⟩,⟨Z1023,Z4772,Z1023,Z1023⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5607,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2688,Z6518,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z341 79),Z3858,Z7585,(R u79 Z341 79)⟩,⟨(R u24 Z1195 24),(R Z4901 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2109,Z5849,Z2109,Z2109⟩,⟨(R u90 Z2995 90),(R Z6635 u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4204,Z7709,(R u79 Z645 79)⟩,⟨Z1447,Z5202,Z1447,Z1447⟩,⟨Z2319,Z6132,Z2319,Z2319⟩,⟨Z3200,Z6970,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z768 15),Z4530,(R Z7837 u105 105),(R u15 Z768 15)⟩,⟨(R u24 Z1623 24),Z5359,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7123 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3684,(R Z7284 u108 108),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1072,Z4793,Z1072,Z1072⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5694,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6548 u105 105),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R Z7626 u108 108),(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),Z5081,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2151,(R Z5869 u120 120),Z2151,Z2151⟩,⟨(R u63 Z3025 63),(R Z6664 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4270,(R Z7735 u105 105),Z694⟩,⟨Z1495,(R Z5244 u120 120),Z1495,Z1495⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z7004 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4640 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1726 36),(R Z5400 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2535 113),(R Z6326 u105 105),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z7145,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7185,(R u65 Z22 65)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨(R u36 Z1819 36),Z5441,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2575 113),Z6446,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z268,Z3746,(R Z7388 u108 108),Z268⟩,⟨Z1119,Z4838,Z1119,Z1119⟩,⟨Z2030,(R Z5751 u120 120),Z2030,Z2030⟩,⟨(R u127 Z2847 127),(R Z6582 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4020,(R Z7660 u92 92),(R u90 Z491 90)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5146,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2198,Z6067,Z2198,Z2198⟩,⟨Z3096,Z6708,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z727 15),Z4348,(R Z7770 u105 105),(R u15 Z727 15)⟩,⟨(R u90 Z1531 90),Z5294,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2391 102),Z6208,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,(R Z7229 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z974,Z4751,Z974,Z974⟩,⟨(R Z1894 u38 38),(R Z5496 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2635 113),Z6494,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3808,Z7471,Z300⟩,⟨(R u24 Z1183 24),Z4884,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6612 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R Z7691 u105 105),(R u79 Z550 79)⟩,⟨(R Z1389 u92 92),Z5185,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z6103,Z2254,Z2254⟩,⟨(R u127 Z3152 127),Z6921,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4472,(R Z7809 u108 108),(R u79 Z750 79)⟩,⟨Z1550,Z5315,Z1550,Z1550⟩,⟨Z2476,Z6255,Z2476,Z2476⟩,⟨(R u127 Z3300 127),(R Z7110 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3654,Z7256,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1048,Z4778,Z1048,Z1048⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5637,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2697 u100 100),Z6531,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z349,Z3863,(R Z7591 u105 105),Z349⟩,⟨(R u24 Z1199 24),Z5061,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2139,Z5853,Z2139,Z2139⟩,⟨Z3003,Z6640,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z656 79),Z4228,Z7715,(R u79 Z656 79)⟩,⟨Z1465,Z5206,Z1465,Z1465⟩,⟨(R Z2344 u105 105),Z6140,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u118 Z3211 118),(R (R Z6977 u92 92) u108 108),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z788 79),Z4540,(R Z7847 u108 108),(R u79 Z788 79)⟩,⟨(R Z1655 u92 92),Z5366,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2522 49),Z6300,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3415,Z7128,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3699,Z7331,(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),Z4798,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1990,(R Z5729 u120 120),Z1990,Z1990⟩,⟨(R u113 Z2745 113),(R Z6552 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7638 u92 92) u108 108),(R u65 Z434 65)⟩,⟨(R u90 Z1271 90),(R Z5085 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2155,Z6034,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6674 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,Z4292,Z7740,Z702⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨(R Z2372 u38 38),Z6182,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z7022 u105 105) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4656,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1756 102),(R Z5405 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2539 113),Z6338,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,(R Z7153 u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7193,(R u65 Z26 65)⟩,⟨Z952,(R Z4700 u120 120),Z952,Z952⟩,⟨(R u36 Z1824 36),(R Z5451 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2597 49),(R Z6456 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,Z7422,(R Z272 u38 38)⟩,⟨(R Z1123 u88 88),Z4852,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R Z2855 u120 120),Z6587,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4034,(R Z7669 u92 92),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1343,Z5168,Z1343,Z1343⟩,⟨Z2214,Z6075,Z2214,Z2214⟩,⟨(R Z3118 u108 108),Z6894,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4360 u120 120),Z7779,(R u15 Z732 15)⟩,⟨Z1535,Z5299,Z1535,Z1535⟩,⟨Z2397,(R Z6216 u108 108),Z2397,Z2397⟩,⟨(R u63 Z3268 63),(R Z7070 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7237 u92 92),(R u65 Z66 65)⟩,⟨(R u24 Z983 24),Z4757,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1900 102),(R Z5506 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2653 36),Z6503,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,Z7485,(R u15 Z315 15)⟩,⟨(R u24 Z1187 24),Z4889,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2090,(R Z5840 u120 120),Z2090,Z2090⟩,⟨Z2971,Z6619,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z557 79),(R Z4180 u120 120),Z7697,(R u79 Z557 79)⟩,⟨Z1399,(R Z5191 u120 120),Z1399,Z1399⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6936,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4496,(R Z7823 u108 108),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5324 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u108 108),Z6266,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3320,(R Z7114 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7265,(R u65 Z127 65)⟩,⟨Z1057,Z4782,Z1057,Z1057⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5652,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u49 Z2712 49),Z6538,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3873,(R Z7600 u108 108),(R Z375 u4 4)⟩,⟨(R u24 Z1203 24),Z5069,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2143,(R Z5857 u120 120),Z2143,Z2143⟩,⟨(R u90 Z3007 90),Z6650,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4242 u120 120),(R Z7722 u105 105),(R u79 Z660 79)⟩,⟨Z1473,Z5214,Z1473,Z1473⟩,⟨Z2349,(R Z6146 u105 105),Z2349,Z2349⟩,⟨(R u118 Z3218 118),Z6985,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z792 79),Z4550,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5370 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6310,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7133,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3716,(R Z7340 u92 92),(R u65 Z226 65)⟩,⟨Z1082,Z4806,Z1082,Z1082⟩,⟨Z2004,Z5734,Z2004,Z2004⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6559,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R Z7643 u92 92),(R u65 Z449 65)⟩,⟨(R u90 Z1319 90),Z5091,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2181,Z6042,Z2181,Z2181⟩,⟨(R u127 Z3061 127),(R Z6679 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z710,(R Z4302 u120 120),Z7747,Z710⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨(R u102 Z2379 102),Z6190,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3251 127),(R Z7030 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4661 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1771 36),Z5410,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2544 49),Z6408,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R (R Z7158 u105 105) u108 108),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34025 ok34025)
