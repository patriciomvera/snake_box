import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 9002902921859335503928) (lf 57349)) (node (lf 1908921) (lf 9150548916650155622428) (lf 1908921) (lf 1908921)) (node (lf 8043708269824413548682) (lf 105012487553032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200706664) (lf 7748398197666958622728) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13490069641) (lf 3539327) (lf 1099005860212736104) (lf 13490069641)) (node (lf 64325524332597) (lf 119860458373196) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400389) (lf 105015708942372) (lf 16443400389) (lf 16443400389)) (node (lf 9150697582724241866934) (lf 7231871355800711905300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931262867980292) (lf 963880282359513160) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393267) (lf 8265123228703135580212) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1044940128856637490) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 97863783039012) (lf 2023615) (lf 2023615))) (node (node (lf 103364831715482) (lf 8043744265628499492880) (lf 103364831715482) (lf 103364831715482)) (node (lf 15369609413) (lf 7896134315027861192776) (lf 15369609413) (lf 15369609413)) (node (lf 108807751488355205487820872) (lf 1099000917913403462) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 1098969576329019430) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3490145) (lf 882808888305942588) (lf 1204363)) (node (lf 1053944578863022218) (lf 112161863598126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 828737104401334280) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296325) (lf 1008913529384468508) (lf 1946296325) (lf 1946296325)) (node (lf 134702322573461) (lf 131956025983066) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 127558314950692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 8560090972305744085012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1499287) (lf 1008919579315667022) (lf 1499287) (lf 1499287)) (node (lf 33539064504349) (lf 9298122883533751631926) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 101162318291000) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 1044938474622779428) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 8043708269816829296716) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175145161) (lf 1044950569250971730) (lf 16175145161) (lf 16175145161)) (node (lf 3359031) (lf 8560199070791429079082) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 891820484533469252) (lf 13221568645)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 16174932169) (lf 1004393986301149204) (lf 16174932169) (lf 16174932169)) (node (lf 13724918087124272316468) (lf 8560172030501967134728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 13690830883) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 7600878312461798129716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 1004413778718703654) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 8560136008302017871892) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402568) (lf 702640711002193936) (lf 101165808402568) (lf 101165808402568)) (node (lf 138551150198940) (lf 8265069188806141919290) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 127550328897572) (lf 3227913) (lf 3227913))) (node (node (lf 1843361) (lf 9297978754052024352796) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 8043744299713359953998) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764498567338) (lf 127558314983528) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506497) (lf 8560172053591711318066) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 909835983628353606) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 14362001472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069697294480) (lf 105013293318164) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16980549813) (lf 1098953083654602760) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570453523) (lf 927840484519739427) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 7600959377255090946100) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 1004411579963850794) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 1098959680724369428) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 981902372551442496) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 909835989198389318) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 7231970444888118886438) (lf 3326229) (lf 3326229))) (node (node (lf 56628540203047) (lf 8265042150715703230492) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 666607518889443336) (lf 7449731119) (lf 7449731119)) (node (lf 3539273) (lf 7231970454783723536440) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 90119) (lf 3342681) (lf 9002920936257845018680) (lf 90119)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 860285394489851912) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 352267) (lf 1008895936393117712) (lf 352267) (lf 352267)) (node (lf 33538661720085) (lf 138552156323916) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376283332) (lf 122608700391460) (lf 16376283332) (lf 16376283332)) (node (lf 8121131113) (lf 747678909252026388) (lf 8121131113) (lf 8121131113))) (node (node (lf 12147925139) (lf 1117002666804314147) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109995) (lf 1008906378532094006) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 1098983324385181746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 891813885987192868) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 8265123208911926280208) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 8043744296414825070664) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 122609103241290) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309867) (lf 6936804527508742930474) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 909830484996472892) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 100067638165556) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339913230) (lf 1044940126038065160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 7231970428395444469768) (lf 16846315699) (lf 16846315699))) (node (node (lf 1207006483456327690) (lf 12080930868) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 134148203995172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1117010366271782998) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 9298167919530025418806) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 882808887433527356) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 909834881834975268) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 810733699129049116) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 8855401037858544992332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 1099000918718709842) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 7231952437086679138354) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 909834883042984004) (lf 2617319431)) (node (lf 32439150206995) (lf 123157516910646) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101173961) (lf 1004400583371014164) (lf 15101173961) (lf 15101173961)) (node (lf 16712114419) (lf 8560181037701221892104) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 837768491032854580) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 122606687322150) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 8560172037099036901396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 95667175669776) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 963880277192015936) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 1099005860212703268) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 900805692213428252) (lf 319523) (lf 319523)) (node (lf 12101532526851584983048) (lf 9298122896727891165262) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727060930637) (lf 134153237332076) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 9002902918560800620594) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133315338247) (lf 3187075) (lf 9003056051943247773766) (lf 40133315338247)) (node (lf 33538930286643) (lf 16643981376) (lf 33538930286643) (lf 33538930286643)) (node (lf 63227757748243) (lf 1044916484390510612) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 846758097832935444) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 9298059832039456702516) (lf 1515701) (lf 1515701)) (node (lf 12839492374438441861196) (lf 122606955757610) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 115457138689183988937637950) (lf 1044926379994693668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6241361947) (lf 8264961079325340647440) (lf 6241361947) (lf 6241361947)) (node (lf 1630403) (lf 1135026961187029056) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1004418178912763974) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 7305793449980110340134) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912192639614982) (lf 7600977378459460927516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 9298276025712291807322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 846751500763168776) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 846777891189915704) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 101162318266424) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 9298167905236374257692) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241755211) (lf 1004410478170505224) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 801715506637062152) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 136353267253326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16376168596) (lf 111057050353700) (lf 16376168596) (lf 16376168596)) (node (lf 113643749955258445950943288) (lf 8560054943508725055508) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220741) (lf 1135017070347386952) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 8265042165009354391606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 1044936275599491108) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 8855419050058031251528) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016103) (lf 111057922941002) (lf 16712016103) (lf 16712016103)) (node (lf 3440943) (lf 828755797172748330) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 945859282015502396) (lf 4630585349)) (node (lf 11745452175) (lf 112162266251316) (lf 11745452175) (lf 11745452175)) (node (lf 13893165199) (lf 74774039224328) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867123) (lf 846751502910849032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520925844) (lf 138555109113976) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120967241) (lf 1004400584578973734) (lf 8120967241) (lf 8120967241)) (node (lf 8255135803) (lf 8560117993903508357140) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376969) (lf 1135026965952036954) (lf 12416376969) (lf 12416376969)) (node (lf 11658900736126696718364) (lf 1008908577555349562) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892515) (lf 1044940129527726140) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1098986069003108388) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 7896017197248293535772) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 8855419052257054507084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 12818677852) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 9002839868166017318962) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617434119) (lf 3506545) (lf 8560235113882099269700) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 109963645616186) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101173905) (lf 882786897200971796) (lf 15101173905) (lf 15101173905)) (node (lf 139104933028069) (lf 8560199052099731406856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 15033172035) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 918833285130879028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1098983323579875366) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067245757) (lf 8560199058696801173524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 9664200720) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 963882476215304256) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1044942872669577284) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 7231925408891845099558) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 1008892084880932892) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9150593980134220103758) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408012) (lf 6272559592575707807752) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 945853784457363506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989884648439812) (lf 3416479) (lf 111057922916426) (lf 1188989884648439812)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (node (lf 12470512453668770955282) (lf 1099000914557960212) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 81370034765844) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298077846437966217268) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 1044928579017981988) (lf 2105567) (lf 2105567))) (node (node (lf 6241361941) (lf 7527172381168909221904) (lf 6241361941) (lf 6241361941)) (node (lf 11953940561512800755778) (lf 1117024657037197376) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707295297670) (lf 9150503880653881835548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 9298276037806919712880) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 1044909887320260616) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 7305793459875714990136) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7305793462074738245692) (lf 1335429)) (node (lf 129205167022219) (lf 100067235512366) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315497029) (lf 909832137216704520) (lf 7315497029) (lf 7315497029)) (node (lf 7718199347) (lf 6936804508817045258248) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 900827138327379996) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151127) (lf 12818546724) (lf 5839151127) (lf 5839151127)) (node (lf 141303956283577) (lf 7231925398996240449556) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 1135019264605519907) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 9150503894947532996662) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 101161244287032) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 891816085010481188) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 113260167282716) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 1099000918181838922) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 8560136020396645777450) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1044938474891575356) (lf 2483200005)) (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (node (lf 15101190349) (lf 81370236092436) (lf 15101190349) (lf 15101190349)) (node (lf 66528306044981) (lf 7305793433487435923464) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731956875) (lf 548928) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 8265060175009817395246) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272712) (lf 882810541465698342) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16980598971) (lf 7305757411287486660628) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302433935496) (lf 1135030264486920288) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 139100905971869) (lf 9150485882748046737466) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1044946171204288548) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 7379517370382741323804) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 134148203995228) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 8560136024794692288562) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 1098986069003305028) (lf 13355786375)) (node (lf 102816619585683) (lf 138550948364346) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069697327304) (lf 909808494965243924) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 136905641205941) (lf 74774039199752) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 1008905279020466228) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 882810541734133802) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 81371108966420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 117657408552976) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 1117004865827602496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 122608700719172) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 828753597075750950) (lf 3522833) (lf 3522833))) (node (node (lf 10773348927598900822020) (lf 7527172387765978988572) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 9298140915524447191126) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 7231790284410349322248) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 1098976173398655026) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 3383707) (lf 1044950569519480914) (lf 1122439)) (node (lf 64324987412517) (lf 136352864600136) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309248211) (lf 93464864047140) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 6272640663966070390804) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931262867980292) (lf 112163272884288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 9298086853637220974644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 891810587452260388) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638229) (lf 7896125277042280857616) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940561512599404548) (lf 8043699260418551283784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266164902) (lf 108858899685446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 9002920926362240368678) (lf 3260709) (lf 3260709))) (node (node (lf 12416508041) (lf 9150512887853136592924) (lf 12416508041) (lf 12416508041)) (node (lf 129207314800843) (lf 134155384815679) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 9002758780282980319240) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195219) (lf 8560172056890246201400) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 909828285973217336) (lf 90117)) (node (lf 1908873) (lf 9298122869240100470812) (lf 1908873) (lf 1908873)) (node (lf 8634004080183119200394) (lf 860278797419986952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974511) (lf 8560054936911655288840) (lf 1974511) (lf 1974511))) (node (node (lf 1646729) (lf 1335363) (lf 1646729) (lf 1646729)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 105015977410596) (lf 14161584277) (lf 14161584277)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 1243022086335799300) (lf 963880284506996808) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 103916399583387) (lf 8855446060660679245876) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1044957721042681906) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 1098976173398310948) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103364630364308) (lf 8265105194513416765456) (lf 103364630364308) (lf 103364630364308)) (node (lf 13758931077) (lf 8043708267617806041160) (lf 13758931077) (lf 13758931077)) (node (lf 13282196226605860044900) (lf 945866978798223434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 6936777505910978658346) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3514795) (lf 9002893916859104002108) (lf 1335435)) (node (lf 8633913991695749628042) (lf 113261375242286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 105012488011784) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167620113) (lf 1134996726765027356) (lf 5167620113) (lf 5167620113)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 12818677796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 801722104780570644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1761431) (lf 981902372551442499) (lf 1761431) (lf 1761431)) (node (lf 68723570860085) (lf 8265123229802647207990) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 1098983324787834936) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 103361341259812) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 136349911810076) (lf 1826971) (lf 1826971)) (node (lf 127007083520135) (lf 8265069198701746569292) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016073) (lf 1044957723190165586) (lf 16712016073) (lf 16712016073)) (node (lf 3408183) (lf 9003056036550084984874) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3260781) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 32439284441139) (lf 12214337590) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893181585) (lf 765693306889125908) (lf 13893181585) (lf 13893181585)) (node (lf 13724936101522781798452) (lf 882780301003620360) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 13691543628) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 945860936248999974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 846758101054357524) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808386184) (lf 7379400270195359711248) (lf 101165808386184) (lf 101165808386184)) (node (lf 138551150149788) (lf 9298167921729048674362) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852597349) (lf 1004413780731969604) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 7248511012) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 7379535384781250838556) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 8265105228598277226574) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930667) (lf 1099005865245966440) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 9002893911361545863218) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 1044943972181180486) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 14630469696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1080987069563076752) (lf 81370236551188) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16443547829) (lf 747678904554389524) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 927840484519862324) (lf 10134659219) (lf 10134659219)) (node (lf 1515703) (lf 7896107282434980642868) (lf 1515703) (lf 1515703)) (node (lf 53332555702301) (lf 1004418177033715754) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 801731996492808228) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 1008923970718318656) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 909835982755938374) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 846767995585265702) (lf 3375389) (lf 3375389))) (node (node (lf 10846928735012479320070) (lf 8855337961075482624028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 7305757431078695960632) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 945857082992246840) (lf 155655)) (node (lf 58827831894059) (lf 9298140883638609985564) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710789) (lf 860290892048072712) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 7231925392399170682888) (lf 7986913395) (lf 7986913395))) (node (node (lf 614411) (lf 1116982327450206224) (lf 614411) (lf 614411)) (node (lf 64325524299813) (lf 117661569302606) (lf 64325524299813) (lf 64325524299813)) (node (lf 14094467220) (lf 108864469516324) (lf 14094467220) (lf 14094467220)) (node (lf 8121131065) (lf 9002758786880050085908) (lf 8121131065) (lf 8121131065))) (node (node (lf 12147990677) (lf 1117002669690388552) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109979) (lf 1080963973643763766) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668512) (lf 1098976173398679602) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067553) (lf 909828284765110308) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 95667980976156) (lf 221207) (lf 221207)) (node (lf 47834058006599) (lf 8265105225299742343240) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 1044946177043005514) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326251) (lf 7231952432688632627242) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73733) (lf 3228003) (lf 8560199080687033729084) (lf 73733)) (node (lf 11142328850567594852366) (lf 102266661453876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 1044909887320743944) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 7305757404690416893960) (lf 16309182643) (lf 16309182643))) (node (node (lf 1207006483456278532) (lf 12080144436) (lf 1207006483456278532) (lf 1207006483456278532)) (node (lf 846777897163571348) (lf 138553498501216) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510272585) (lf 134155384815652) (lf 6510272585) (lf 6510272585)) (node (lf 8389615707) (lf 7305739396888977145876) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1117010368419266646) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 9150666024534118629430) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 909832140706365500) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 107758314094628) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 7379508363183486566428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 9150548943038434689100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 127556167467100) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 828760194145517618) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 8560199085085080240196) (lf 4764803079)) (node (lf 63225878454323) (lf 131953610063926) (lf 63225878454323) (lf 63225878454323)) (node (lf 16174915785) (lf 828743701672427540) (lf 16174915785) (lf 16174915785)) (node (lf 136905641320629) (lf 891787500258377736) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973577) (lf 14631067738) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 7379535397975390371892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 1044940128051331110) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68726792364093) (lf 9002893894868871446548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 98965710602256) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 981894675969933376) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 107758515617860) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 134148204101668) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 918820090991345692) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 8265123242996786741326) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623630630988) (lf 134148204101727) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3227973) (lf 909824987438334002) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1098987168515063878) (lf 1188959098322862084)) (node (lf 31339638579237) (lf 16912449600) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470512453668972421186) (lf 1044957719029415956) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 882786895388770324) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 7896125296833490157620) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406604316) (lf 1044940128319766570) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105595) (lf 1098969576328445988) (lf 2105595) (lf 2105595))) (node (node (lf 2214830101) (lf 918813493921579024) (lf 2214830101) (lf 2214830101)) (node (lf 1663171) (lf 1080987063388209216) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 108864469696582) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 7453367402570055188518) (lf 3522845) (lf 3522845))) (node (node (lf 12282355879) (lf 7896125283639350624284) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233316286277107722) (lf 9150666047623862812768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 882780298319003656) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 8560136028093227171896) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1098979471933538360) (lf 1106053)) (node (lf 102816082649227) (lf 9298239962830412316700) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315497035) (lf 891817738707189768) (lf 7315497035) (lf 7315497035)) (node (lf 7986896979) (lf 8560090965708674318344) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624270987) (lf 10469531676) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 138552290541646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 122609103093796) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 9002776801278559600660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1482901) (lf 981896882039767116) (lf 1482901) (lf 1482901)) (node (lf 9224227824150620029082) (lf 9150485880549023481910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 101162317971492) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 10469507100) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 9150566955237920948296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 122609103372362) (lf 15638257865) (lf 15638257865)) (node (lf 3457327) (lf 9002839863767970807850) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3178857) (lf 1044938474623041596) (lf 172037)) (node (lf 16040452267) (lf 113261777895476) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 1098983321566609416) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 8560136001704948105224) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301739535) (lf 12482797626) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 810743594733699118) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272712) (lf 860288695038050342) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16980599027) (lf 828743702544842772) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805747849) (lf 1080987068958376032) (lf 10805747849) (lf 10805747849)) (node (lf 103916399665309) (lf 1116994970222854202) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 1044957721713770556) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 108857825738788) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 8043591149838238384156) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 7248535644) (lf 8255266859) (lf 8255266859)) (node (lf 3522875) (lf 7231970451485188653106) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 945863681135755332) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 112162668904506) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16175079625) (lf 1004410478975811604) (lf 16175079625) (lf 16175079625)) (node (lf 16980582645) (lf 909801898767892488) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187977) (lf 15033983072) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 927840484519837748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1098969576328912934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 9002920916466635718676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 109960827043856) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 981896874993221696) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1044957722250641476) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 9002812839971183280166) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 1080949679992602652) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 9298167932724164952142) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590604) (lf 6567707497755597504520) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 9002956961756329164850) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989885118226438) (lf 3506557) (lf 1044946171472969802) (lf 1188989885118226438)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 105014500835364) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1044916484390027284) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 1135014320964337722) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 7896134304032744914996) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 828760191729549348) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 7896107262643771342864) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953832472922519257092) (lf 1135039055815114816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781959) (lf 1044943972181205062) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 882796793678037030) (lf 3178789) (lf 3178789))) (node (node (lf 1515687) (lf 9298077833243826683932) (lf 1515687) (lf 1515687)) (node (lf 129207314784459) (lf 122605479125012) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 74774038741000) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 7453367412465659838520) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 7453367414664683094076) (lf 1138823)) (node (lf 837765199679471754) (lf 102266258800686) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315628109) (lf 909801897895477256) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 909820593553129611) (lf 918823944650850332) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702591025331) (lf 136353804124246) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986667591) (lf 6376095780) (lf 7986667591) (lf 7986667591)) (node (lf 136905641238713) (lf 7305712375291212873748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 1135019264605519939) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 8265069186607118663734) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1044940129259290680) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 909830483788398628) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 117658213859356) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 9298167929425630068808) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241481) (lf 115455097012306) (lf 15638241481) (lf 15638241481)) (node (lf 3375413) (lf 7305793452179133595690) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9003056046445689634876) (lf 4630683653)) (node (lf 1974447) (lf 131953475846196) (lf 1974447) (lf 1974447)) (node (lf 16174932173) (lf 122605478903828) (lf 16174932173) (lf 16174932173)) (node (lf 13724936103172250681444) (lf 7453367386077380771848) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 1597504) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 9150503890549486485550) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 882796792805621798) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 7453331363877431509012) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970997764232) (lf 1117024662070427760) (lf 87970997764232) (lf 87970997764232)) (node (lf 103916332548252) (lf 8265060181606887161914) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 111057922768932) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 7896026204447548293148) (lf 1319069) (lf 1319069)) (node (lf 7047028807) (lf 9298167931624653324364) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 134155384815708) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 846774593728774194) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 1044942872938086468) (lf 11208351879)) (node (lf 133603213631667) (lf 13422362688) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008919579920498832) (lf 1004413777510744084) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712114357) (lf 1098953083654471688) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812111379) (lf 16912769148) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 1080962874132135988) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 882798991828877354) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754468946108) (lf 1098959680724238356) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698111123) (lf 119856431841296) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 1135019264605519936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134155989721284) (lf 1098986074036666436) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178773) (lf 8560118003799113007142) (lf 3178773) (lf 3178773))) (node (node (lf 10773348927598900822020) (lf 7600959364060951412764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 8855446079352376918102) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 1044932977333436466) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004103) (lf 3408255) (lf 127550597431388) (lf 13490004103)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698569875) (lf 122606955348004) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 6567788569145960087572) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243008891726479364) (lf 136350381572160) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 8043744285419708792884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 891817741525762098) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 909824986230177828) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228692) (lf 9150503874056812068880) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758963909) (lf 8265060189303468556360) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 122608834936902) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 1098969576328888358) (lf 3309861) (lf 3309861))) (node (node (lf 15637880999) (lf 8043744272225569259548) (lf 15637880999) (lf 15637880999)) (node (lf 120410416439435) (lf 860268901815189512) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657386792662171752) (lf 6789167505832317108232) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227987) (lf 882806689282687032) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 8560199078488010473528) (lf 155653)) (node (lf 15637880969) (lf 8265123215508996046876) (lf 15637880969) (lf 15637880969)) (node (lf 8634058123378647646346) (lf 1004393985495842824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974505) (lf 9002776794681489833992) (lf 1974505) (lf 1974505))) (node (node (lf 1138699) (lf 10939924496) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 131955086458956) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 107764957872164) (lf 16443400341) (lf 16443400341)) (node (lf 8121147497) (lf 747678908178284564) (lf 8121147497) (lf 8121147497))) (node (node (lf 12147925139) (lf 1008916278633300040) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393259) (lf 9298167918430513791028) (lf 138001394393259) (lf 138001394393259)) (node (lf 8657838173) (lf 122607492759602) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 846777889042399268) (lf 2105473) (lf 2105473))) (node (node (lf 103364831715476) (lf 8855401004873196158992) (lf 103364831715476) (lf 103364831715476)) (node (lf 15369543813) (lf 8265069196502723313736) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 1004418179181199434) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162411) (lf 7231925411090868355114) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3539297) (lf 891816086486958140) (lf 1335443)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 74773166784520) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 828737105475076104) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167620101) (lf 1135014318951071772) (lf 5167620101) (lf 5167620101)) (node (lf 134702859493557) (lf 138553095848026) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553951382) (lf 14966161444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 9002812830075578630164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 1008923975214694486) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 9150566945342316298294) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1099000916973879352) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 1098981670956531748) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 138548935098396) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 8043744298613848326220) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 115455969452114) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 1098971775352274986) (lf 3424567) (lf 3424567)))) (node (node (node (lf 107762072748165) (lf 3309933) (lf 891820485607211076) (lf 107762072748165)) (node (lf 30240126951443) (lf 109963377180726) (lf 30240126951443) (lf 30240126951443)) (node (lf 16175079631) (lf 1004396185324437524) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 9002893888271801679880) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892968591) (lf 13825761358) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 8855256909476329340980) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 9002857866071852417044) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 7895909104260166680592) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 134148203970596) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 8264979100320919928860) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 8855401038958056620110) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 1099005860212703327) (lf 62129722712141) (lf 62129722712141)) (node (lf 3547567) (lf 891810588928819250) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1098987168514932806) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 15033172032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026216531) (lf 122605479362580) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 801722100888141844) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403094675) (lf 1008913530995081268) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 8043681235024925491252) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 105014769713194) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 828753594659684388) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 8264952072126085890064) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1135024762163740736) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 846767996659007526) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912193109418018) (lf 9150485866255372320796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 9298167939321234718810) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 801715503818375176) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 7453331383668640809016) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 945857084065988664) (lf 155659)) (node (lf 10994520702000933650442) (lf 8855446047466539712540) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5167996997) (lf 882810539452432392) (lf 5167996997) (lf 5167996997)) (node (lf 8255348851) (lf 7305712368694143107080) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885902347) (lf 1135014318145765392) (lf 2885902347) (lf 2885902347)) (node (lf 64325524299797) (lf 119860592590926) (lf 64325524299797) (lf 64325524299797)) (node (lf 16376283284) (lf 122608834625572) (lf 16376283284) (lf 16376283284)) (node (lf 8658034793) (lf 6789167512429386874900) (lf 8658034793) (lf 8658034793))) (node (node (lf 1286293) (lf 1117002671837872200) (lf 1286293) (lf 1286293)) (node (lf 138001260044443) (lf 1135007169977516086) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 1099000916571226162) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 945857082320945188) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 98966515908636) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 9150548940839411433544) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 1044946171204460618) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 828755796099006506) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 909830486070214716) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 12080119860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197967) (lf 1044957718224109576) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 7453331357280361742344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1207006483456327684) (lf 12215148598) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 1098981675520925874) (lf 136355548954736) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967255) (lf 1004396186532397094) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 7453313349478921994260) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659209) (lf 1008926176385433690) (lf 10134659209) (lf 10134659209)) (node (lf 68723570810909) (lf 9298276005921082507318) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 105015977672764) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1044942872669356068) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7527082315773431414812) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 9298122895628379537484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 127550328922204) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 8560118010396182773810) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 909834884116725828) (lf 2617368583)) (node (lf 32439284424723) (lf 136351656640566) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758963857) (lf 1004406080929234964) (lf 13758963857) (lf 13758963857)) (node (lf 16980549875) (lf 9002902895471056437256) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784712) (lf 15033172003) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 8264979113515059462196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 105014501408806) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672658419772) (lf 8560181044298291658772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127827) (lf 100065222246416) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 1008916274136809536) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 122608700588100) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 7231889380094826070054) (lf 3260685) (lf 3260685))) (node (node (lf 417827) (lf 963856087936139292) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 8855419053356566134862) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314408036) (lf 134155384815724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 8560199075189475590194) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 945866979670638666) (lf 9740205138888510980100)) (node (lf 31339638579221) (lf 112163608428616) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470404365078690807826) (lf 81371108990996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 891794094777729044) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 102265520652346) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 8043699249423435006004) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 1044957720505810986) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 828755793682972708) (lf 2105591) (lf 2105591))) (node (node (lf 6241394717) (lf 1008885487811166224) (lf 6241394717) (lf 6241394717)) (node (lf 1728707) (lf 1117015860944044096) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 108858027245638) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 7748515307749944885286) (lf 3359007) (lf 3359007))) (node (node (lf 11745419399) (lf 8043699236229295472668) (lf 11745419399) (lf 11745419399)) (node (lf 120410416455883) (lf 9298240000213807661152) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 891787497707962376) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 846777892263657528) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3293533) (lf 1044936275868319800) (lf 1138821)) (node (lf 129205167055019) (lf 9298275991627431346204) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 891787499385962504) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 801715507710803976) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593222676) (lf 119861129461846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839151175) (lf 115461539381284) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554745) (lf 6789203541226405904404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147990677) (lf 1008918477656555596) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 7896125297933001785398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1004410481391730744) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 1098979471933243428) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 109961632350236) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 9298140907827865796680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 1098989372571549770) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 7453331375972059414570) (lf 3506479) (lf 3506479)))) (node (node (node (lf 303109) (lf 3211625) (lf 103361341521980) (lf 303109)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 846751503984590856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154239495) (lf 524323) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 8264952088618760306734) (lf 31339772796967) (lf 31339772796967)) (node (lf 189122443133000) (lf 1004403883113906214) (lf 189122443133000) (lf 189122443133000)) (node (lf 16980599019) (lf 9002839851673342902292) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458901) (lf 1117015863829921888) (lf 12416458901) (lf 12416458901)) (node (lf 139100906021045) (lf 7527172404258653405242) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 105015977803836) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 1044943972181000228) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 8264952078723155656732) (lf 4362346513) (lf 4362346513)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 14966161500) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 7453331380370105925682) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 1044942872669552708) (lf 9597689991)) (node (lf 102816619602099) (lf 131953878499386) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101141137) (lf 891794096455729172) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028021) (lf 9002920909869565952008) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 16107462768) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 963869282075672628) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 1099000915765919782) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754468946164) (lf 8560235087493820203028) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550643867) (lf 112159850332176) (lf 12550643867) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 1008918473160097856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 107764958199876) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 6936804525309719674918) (lf 3457297) (lf 3457297))) (node (node (lf 1315079680977813508) (lf 1116978477548437532) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 128106595147913) (lf 8265123247394833252438) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314358860) (lf 6789068426640514777096) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211591) (lf 1044932977064902706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989885118226436) (lf 3539325) (lf 9003056054142271029322) (lf 1188989885118226436)) (node (lf 64325524299827) (lf 123158724870216) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309215443) (lf 122606686879780) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 81371108507668) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 109962102112320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 8043708256622689763380) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 846774590507466788) (lf 2056439) (lf 2056439))) (node (node (lf 6241624093) (lf 8265042144118633463824) (lf 6241624093) (lf 6241624093)) (node (lf 97926681079912863791333380) (lf 1135043453861691456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1044957722384859206) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 9002893904764476096550) (lf 3195173) (lf 3195173))) (node (node (lf 1368201) (lf 7896134290838605381660) (lf 1368201) (lf 1368201)) (node (lf 120410282221707) (lf 122608700391487) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 1098953083654012936) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 7748515317645549535288) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 882808887232200764) (lf 1204359)) (node (lf 1053944579064422562) (lf 11677466670) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758980293) (lf 1004413776705437704) (lf 13758980293) (lf 13758980293)) (node (lf 16846332147) (lf 7305739390291907379208) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296331) (lf 981874339434151964) (lf 1946296331) (lf 1946296331)) (node (lf 103915996995733) (lf 138552827412566) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839052823) (lf 14966030372) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 7453286327881157722132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237139) (lf 1135019269370642508) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 8043744286519220420662) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 1044957721445335096) (lf 942115) (lf 942115)) (node (lf 17249050865) (lf 945859281344233508) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 119857237147676) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 9298276015816687157320) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803273) (lf 122609640112210) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 8560172049193664806954) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 1098981670956924988) (lf 4630814725)) (node (lf 1974417) (lf 136351522422836) (lf 1974417) (lf 1974417)) (node (lf 13893214353) (lf 860278798225293332) (lf 13893214353) (lf 13893214353)) (node (lf 112434676557187077582389300) (lf 7748515291257270468616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 13423108168) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 9150512897748741242926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 7748479269057321205780) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165808402580) (lf 1135039060579942512) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198964) (lf 9150503897146556252218) (lf 138551150198964) (lf 138551150198964)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1098989367538040868) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 8264961085922410414108) (lf 15100813469) (lf 15100813469)) (node (lf 4899528713) (lf 9298239989218691383372) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 127556167499880) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 9002857882564526833714) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 9003056050843736145988) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 13690830912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080977173958426768) (lf 945837291984273428) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16980549861) (lf 1044909887589253128) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 1008913530592428078) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1135006070465888308) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 1004410480452206634) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105000128700) (lf 1044916484659019796) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 963883575726948416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1098986069003329604) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 828753598149492774) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 7896107269240841109532) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 9150593984532266614870) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 666607517815701512) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 9003056040948131495986) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 3473791) (lf 1099005860212703324) (lf 1122437)) (node (lf 33538930286629) (lf 113263388508236) (lf 33538930286629) (lf 33538930286629)) (node (lf 133605361377491) (lf 105015306240036) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 6789149498030877360148) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243022086335799314) (lf 138549404860480) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 103916399648939) (lf 8265105214304626065460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 97862709297188) (lf 2023663) (lf 2023663))) (node (node (lf 87971467575444) (lf 9298077826646756917264) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369576645) (lf 9150503904843137646664) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227529) (lf 1098987173548294214) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326245) (lf 1044926380263669798) (lf 3326245) (lf 3326245))) (node (node (lf 15637733513) (lf 8265105201110486532124) (lf 15637733513) (lf 15637733513)) (node (lf 129206509461643) (lf 666607518017028104) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 7231889363602151653384) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277139) (lf 9002893914660080746552) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 548869) (lf 3293529) (lf 909828287046959160) (lf 548869)) (node (lf 127555698213000) (lf 8855419025868775440412) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634058124478159274122) (lf 860280996443275272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 6789203534629336137736) (lf 2105585) (lf 2105585))) (node (node (lf 122891) (lf 900809545336029200) (lf 122891) (lf 122891)) (node (lf 64325255864341) (lf 136353133035596) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 107758515421220) (lf 16443285653) (lf 16443285653)) (node (lf 66528440295481) (lf 8560036929110215540756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220755) (lf 1008916280780783688) (lf 1220755) (lf 1220755)) (node (lf 102816351084699) (lf 918834384642506806) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 1098976173398417458) (lf 6510321697) (lf 6510321697)) (node (lf 8658067577) (lf 882806686598234148) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 9298122862643030704144) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 9150512912042392404040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 111057050501194) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244331) (lf 9002812842170206535722) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3162467) (lf 8560181066288524214332) (lf 1597587)) (node (lf 25841409253391) (lf 136351119769646) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339945998) (lf 122604674056200) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731))) (node (node (lf 1207006482650972164) (lf 11678277678) (lf 1207006482650972164) (lf 1207006482650972164)) (node (lf 134702591025301) (lf 131956428636256) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 134153237332004) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 6936804515414115024916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9150593966940080570422) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 882810542942093372) (lf 1876163) (lf 1876163)) (node (lf 1157563659344281824) (lf 891820483057057828) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564823) (lf 6715425576528734748700) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 8265105227498765598796) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 122609640243282) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 6936804531906789441586) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3342701) (lf 7748542345840383574084) (lf 1105927)) (node (lf 63225610018867) (lf 113261912113206) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101190289) (lf 801722103908155412) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 891787499184635912) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 14362632278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 9297978767246163886132) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 105014501277734) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 7305793440084505690132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 8264843985735028801552) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 918844280247222336) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 945863680263340100) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 127550597431332) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 9150422815860589019164) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 9150548944137946316878) (lf 7047028745) (lf 7047028745)) (node (lf 62129722662989) (lf 1099005867393450088) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178821) (lf 8560181060790966075442) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1044943972449714246) (lf 1122313)) (node (lf 1482805) (lf 16107044928) (lf 1482805) (lf 1482805)) (node (lf 50033618214931) (lf 1044940126843371540) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 828743699055018004) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 8265042163909842763828) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 93464864456746) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 846767993437601828) (lf 909407) (lf 909407))) (node (node (lf 1946378261) (lf 7527091316375616405520) (lf 1946378261) (lf 1946378261)) (node (lf 1614019) (lf 1008926169741606976) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 945864779774967878) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 9002857875967457067046) (lf 3473693) (lf 3473693))) (node (node (lf 10847144907794593103878) (lf 9298059818845317169180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 9298239996915272777818) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 828737101985251336) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 7748479288848530505784) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3178845) (lf 1044936275599786040) (lf 286739)) (node (lf 10994736874783047434250) (lf 9150593952646429409308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 882780300131205128) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 7453286321284087955464) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 10469269532) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 123159127523406) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154513055892) (lf 111063492804644) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121032761) (lf 6936741465019331723284) (lf 8121032761) (lf 8121032761))) (node (node (lf 12147925125) (lf 1135017065582231587) (lf 12147925125) (lf 12147925125)) (node (lf 7010609527555859234970) (lf 7527172402059630149686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 882806686598291512) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 101161244229668) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 100066027552796) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 8265123239698251857992) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 1044957722653294666) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408175) (lf 8560118005998136262698) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 9002920938456868274236) (lf 2483101701)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 105012488142856) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 7748479262460251439112) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 12214362166) (lf 1140973575) (lf 1140973575)) (node (lf 1098979476296319124) (lf 138554572243056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120885321) (lf 860285396503117862) (lf 8120885321) (lf 8120885321)) (node (lf 8255332411) (lf 828743701471100948) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416376981) (lf 1117012567442522202) (lf 12416376981) (lf 12416376981)) (node (lf 11658900736126696767516) (lf 900822184887844922) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1892547) (lf 103360469106748) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 107759387836452) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 7600869292068403839004) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 127558314950748) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 828760195219259442) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 9002920942854914785348) (lf 4764852231)) (node (lf 63225878470707) (lf 12482773050) (lf 63225878470707) (lf 63225878470707)) (node (lf 16175079629) (lf 882810540257738772) (lf 16175079629) (lf 16175079629)) (node (lf 16443662517) (lf 909801897694150664) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956873) (lf 15033720928) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 900818886352961588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 122606687453222) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 102264245534736) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1135017065582231616) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1044942878508122180) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 6936777503711955402790) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 981870486714056732) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 9298140911126400680014) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144652) (lf 666607514057605128) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293509) (lf 9002920932959310135346) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 1044946171204436042) (lf 9740205138888510980100)) (node (lf 64325255864371) (lf 113263120072776) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512451469747699730) (lf 122605479493652) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 909808493555646484) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 8265060178308352278580) (lf 2039993) (lf 2039993)) (node (lf 105181121531399715726917660) (lf 1098983323848310826) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105583) (lf 846770192460890148) (lf 2105583) (lf 2105583))) (node (node (lf 4093878293) (lf 1080943082922835984) (lf 4093878293) (lf 4093878293)) (node (lf 1613893) (lf 1135030259721961536) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 122608834805830) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 882796792604295206) (lf 3490079) (lf 3490079))) (node (node (lf 15503646887) (lf 8265060165114212745244) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 9298276029010826690656) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 74772964999176) (lf 16040911023) (lf 16040911023)) (node (lf 3408207) (lf 9002857885863061717048) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1098979471933669432) (lf 1204357)) (node (lf 129204361715851) (lf 98967723868206) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241755205) (lf 1004411577682149384) (lf 6241755205) (lf 6241755205)) (node (lf 8255332435) (lf 9002812823478508863496) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 89620667170844) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447603) (lf 123159664394326) (lf 103916265447603) (lf 103916265447603)) (node (lf 7986667603) (lf 122609640030244) (lf 7986667603) (lf 7986667603)) (node (lf 141303956283625) (lf 6936777493816350752788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1117004868713644108) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 8265060179407863906358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 1004411580903374904) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 882808885621522468) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 112160655638556) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 8855446071655795523656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 1098989367538212938) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522863) (lf 846770194608521258) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3228009) (lf 1098981670956793916) (lf 565253)) (node (lf 8781505959233624260750) (lf 119858847760436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893214409) (lf 1099000913752653832) (lf 13893214409) (lf 13893214409)) (node (lf 68727597867061) (lf 9002857859474782650376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 1335360) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 8265042160611307880494) (lf 31339772698647) (lf 31339772698647)) (node (lf 189124053827670) (lf 1004406082137194534) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980599003) (lf 7231970434992514236436) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 1117015865977405536) (lf 12416360585) (lf 12416360585)) (node (lf 139100906021021) (lf 8265042167208377647162) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 1098983325056270396) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1098987168514752548) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 819740898383806492) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 8855446073854818779212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 134153237332060) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 846774592655032370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 107759388033092) (lf 11208302727)) (node (lf 100617462112403) (lf 136351925076026) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174882961) (lf 1004411578487455764) (lf 16174882961) (lf 16174882961)) (node (lf 16712114405) (lf 1044909887320719368) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 981883680853590068) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 860290894329774122) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 1044916484390486036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 113259361976336) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 1080976068271767616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 107759388057668) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 7231952430489609371686) (lf 3490065) (lf 3490065))) (node (node (lf 1315106069256880132) (lf 1134992876326354972) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012101) (lf 9150566962934502342742) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 6936642379230459625480) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 97863783383090) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 1098989367538319434) (lf 9731907719)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 105014769303588) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1098959680723779604) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 112161125400640) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 8265069185507607035956) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 882803389875388466) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 882803388063301668) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 9150485859658302554128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 7896125307828606435400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 108864469827654) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 9002902911963730853926) (lf 3227941) (lf 3227941))) (node (node (lf 1908903) (lf 8265069172313467502620) (lf 1908903) (lf 1908903)) (node (lf 129206375243915) (lf 107764958093380) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129856946281) (lf 7231871349203642138632) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 882806688208945208) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 8560172059089269456956) (lf 1335431)) (node (lf 1053937981793255562) (lf 109962840309806) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758972100) (lf 945830694914506760) (lf 13758972100) (lf 13758972100)) (node (lf 16443662547) (lf 7453313342881852227592) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167521803) (lf 981891931620196380) (lf 5167521803) (lf 5167521803)) (node (lf 134702859460787) (lf 123159932829786) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 127556167467044) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 801722103706828820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237127) (lf 1008919577168183374) (lf 1237127) (lf 1237127)) (node (lf 68723839311931) (lf 8265105215404137693238) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 105015709368376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 103360267517988) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 123155772080156) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 7896134317226884448332) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081641) (lf 1044950575089516626) (lf 16712081641) (lf 16712081641)) (node (lf 3506485) (lf 8560181056392919564330) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 7453376426261984362564) (lf 10000343173)) (node (lf 16107552912) (lf 138550545711156) (lf 16107552912) (lf 16107552912)) (node (lf 15101190345) (lf 747678908379611156) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 882780299929878536) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706443) (lf 13423370312) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 819754092523339828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 1004411579695415334) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 846758099980615700) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165137297544) (lf 85771570872336) (lf 101165137297544) (lf 101165137297544)) (node (lf 1135011022429913244) (lf 7896134307331279798330) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 909834889686761540) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1044950569250865188) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 9150404801462079504412) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 9298276018015710412876) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 127550597431391) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 882803389674061874) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 1098986069003436100) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 13825065024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1080987069697327248) (lf 1004418175557320724) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 139104664461493) (lf 9003056017858387312648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 900818886352863267) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908980) (lf 7527172400960118521908) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725718605853) (lf 891817740988891178) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468896956) (lf 9003056024455457079316) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698111115) (lf 131951059927056) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 981897974504865856) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1099000917779185732) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 9002839861568947552294) (lf 3293461) (lf 3293461))) (node (node (lf 30239724199943) (lf 8043681221830785957916) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044945627757707400) (lf 9298167937122211463254) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 8559955857719852957704) (lf 7584210991) (lf 7584210991)) (node (lf 3408201) (lf 1098976173398786098) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1187977) (lf 3506559) (lf 134148204101724) (lf 1187977)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 122607492284452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243022085866012676) (lf 918844286085726280) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916399648923) (lf 9298122882434240004148) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 97862910967858) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 1044932977064558628) (lf 2023647) (lf 2023647))) (node (node (lf 846764701413228692) (lf 7896134284241535614992) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495621) (lf 9298077857433082495048) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 1098987168514957382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 9003056034351061729318) (lf 3162407) (lf 3162407))) (node (node (lf 1515657) (lf 8855401011470265925660) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456770) (lf 1004384089891045384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723048) (lf 7305676339897124077576) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293523) (lf 8560181064089500958776) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p29133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4008472d8e5a0042394c72900211d960d984f30a1220744388765028e05dc43786ad0d9e206c43c87ad04f60be61a482f885f70d2417d44c389ea130a214c4f908510f9e1b183e687d70d8c1f5447186ca11c28bec1d122f945ae1a7916aa16f13f485b515b89f6456a89fc4ff227d457e0e8915ea2af0d3c8ab518b836e44aa87fc71921fd44561b59114a23718ac88d51898a9a43728c3c1bd21ed43f61a490fca1e30d8487850f386ce43ca881c4fd220503961a780e4846f0d4c11b44358a0210d210dc1d10435087e0e8821e843b074410e438786ce0e1a265c4fd0995101e1b5840688030dac20043ff86d60ffa849c1d321250b361a882cc85a30d4416842d386a20b4a18bc34f062d0c461a78310861f0d3c18741f1839e07c2110c1d1044109760e9825c84c3074c130447f86da11fa1d7c369075d12a627f84a8894f13fc25344a589fe1292165c35105950b3e1a882ce84cb074c132425f83a6097a131c1d304c5088e0e8822287630da41d843ad86d20eb21d4c36907510eae1b483aa88070dac201440586d61012250c4ff0941128e27f84a289a713f426944cf89fa133a266c4fd0999134627e84d0a2f30da48bc517785ce45da8a6c1d12299431e27f90c6830b074c0c250d186a243428c2c5550cc93c362418f0ca307043409d518180760dda8bfc52d0cc91e9643287a4a2fb08c4048821ea2f7015c03183dea2f3018c2bb83b08183030405e802886ef0d7c1bb517786a219d409082cea2eb048c8b0517383620c740a38176a2e3057c05c81aaa2df06cc41281770ed71f143b5516d837e04e28b5c6b9062145a62f285e30a79459e1a881210595218e4328862a2cb45946eec17502de37728b2cdd702e238c28b1c6ed0dea1b528aed15d1345458627f867b073e129a8afc36b0b7e14f28aeca69063a295a285c4fb03821c7c2854313869e0c4a8adc1c10a151e2e3db878a8aeb0994014821302ba0c522b8c5750ae21c0a128c1cd04a145660dd8138a2af1ae418950f98e3a43e28aac5610096454e2c3883b80e220ec3a2c8190e8942ce0df81408f1b17fc859878ca2a302c41164315869e0c528a7c34f0d720c528a6c5bf013208828a5c7070c6e1b3a8a4c5450b0d17be2f785eb0a79451e0e58089042145161e2854506ed450e37a86eb0d49450638486cea27f048c252513d869e18743108316a0af10442069056a27700dc1bc51398326067409d5137869e18743108310a26b187c24543798a960de2395c4190a9616ac1af81cb011200dc39547cf90321f3a899c193033a0502898d0c301fd1d7e40c875e8ec31edc3b0512f8bbe0d34058822aa25b1c341ac512b89e61c5428451298a9a16ac0e5808921ba083c893d0af0ee54496885871b0e05448e1b4850109fe0ec2890c23701260314201511f811e083a85ac61101ba190c85a82528f3321a43cc511d950617245554143828615442a6905e82873cbc2a48f30827f04fc0ca8142a23703cc23f42bf86960afa88cc73f0f9143fe1a390fea22f00c41ba511582ae054c20051138f72444643c878ca21f21c43b2510d82460502885c6b50d6614f2884c4d91501441e35b86daa20b177c2ff51038d7611e4267510189e606e487f85090f8220864118820a1ff06e41ae50fd8d62053c17c50fb869e1b0487cc5e30e0543de27d850aa1eb13f41a786c30e0543ce0218386830b18ac07982608307060c0c98184a1c3147c87085d283b3151c0ec50f18aca014c1cb50ef83ae43b6037886b8eea1cfe435873ea1d71f1c1bb46a78d721c0a351c6a70dda1a8a874c71d0da9439e4208776a1cb1b2420d85d2a1c71f4c3e3437186be0dc2870c83f10d2209a86fc6c90c8543760e3803503b5436e2d485cea1b30d7c1bc50d78b56173a86ac3750ba6434e3e5884190be210239cc7cf0e721e163bd81d68e5708443c2872b0f8e0de2868c67f02560b3a3f1c7e310d21f1a867c7e310d21dca866c133025a06aa865c0df020143262a8828f03b5431e33f812b094943161b2860f01be11c2861c7790ebb21243ae50c18fc621a43a450bf8d261a5c38150b78d6e133a2eac36b216d17462ea850f0ba142f609a90bb825e06aa85cc5a9081e174a85bc5bf0132100a072c6c10621038e07280e3035542d63cc886910a942a61b383cb08560e1c29184028dbf14042f884348dbb1b7437586dea123074c1509090800f001c00190a88fb720643ed50b390f2212a858c8690fc51f4e39587d2a15f21a43c250ad824606aa3fec83310aa42aa39ac7350ff920d62b083948e5f1cbc41a50ab8b0e145431d47d58e5e1f52854c5a907d1429e3f2885f0ff542963f48788a147174c850c7e310d220fa84fc7090bfd1e0643587808fd31ce43f4477f90d21dfa3c3c85f0f0d42762b185868eab213c3aa509b824e04a40145099823e047401450978d6e055c2675095816203321adc34706b5424e14c80e704c14246073862104c1423e847900708323fca847c413081a3fea846c197033e0602845d01305163c3a844c419082e40d20ebc1c703ad017e844805f21163c941358fbca1134224140826904fa3c0a845c26f050a3bd202fc05f2113422413a828b1de5422678a82711f61017e7828fa704f23fba02dc05b00be06aa843c2e3024204fa1b9c35f06e542160158033006a373a841c1b906b1) (ReplayFast.packedGroup 6 0x1a92944c6f30e021a82943c34f06a2097c12e92250c42035c61e8cd1051e00e42a89285a262076a941c75f01fd4a060ed864124ff21243bc527d82ca0cfa93dc34f06a2035c06e825d195d49e617681130279046e18f811b0cda090c16b82bf10ca1e843dc5277807a1ce41b846258c52189293ac64d0cba17ba939c1c1024643dc938c6ed094d484e2bd921307bd49be05b91eca4db048c09d44c590421edc2848187098949ae1e09148a4d301c4933c86b03b549960b086c3099d498e38d86530d41498605c80bb0051497e3919186a33b46741ae525d828e1ab417c525b8e16135c28452598e4643da92bc66d02360b0292ac7af10611dc63be8770a4a7154c1bb52518bba17f23b3c84d0ecd447688e8aa6a49f493c80a868b2101493e344868f202d49369258aa509b22692925c4d709ca2672838c12b0951412643d9049083241c2076c0f101da06aa924c5c91561282e27084e309aa282a923c4730941491626f83eaa4870554199817aa4830d3c0aa81aaa47f055418a521b8376486c8c1523d83d608da90cc11b243148ee2d28206a473099c912805ea41348241ba519b8372466a91bc19f22fa0c52425c82d109548d60838111005148ce23984a4a45748ac0ad825ca46301240f4522b830a48ac12f522f8b7a08828efc1b323bd48b69168a0f09ce2ee2916c4e509c227c2915c629099d48a63f8881ea1fb090c87e522784860be2912c0e704b9488e09584a6a443048c2534abd816602c455e521f8dea133a90ec36d06d6133290dc19d234d486633682bea42f0fd40af84d0a23f447c0a0813f0222426288fc07900fa426488f52158eda1fd2909c067019948468b880cc8ecb13943b2520f824643ba906c72f1051482e3a887d08e631f9439852098b0e481e39787c8a3d70d3c8f544998f6e052435581910932130a902c1210279480e24386dca403121426751bb843e086c2df91baa3e306ec8f851ff8ed21f020a9d1cf06ed05460a88153005147f60ab81808fdf202c3f7484b909617f28fdc10d030547e6243841ea3ef1bb437a86daa3eb1d4442351f38cee1c0a8f8c10d02f547be1f191ed8bc2109a8f5c6bd0626189631287028457178411551e98b0e479e3978774a3cb1b0418a51e388e6133c37a84a4a3c31ae436d51b5865646d28efc4e50e1614228e1c32b238542b627f90aca3bb21643dd51db8d6e46ca8ecc71f21ed475e0ab91a6a3ab043409f51d3837244828e8c473227d46fe2ef8717237d473e3be87d0a39b44bc8e5d1110ea547260d28138a38f1ac41f184c4a38b02dc21451c38362139489044d38d86134a167c121059d47060598429077e17fa8dfd1a1237b464c2fe51bb82c213423b5c76b10e91b8e88887ad0dc608aa8dcc197034a04ea8dbc12105a146d6386835aa367055c26851b18bba109a8d7c577075d46b60a484df0d5613128d5d1892353439c2e951a7837604340be51a582c21b0c26846018dfa129a2fdc6010dc217ea8d1c1b30a1146860d8919f8e2e0d6a371c6e305f546763ab87c0a3371c641ad51998cba1b52890c7192241465e42685fea32b1adc26851938f86214a8c8c509231f2084428518d8eb203328b8c7ed0ea545562f0822ca2a31cd43e651458d56130a89dc1a502814486890835aa25b0d64890c7c11042142288fc029020e04f288bc7370edd44060c8882e8eb31d6442950f98376460a877c39b094d43ae05980cca1cb03cc31582628aeb074c2ba50df8a9e43aa86ac35f21a942ae2a190aaa1930efc8aa50b5839a42d2854c36b2241420e01790ee8ffb150c3fe50578a92437a440c54921c921fe1a3910090fb13f48b8487b8826415a43cc419227521c6018914490df1ad487c4869869a4542432c34722590de61af837890bf0d7c88b484f8b6a447a41ac3611069208e01c90c883b3071c0ec4819883a42a20eac1c703a90d761a3835c84570d34115421183960842107c1cb041d20360da90948a1313cc284439186c20e421cbc361072d0b061a582c083d307240f441e5839207920f3c1c903cd078e0e481e2845b0d3411643e986c60fa215ec34b057908360e5820c83b7071c0ed4253839a094a3e2c34721050d661a3835886af0d1c1ab4355868e0d521bac35f06e90dce01d837288df0d94237439386c20e4a1cac36107290e661b0839888d70d94235446d86ca11b2262c4f50989109e27c84268edb1f143b647c38f8a1f0a3d9c7c50f651ea63e287a88f2f1f143cb47598f8a1d620c8c82303211da641187688fe7208c3f947b7904620323abc8230ead00463db80108efb1edc3be47518f6e1d423a3c7b70e8d1cde40c8736902b206440a48079032201a3a7c8190e9d1ffe40c87fe909b213c42647f1909e1fc23c9c84f0f251e76432879c90b321c4437480b90e2202a3d7c8710f5d20b643c882c8e7721e439d47ed90f21fb23d6c8790f591e8643c87a09093212442c48139092204a402c84910091ed642487b48f5721243d5481190be20423f2c85f0fc91d2e42f874a904f21a4413472990d21ca23fbc8690fed1ba643e86e890ef2204374483190f61ba2417c87f0dd120b643b86e88a3f20b428f482b9056147a414c8290a3d209e413851e8ee320c428f476f905e147a0c8c76f03211db63b881908e771db40c840118e76004239bc73700211cce39980108e63)) (q (ReplayFast.packedGroup 6 0x436297cc61908e10b7e15a82dea5ef0c7c51648678f86219a97ac84910854bce389835ca5e30cac52c52ef882a0de2972c42b08b94b5e3bf81e6a56b188414f825ea56315ac6b04d8b851e332a0f0c1e10416209a6b5d2b110b9358630285a499df01240384ceb8b562202645c4bd07d5300e86e878da1ce173a0a9c3bf25b5015e6778ceb1916054c3c6854700ae102460192b5083a075c6c587730ef61ddc6b08d6b21621d3c4208c72a29302ac26f90b89b17300c0fa8cef1916054c3c6854703ae45240a98c8b0f1a151c0eb87750e5e1dec3a28561077e012c2c285f51b1601ba8a4c77710821dec3a787732162015c675841d1916054c3c685470812308c60c8c73a17216a46394d8b819235de1a9823e99df322c0a9878d0a8e300c95a8d7703ea33bc6174d718d1e161a675cc8b180633ac972878d18064ad469c81530a8e33be1df8cef03ad33ae64581530f1a151c0eb81530f1a151c02b840918064ad43bd87cf1ae20dd2645c03502a51e3660181f525ae36f496b8153185200bc02b84090a9a304c3c68d8b0116322c3b9877b0eee42c43a7884107d602ac2e984df1b55322e0a9854d18c300bc0eb478da5ae304c0a9854d185200bc02b8409167233ac0eb80890ee61dec3bb90af0e9e210410780a70b9e174c2ef87090f1a21a2609c5ab0b5233ac59c8d8a82a7300c0fa8153005630020d0c5610b09054e65180571826321496b8c9f18064ad4645815318ee16ac20e81a10df6134404481cb0a8215840fa8c0100960efc63083610fa6209c39483970c1211a406b849308fe32520a9c15318051e263c4874f1971304e96b8c9f0a8a015c2048c03256a07d460983750f921cbc0f98c8b19021a3c8a44057980607dc02b42238a66088a922c0890116336459c8d3e98270edc1e28c1282a70d3c1a88353043a491410d405780ae054c976d2ed0a8e151464252ed9a9e154c64f415380ae054c60152eb8e5e160a974c0e10e514b9e1a7835101ce099296fc5330cc94a9601e92a4a5b7012c0384ccb869e0d446ad8ccb19e935c61db83c525bd054e0a98d4f193e36f40fa8c29256a35c41dc803d03ae1dec3e7885f082a36aa95fc089014d054e95f92db02a64b960fa8c0ca5c71cbc2c24153807a4ad40fa8c13076e054a970c42110694b7e0fa8c12a5b74afc0fa8c00a57f4ad495f8d3925b6322a96ec77d03ad4b6e1e292d3807a054e0a981d6a57f48346428ca300620efc02592bf259f33ec1ba52bf882a3262906c3bf1b3f012c684c02f10d6075a67dc7d10e8e01c2677c04b10d53186025873d00e12ce61a78353121316fc04c822280af4afc1be8c03257e14fc2ab855906a60d4429081f100ae0d3c291801b0a4a00741328047069e0d4c11192b5121230cc6178c13185230046038c090b560d842b083bb0d12071c3088b13a41a161a484d2b525a61c040d384a719f64b3c1de86f30e021a741a781a703320d445c6890916722c4c24a8c611b3e120c09d4c61877a0d841a78353044615842c388330fa620d4210840318c234246e48cef049e4aee2d5882698c30ef42b085871072212496c8c95191e328c63e8483081e4aec63052d9805e432267dcd71191633ec6be802f24ff184413c86890c8249fc0ec52d38de61c0434e81a7094e4b649698d711afa0f1c3448b7ca5a71bcc0cc83bd16ee2df425692d2a5b31bcc380869d1866304c614868907762df296bc1f718054b562da83e8a5a743dc5bd52d18a56100a95dc54304f64aea967c1f31a454b361cb846f25971cd43ec52c9805e076295fcc03257e0e1c1ec81a7033207cc0a0486b90d601c2963c86b03ad4b162a1868921914b0e27c80b703214b063ea872ca52f037413b9296a57f010c02092b8a57b108406485f508b94aee30892a0a573069c0cc813aa56f15446e147ff88e21ffc3bd47378e6e1dea95ac35106a64ace2bb806303e1348e691868f0d16370a691cd1b0d12348a922c52b003607c2639c08b248a02aa61ec55707ae43ca601cc73187a044c60152b18efa076a8ffd1ff02ed4abe017855307864a92956c08b25571dec3a780aaa55310ac2ea52a78a8e4a72952c15303b50e462b08390a54701641d74ccd811e16d41f54caf811602aa639ccaf18e600e46018267226231cc01c92a318e6153466652a398e6300c13381daa5431a243204cc3864a293a657c0df01ba330c657929f869e0d4494ac0f30c5609921edc3db250f01041c345cd90821732659ccb3014d3346302823e9997188412f4cc7a3ea02aa65cc0890155300e6018c7299671d2c3bb4c03a50e32bc663827919a209ac6598277187a04dc601802f19961dec0eb8553090e32e2665d287195e331c13b8c3d04d632cc09b8c03005e1f3c6658cb90aa649ea665d287195e331c13b8c3d04f24a52663ccc70402332a93dc3c306ed332e665854724f632e494ec03d03b21dec3e783c106ed49ee665929d187a49ec01c9296a53b332c3798701090e334434e868914794a6e1e3858aa52f03fc86181d8a5270efc2b0804b072d331e6638cb925264a5c51e528580724a1294cd0c303b54a5e65981a7033204f43459295890e3342949c1a70de60664380813d090e1a828a4c3b70ac24522663c553007a076c3bd87cf199a436420a8cc6a52300f4929528f8ad60eba946c61901c211ba945c6f30e02) (ReplayFast.packedGroup 6 0x31ce0038541261a42e417886c50d963134635c29f067d30b631080e70542098a3a6c485090e1bc427d84ff0dfe13f420f874d185a35246a18d4d097a21ec2d48ba5175e322c25687e717661cd435282e725f2424467c4c2d800e30b464e873986be1ce443c4c2d86be21e43e588410fa21d443e390b1083200dc003854118e60f0493b8c928fc70fac04591488e9b107c00386f109f613fc37f84fd1b2636d46d38d59081a12f42a28037174a2ebc86c84ad0f8e2ecc3fb86a505ce4be48488d048e7300d42a387388e6732e490583788df3014c2b2839482e71cd439940078e9a363c6e085a9000e354c2058daf0df2368c25e8ced02e6371c3078471001a00141f587e306f105ce37c8da31b5e1d346c784bd000e354c6e08ced25f2340c0b98c6b054230b46504ced881616a43fd87350fca1f341f5800306f130b60b98c6b000e354c6d786f91b461d346c784bd1b82152c20585a9007a0de43e387cb21621fdc42083eb25f2023c6818ced0c42039c13182fd1a66248e36585d282e7001c6a98daf0df2368c3a68d8f097a370420585a90076037c1bc87c70fa242c43fb876107d64be407d80ff011e340c0b2817304ce33b492a8d328df337043a68d8f000e354c20584ff09fa0db488d8d030df231ac01d80dd25320de237cc4ff09fa0db488d8d031b5e37040038d530a961d346c7840b020e121423f8dc70c121b2461683710f9a2124321827919410e3602c9122800f001c6d193591b8e37043a68d8f12461be437884fb0dfe13f434e8daf0daa12f43648be9095a2f92003cdc126b2371c2a483670e9a363c2d48363124606a427f819b09fa446c2418d0318d6073430880dd04f636bc09d840f20ae4d5c42a885b1aea42c4413875f071a001c07f535789fe14049ab4c2d985a0ed46ba4aed95de26b426c8aeca6b3248c0d484ff0336140424084871b4604ec24a8d7526af01641e783aaa69f103486c52fd87b24a1a8e7c37b095e2e3a57dd0d9239e4bf23a6d35319da2bec6d1934d0e9a31ac24184851aa636bc6e3854f006e34743e5884119d637029a6c4ff09fa140420083ff00421d76299847e8e9b1024019935319da022427f84fd06d62bec6d1911b1a0603746d7817101561d343ae80faa5331f443b080ff04ee328257dd29918d6328457d8d331b821be4378810d1b5e1b6c365817513492bee6e0934d253231ac0868dc10a9a4d4c67685ab15f61d243a8874f215e211c3bd930d0ba64624178934ea6a713f42809351813216fc2034afb806a370449184fb0a024afc06493511aa6107422d83cb15f54d461b285ab0a9a21e439587d10f960bc43be88412312174c9a7c2670d8a0cfa9a5c62104c54a666e092990066037c07b8365124606a40cd813b092a35d407d92fb0eba0f3c3e688791aa54a660b88dae985b13fc28083b307860eac02c8c2c81f34a6407c534989fe13f49a152fb89fe13f428083a9075614ac00d8406a4ab0bf419d5183807a4bea68ec41721b12bee24a8d74845702dc11549238352066c4918afb02792f66208817113d52c7e33086d495f736bc68e81a909fe066c27e810d02262c7c5ec8afb2306371c329814124aa13645eb84b101062e2292aca010962020c4ee4afb89fe13f457d84d913612f669a584ff09fa2f6258fc1131a3a13ec27f8b1f15f9460e1428ca0963f06a437884fb09fe066c37f86a502822f7416c8b1f03ea0b425eccbd909b2280a491d25523064d246d786f11b8210242fa86f909fe068c27e91a72696174442287cf269e13640b8892317b231ac43c86d5090e354a9a7c4ff13354d2e27f84fd09ae13944fd525589f613fc54b5183a692460c92a84ff14fd495692a8d8f0826370292ac4fd0a020ffc20093510a4600546a98457070d460e0d484fb09fe066c280845b24aa4d2c5d393511aa6028c1ec918313f94d2e27f84fd269e2e949a9934b26ab06a40cd813aa6a7140427d808308b54d3e28084fb08b64d3c1ec93511aa54d3e0d4819b027636bc26a934ea6a310646e0525589f613fc27e898312f249544c0534f89fe13f427d8bd509c604344fd534d883636ba9a5cdaf09b204344f5525589aa36ba8c7d19706b943f638a918b231e17fa358c6b124aa43f29a4c2d509f613fc2808a99152e2a2c38a85dd0bfe214c3e190ff14c1465e8cb87bea68f0ecc0648460a3bb4774367534581d211fa9a1c36d22354d0602c83aaa67f1c7c8c3533d8d86058418a51af80c646ba99dc7210d491a9e38e86a6a6730b8c1685337a40e16126b8c3c10a8a35c2950c54325414cd602981e69917022c2088c8aa6671ebc17c5331a66209e413d8dcea663374c1478de4a65f1dcc0eb532d8a3611c23c2c74f0f094cae2b583aca65314cc110532785fa4532992c46f00160e5a991d2cb08d54c8614581daa63f1adc265531d8a8e075a98dc63b263317242c053178b7e10128f3d1e703ad4af62d4841307d24c5495e85cea62b022c20980a6a6270bc413253118ac601240f343e9811616a41f4530f8ac20efc0258394a61b16ac8a352318ac648c23c0c7810e590fa620983e8a26344c48c4530b88320dd2984c09701320c52838c67f20e14c1e291852108560eb4982c01b0805428e04585a90826428c1f453038f021dd2980c13b040a04f297fc7190a114bf601e81daa5f3038497c52fb8e72))) (q (q (ReplayFast.packedGroup 6 0x14042b185610d090e3e27e8501038e151c232838f0b4e0ffc204824b006a075c3bd87cf06ea10746ac4465806a151c997438f86ca42bc41391470c32183c1788d05185a3732125c3b325f60eec6bd404f8fc602241f28035000e151c0e385ab0ee214141258c5f009e0ecc23392fb18a6315c20e838f08363192027c50109fe0f845f9850518be1194620917918ae022401a84f106ca16ac2a381c703ae1dcc3ba90af0fa6209c397820f0c2e184c2c285f70bf21ba43c987f1045a49bc027839488cb0d942d58089006a151c0e384ff09e213f428081d70ee61dd485788270e5e083c30b86130b0a089c11485f90dd21fc48f68a8d08ca2a2a125c7710fc60f94003836b09fe13f488d934d18921024125841d18a5092e28280350a8e0d7c125837508cf12741db8c56849716ac0e387c70fa242bc413877d261a092c8c4438f86ca13fc27e8501150229f453f8467071e119488b47718fc60f9401a80070a8e13f42808839269a10041ff801b0a56448c3b881d70b5613ec280877b0eee1d3c42092bf1926173a3b8c5ab006a151c0e3841b083224bc2438dbb0f16367430783650ee24c72497c0350a8e071c69e84231a920d8499785ab215e209c98686190c1e0bc467c8c2d1abd20e63f18035000e151c204883902ca24ba41cc4090fc600d40038547107224be3c28cb890730f9441c87e2908f2f9c26c8bec9073001c20485ab006a151c27d8501108e173c2e985f5107210746a681d70ef61d3c3e792bf268e0dd2423c0350a8e4b74423483989f613f426f924b153d1f8e1f29353188a4d4c00380350a8e071c27e850119d21f8c9a6840107fe338c00d85a70a560d948918ce10ac21d343b9877b104e1f3c3078d1d19e2121c66e47e3a6a6001c20e8ce9006a151c66e874d0ef61f3c68e4797847e07cc11b474d806a4c72346d20706ed1a166bd9179199d19061428a3c8b630a8c1a145ad8ac6158463a91791919127627f850107660f141d5805917fd0f960cd81a30e9a0f946328c5b02fa1274248450589fe14042b18561188245e462b449d882231c400386f109f61bfc34e8689093a1414260837b0a0f27c426c8bb88a0b0f1c1dd8bff26ae315a260c9e509b22e6224ec4fb09fe13f45f18bd7176612ac1bd8b9287cb1d3461383e5093a141420880070de21bfc34e848309f6141c25e85ad09820dec5dc810d09b227c22d6c3c7077630849ab8d688a0f13ec27f84fd17c62ecc5eb837b09561302282cc270e9a0f9424e84110906001c34484fb09fe13f46d484bd0a0a2f548e78bae8a0b13fc27e84ad09622e241bd8ba4893b001c6cc85050d121272282c6f10dfe1a7224ec0070906361424e84c1078e0eec60e93571ac9130627d84fd17262e6426c810d13c9127627d84ff09fa0f2c6b2849517ae2f741bd84d51755109e90a8426884b146c2899324884713fc28085630ac232f48bc8d3c82e70d8c3f180e102e50f96613874d000e1bc427f86ff0a021a741f28d431abe1a242128423197a130425e849d1a920ecc1dd8d031a7a14b41d444c1997a06a427f86ff09fa24bc244911b19f20b4c09b8b25056a345224ec56303921a242a18363097a352468189f90c122c4a211cd5f0d122fd427f850122f234f41dd808309f613fc27884fd0a02108a212c0071abe1a24045836317ea1bfc378869d09f613fc27884fd0a02304401583c70b5a32f48bc8d3d07be108e5c38b9917262e3421284230a0e141426084bf093a126c88045ad878e357c344854309fe13f40e485630092161c41988390efe1ca4424923109120db488d8d0319f21824122864087cb1bfc3a686f10d3a309c00383e50d12354c63543e5800e0f942b185611a650f9600383c1006e151468e87c72162366467687c90e5e1f443a387d306be1bfc378869d09fe13f4635868d0d0a1a3c69284891a0614b42d6836d223634340e6882707ca33540fc92db186d0f961c484fb09fa43c437c84ad07ca2e3c09b83de8b5b2fe43bf800709fe13c42808d331b02072441385b50b5a16c443b87970752448c1e98047186e1614037912f03cd354e2a285150ac615846998489006e13fc27e850106da446c68e87cd109219046a9917919fa09e46464d53996209e463a4d3389fe140466a91791b0131ae01b854506be13fc27e8c6b1b3234743e390b119da12241b6911b1a1a07344138aa313f313ec28083e517a2136408689f89a0713fc27e934499db13fc27e851b0c12322c9a28da898d700dc2a28d1d0f9a212463584889943039c1314c6b8a8a13fc27e836d223603a423f86090c7619043648ca504f23412613c74d000e36246dd85430f1631ac6138d4d081a43643e4872f0d1249aa649c0c90bea117a613c0071b76150c37886ff0906367434e868919260f1c1dd8c2726ae35ba649c78b09fe140463984951ade45e49ab8cc9184e01248a94c7389fe13f42808bd7171a2f1c1bd83e3175531ae3c58001000a00dc0158d4d184e120c9ab8d9d1ade183c24a83bb25991e2e27f85010ac6158466491791add1d360cd81a30e9a319462d817d0f1631ba626c54721b91f8e25e92f88f17022c20880070a8216a43c58c5f0902314c01b90d90f8e1f443e590b10ea221043f1478b8b52001c25e8c8b0fd61f9c858878b0e6a20fc97c8c4918e631142a090b90d8a1b2c62682fd18d5) (ReplayFast.packedGroup 6 0x333a6c4c27b051e3bfa6c2cdf104f2384a6c0c193099d1cb639f872c9af7138c8964d758e3244b2670cbe71ce52fce5f98ce09ae31e941604d6f878a0efc7934d69807a4362331c6630702156a6b2ce5d082639426afc565073135660178c49077e012c8764d5382560b426a6d2d70ee5352672e905b0772419a2e6c5cd0eed350e2b293349a7b41cc206905a997f03bc65f4d3383620cac432480b90161eea692c0350f0a4afa001c0350f0a000a68ecde104ee385268bcd151c960ed47214d1587860ef48224d0da662378c13b8e1699e333c46ef4d05a19e0faa681c2fd055d33f601c81d699f311cc9324cf184ee384a676c28f13f11d96385876499d30bf41a04ce39e8e37cc1e28f2e99c33cdc736827b1df13376797840d1e7533560b08316995b01246564ccfa66237d265fc2ff04c5293623984888fb732fc52682d714d11e0e3c187db21e133263e98396998b00b46f54cc18606088265fc2d905ba290a65eca3f0b9228c265bc0e704c132d61df83c5208932c608982b0815b07ac16840a983d623f2001c0ad000602a2656c03119590f561ea8059265532b6037911910bd32ae31b82dd1fdd2966655832906362962655ca4f064629aa652c41908263ca264ed05f081a41da64bc0eb04c1324e02c83ac991b4cdc1ba4c89801a02aa63fc095043d0d7e1af90de80d700bc0354173839a05ca233c54508cd300e2a68c0298f700d48984c758a9643525fac1b517e912762a4849c98e700e494b476586461d92638c27b216931be1a990a898d700d40eb442580721092632c037269d1a9e1a786a69047071c4114c5f8ac635c262dc0371a39315e1a692c298a702dc8f7414f829e471a626c1b722413126017931c91fb048499c48f1864a4972476c1b12369228e0de91fc912f0704886487986be21e2438c35f10e1213e0e5884e8f8b1c643e244fd89fa425a44ac897112a23c418e88a2912b0c7c1958894912f23b447e8325112d311619e8c418686055418b49f98aa627e261dc0890b56083a61bc54f24f5309e33f92228ad3159c2b4870285bf09ac16f43db8aae0f6a610c66b057d307628492290851305e2398c1182ae133a602c06107552ffe0ce819502f92fe602e81aa97eb0d54889886897e72fcc13c82771d9d2fce74d828f1f912f9e5f38fdd051e3a825f3c27904ee3b7a035d2c700d52f763128262971b073c1b4857722152e1e40887fa964b2c9420a840b20512c9680e840f20352c4e18d831d13690a4e121829295f7177405987c10f7e1d5c3f9884d23820332546c5e90a7921fe38c887e951702cc2ee842893f300f457d48398dde1bdc36a47f18e361a723f1c4d523151e2e32d86a28ee306cc0bb472b836e496a37fc61104a11bc626c8ba48dd3125494641a38af6068c02745ad853609822c0c61f08fd068e0d181f501ee4d5228cc6210cc903e601c80f889f7186423244258506076a1c6c29f0cc907e625e932d1915068e2bd81f90346013a0fcc38d077613fc27e857b0a3232f42a281f906da446c658842506ee1f443b0804f199203740b880fa884b00f463a41f98a3232f42a2838d077607e46628495084a1fe439a87d50f9a0e5c0008376884b331428c8cbd09f63304212840b199d10961c68519092a32f42a284fb19820eec0fc83710f8e1f4c8588397084a00241f584bd1991146627d8cc1071a0eec37886ff0af60f649aa8483090e331434e8519092a31ca27dc57b009e33249a98cad071a0eec27d8cbd0a8a00ec1bb87d10ea2105c0b88cb889f703dc0d4819b07b204ea0d1c38d077603dc37884fb09fe066c0d186ff09fa15ec664817d02e227744f089df095a135c26089e70ca61a7228cc68919a9145e0ff813c8a031f6c3bd438d8af60e340274423a1862a021c6c0f726aa1f8c1e9858083f315ec2ae85630ac214043b8838d009e158c2b085010ee2108c65f85ad050607e437445018ac615842808839084615ec2d68277009d140603381a90336050421185610ac62a2c28089f91a65140654584230c42140414485ac8a03158c2b093490fe22a2c06f802d0846099c28b85190aba13fc280872b22f2448c3c58cb7008e007439e872904c6022417e8cac951715ec027483989fe140441c49f9851e16b2497c6530685108e211892f0b5a158c2b08771078e14342bd802f03b61dec3af874500e2002c545492f925e15842b189f89517013c540c03901fd27e69ab81f9197d108e211850d253a16b2497c57b009e06a40cd884781ee04f241cccfd22f232c23f8c4ff0a0233148bc8d688fc707d465f478b89fe14041d491230766011c038477189fe140460b917918091cae0f98cbe8dd313fc2808d1722f232d2342c77f0e7916b627f85010b59160627f850126811416024926888cb072c2a092ba87cb098418b424b908e284a027c24b009e30ea125c24b009e0f949a9800718f632742328c890906325c2828487195514162a086890c1e33ac97a849c88cb11946558037083616ac0448541078243541ba872b0f8e1f4417887f70ea230b40558c7f09be4be42428c9689e3170c2c0449d8d9218ea233c3c1241111961af8ceb21a621e21c7c02b2191092e652804f87ca0dac00384ff09fa151c01a87e3009e31bc1258465071e369c88d8483269a34146ac848508120dd46e687d104f21df4626446589fe)) (q (ReplayFast.packedGroup 6 0x13a29d4d15108d512d627b84f3096a4e6c3fb8802a74f4b2c9cd53a5900a1f621c8c4f909ee0e429d1c80509694e8604583e6a73f05c49cd8b8709d54e760b884eaa73713d427b80df08d94e661f390b1101d03a60748028a72f012c1c9408da15e0234108814b0e514a6e347929a80ef01dc85953958b520faa9c9c02b00dd4e46391915a820702dc0814d75837235d29c7c3510cea1c0a98bc099262d4e36031938ea70b0ce436e458d8b2a163429e405b80b607c27cdd385051e09e474c4da99f363e741df8dfc9adf4e346b78da8a71f15dc1d6538d9be237ac1db8deca7172f9c1dd8bf2a71329ec517863714f14e1e33d84a6a45f0c1491753859cd609ec77b53838c4a097a940c55125014e0627384db1365189e31386230e0512a633b87030c4e12a29bfc61d0c361c0a8aac6b9062d441605b91548cdf19c4337853c8eb31c5c4068759220946760da919ca6fb0b9c8db459d8b3a4cea9bdd31521820fa28ced19d01994de633a80a88b2f091415f458f8b1e165a9bbc3fb0869165e2cb910aa6eb1c6c36a40758ce6129a039c075000201ca91fc333247d1cce20c8732a6e715cc38153718ad216929b7d13902f94db60e78236a6d7453411b51bd83e646f296ac1b525a94da60de810d26d11606248858109154da60be8bff0a2e44e29b3c1b506b54d8e0da871726c54d960da936395f60d6a963c70f258d040e2f0926f020608b291dc1cf0a6214a491d50c38a62430a9b0ca2f14b60ca453d535f8bba4b5207ec5dd01f94bde602813a8f471884132418994564bdc51f41878312061c3d1418b8f7a1ee43d287ad03160afa9aec6530db94d6e86890e5218d46f60fa81388f5f198436e478f8ca61fc217dc78f22221ebc3dc82fb030e467a0d1c22b24de040e3f98794800f068c00340fd8e2e46f41ab40058206001407e5353838e012439bc73703a947061b4935296872d0c8e053598e2a1c2c5b9535793a22dbc26f8b66a6ab2f845f684df141949ee016927aa66b154c99a44758cee11d25b5c70f16d547162f091c4986f00c461b52838a9a31aa6e3c6bb1b8d369e33b8da69aa719fc6a9449989ea1262213c4f9084d2e4606f928293c72e5c5c884d913c54d4e2b7853c8a0f141c5d9534f8b6e0ffa966ca5d259a265a9a6c19d099d464640887ca8993025c26481628bfb1c548c885fc9403280494e534994b621fc53a5347822604fa63ac41918e94d162b7842f0be54b568cf8a01a3262802047c08f25a94ce678b840d1e35499e017926700d94cde2a39080a66b152c2a28f46a667151c2a6855320b54cc63088642a65f183c321532d809201aa995d09902814c9601c8dd8a5f715340ed52f58a96050a32fc65f0ab54b7696b8a5aa147152485151978e2e465c8d05229a45249ba96bc995063a2942966c31d14a54b1e2bf85fea587052426c8770a53b1c5c1ae52998aa649da94bd193233d280638b85fc937f26fc90c8a00968b0da41b383de96872d0c18f832b13892d0e5a1831d1421271e5a2831f0656271a5a2ca15063a2d128fec6fd23f949ae3e19056a09b06740d2809b21311e8e3d18c208f670d2433582d9048621dc3d487b3209330840c5c18b05f121ee824887b0836105c8264831848620c43d788f0a4d3014c0f4525d822a060a3d1d3330f45496e3b0883c8ed70cb43b5524b95ba0b64586522389ae273a90acea71f4e09dc782520b810643e26bdc7191af5481e91485089abf014c6af43a7874e01928fec42f244147be0748488a3db4394616848a965f0c8459751cf98ae1f028e3d01508323fe21acc71306b147064e88b31064a2dba8dac4d916a5462e73a827b1e0145be310826096d71c443898b6aa29309e4751513d81760192572cae915ce135c5725131a2620f041e38e28a263407c1e18e3296d30cb45ba49d78aaa3942495c56f075124360e190f6920f275c26c8b688c5718843154903921a241c49584ad120524364868936925712c4483492789562802486c92b09562432483c927095e241a5a4c4b1095a2d22897c4e709be2eba655c329195544b619383291429284e19383291425448e07782ff04b944862dc821ea237090c90c5113812a06aa876c0832169437e24584910c3e199286ec36d06ce1222315c62b091d435689e8664a19f045c169476b8d56137c0a4876a917f16e410e48bd917e22f429e50c3803e0eb285ac11305d204fa854c07f02420b8c859509783821bbc87b505783620c9c1ac502d8162288a79dc52d0a6617ca3b5c1770ed6452a79bc41124dd3ca6794898d063a28aa794c3270636264277cc66500bd31fe1888c7f06253a6e74d82d288eb11d42524e9b833a0c5a736c6f70dde1b62728c5670b492a362f68a8c9c2b26841958aae9c2740b420690209b9b0cb44c94dc788f230426e0d2211926225a6dac2ef1b6936ee25284a102520eb2315c1d306da18ac29e4db58dde1bf42d186a491b3235c46c853c91a7233c469853c9b5f36bc55484ab153536be25884af152d36a679a83b91e59369e23a913e9b47055c0be4941836625026bdc1b9064e35ea3f7c091043d053e0a787ef18a5367635581490d9e1dac0bb4d998656267a6c9c65d10711ac633584f50d61363e05189949b1304ac1694d0d97ce2fcc1df8cce8d630d2c3584ce1a2de14225f3cbe719c236247a44ccf9a1a) (ReplayFast.packedGroup 6 0x121c2418fd9001e3f421cbc38508363a7c1eb83b30a2a106c2438fd91faa152400784831fa1003e24a856106c21a24307846f001e002c1cb87d90fa61f544248833105213c431d45158826106c20488ab1f963f1423dd30708560e1c009801525a20eb21c2c4090836104c1c2801508f622ac3ff838688df183c2b08549092a1a2423787f90fee1cbc42a931a88f70e1400a841b081214547ec855909020e1c23d87611fa1145620d84090a92145423d85571dfa3f5414788230ac21de43ba88490e5e0eec34488648a2b106c45743858826106c1c2852b148214542408fcb1fb2206450d48af80960ef477e854912dd20661e58a571031145628a841b1fa1145652083850a4614ac209841b08121d841c380130a2a3f141d6842b1f95145606f83650066012c1de85148ec3037c1b2803307660f2c7e2804b0a2b1254457851d0a2a0e5c3ee87610e8e004407d809d00d922be06f80330096125423788af1001295e009842b07592906204841b070a148c23dd2fd1c210e1620d8409070a4bf470884090836104c23d8fcb1fa2100c2408fd90856286e2a48fc5077a012c77e896f851e208c933877b014623de3af800488f70e14209841b0812037c7e5840508064bf425d8421085638447e2846d80960ef424a93b508d90e1620d85591fb20d9c1c2852908f600a4023837d0aae104c20d84091dfa208c3b987d31f963f543ff840307764b823ffcfcb260e3f1223dc5590826106c20480d708f6104c20d84091f963bf47ec8fd1080a183c41184bb0ffd11ee23d84051f9522ce1478c7a915f1d843a380fb014601b2455c3cb1f89219698c86448f6709e4145828f1d2d1e063c0827705123ef23c0cec504e23a923b6c67526f91cde18e91a08dff44d433246af84863e9a27fc4ff23e518f617f82648847154499043458aa6316a074c03f01d10c8e05992111515052e191814a85f7086c048911285eb23e447b802885e707d46a942b58b22166429e42a39f363f0c13b8eca84af154c2a38ff884a3152c2a2854f210109369248aac849307449b642458b3e1c8417286a483c3095c16540dd810604fa05acc85048a02d492280350492313c06e8cf519960a3c21140dd80ae0d4413b80dd03c228a2124cc85006a491405a824500ae07241a78351244a33d406e81e1115e28a4124826b1a2208040ff8d4f181a01243c0923083c30724126824303be22ac39b40dd86a20d4c50b8243143102d61338c85006a07549228351056a290c1a98a1903c233d41338245190a0d3c3b987770efe42c442080b500160374627825119b2453410e8d3f1aaa169c3d9854d07d246ac9ca85cf04560c7c35582fa84a30ad40f08cf5048a015c1798d27054607a42b18d4f040603e60d38199028102d63b98799190a00d49228351056a290c45783531432078467a8267048a015c0e48bf7068a09449a987290dfe14443578615181a014c05a80511ab634e40ff8d1105ea336417980f91a4e0aa462742f58ee642c41a78353229a087469f8d550a560fa421083d3192503e63bc87ab05ea08a416f871310ee03e40b5876c856b078467a8057056a0ba468841e184ce0914642805703920d3c1a88353252a351401a836510ca313c14c829d25ce0a846888d270c1214cc6ad821d0aa2075466c87730ef22124459863d03c2287231ec31f05b618f2459c35114860c74085898e90cb099c211c351069e4a546a28c85006a037c21181d4848b321402b81c9069e0d441a98865048a313c01c9245143622cc0ef896f04ce07543b9872901ba037c67a92951a8925be1228c4f190a0d3c51582771b1509164328c8500ae07241a7835106a6286c45981df248a00d44b79225145633d4122826b0e5234443b9820125da075a4b7c865069e293c0d3819912de0b6c93c8a5692df0d3c688820105d60a9c6a78a570d12356a432c34f06a229021eac42b07a921862a6878d25051ece1a7914d082634fa3d0c5630b091e6e1a783510532097232ac65527791b362d585d28397072c044872888e310741ed42bd8aa235ac99742918c1e11c20c7c553078649da0c5c54725b1061e6a681d682970b64121866b0d5a1c1c31b87a10f362184436829305221a443668541030e1ec447882f9029600e40eb877b0ebe03ea0c3c6370d5a1c1c12182d90f4221b436686cf0cd6218434885410f360a4c148803901ee062c0c388650ea61e9415e8c210ac6063408b818f02321ecc2fb904912de29923adc75b01f525be0e090f702761c94033807f019a25ba824c4e5096203ec92d8584830f0b6412181868f431e843d69048a7a719cc25053d18cae192429e53cf8ad60ea230fc61f227d056e0af815aa79b048c0dd813aa323464427553cb8d7614f41fc84d0a79313dc21c89eaa78f187430f8c10a78b0584361831290eb21d43e1835aa78719cc87753c190ce1a42853d0a72741056e0ad8028a77f0bb409f53bd8e360bb435053bb8d7611f49dc853c88fb11f433b8dbaa7730fcc26544d382c2134a35dc6bb0d7e14f29dbc473175d4ed69658392a75b153c9d653b38efa4a0a9d8d3a102e21f9c40984ea90131df440453af88e62e821afc3910fa60d7a9d0c4f909ea4e829d6c37722a24eae30784f509ee11aa5c3c4f509ee183c9d48b8708d54ea627a84f327550de627a84f70c1e4ea41bc53ab8d92)))) (q (q (q (ReplayFast.packedGroup 6 0x2d16448831d11612bee38b81b515f623b2592c1b52539225642888a70892113c44a48bd8dee1b6a44ac9390a76074c2948537039e14c40e8915b0a161c1437586ef046e067c18b8895110a231446a88b726ca22f2124c1d303a20c3c188819f0dee0922428c8a7118608ec428493d836a4d7a428c23910a24cfc44280a31121214642888d492771bac8ad4851927624e444288c511b602cc384925110a2214c3f987c323620f8c4658873116222dc18f93669277172446d4939818a17c412449378dda456a499c38710f524b621d823e923b113c11f4913a06e3c7c13c8fb69223137c8f94115822a0aaa481c4df235523ce27191d290e7058443945eb8bd608da478c713233923be0de817c91d7055419e81828b1f009c32986f50b1e1fc2474cb9b13c2137c5c748e7a35e23966a691b682ff0cdc0bf48dd8ac6151c2c348c98dfa1bbc34e48bb8e1a47741ab48a1865227ca44fc4e510fd226601386bd0d821632446c1b3036206bc4b6487383a60744361831690db009c0d280bf01860504074813c90631c5c8c747b38f6638a41df901e8f670ee41db8e328f632bec94e47718a9e0dda3b1c3bf1fe11cb670e83b71c451c2e1dc83c51ffd1b3e20f845c8cdb1c842cf869e8a73080c3c54535901a472c434452f878a3e7a293c721047d125e2d1878a891f00c4967406d809601b222bcc9d0832104c827436d964a384a1b5c72d00e10da63ab880c86cf0cdc38e91e086b30ca416e87c4852707c41034145829a4512013cf2f06ce0db4836814506b24e4445084890916123c6d1862f01ee239449c832d004e227c49682930ed221cc8d587b2852747cc3d94027828a0d649c883691266368c49c906d1142123c472832d06da0d9c24580f7091218bc29c802706d6134c26588ef04c645dc474824311e21ec43ce829305aa167c8a14369828a0d649c88da31272123c47288bb20da228446484f70a72009c1b5836d11ba1c241b484d3099623bc13186a922ee23a4336883086d305141ac93911b4624e438488dd20da228424788e5065a0db41b384890c5e22ec46484f7113e24b40a486ab228221cc43687b7092e20b21acc35906ce0db4089848a86b305141ac90a511c90d6646483690cd20514836836706da1224852862f1142240c0418b450af6168449d87b303620c9c16e93c106b10da60a290a5126d051646485390a4e14d429784ad11b22324255906d028a3e6c44c4145828a363c3d983271b46123c4734145919212ac1b3836d028a368c244848b0c5e03dc1b48911028a0db41b384890c5e122c07b836909b205243b8910f103a368c0d9912b127a115c446844b014624721b4c4d903661c2c6ce4145a1ba051438c87b2828b123c32988c909560d9c1b6848b06d205142728f9b12210da6464836706d6107c1b48912828b03dc317836b06da134c90e84cb185a051435491770ee21d8c3b487ad10e61b3c47388f3244e23aa852c36d06ce122c08984890a72149c852506d86ce0db4086848a82f706ec0bd9053833a04f27cdc0831f35411e2d186a2a08b0bbc06e503f8e1a4672247c36706da123a6c7c32b0f6522ee1a388ba92430e2c8e248dd8bba177c4908d8f11b90da681f841908260da281fd045081a411a1b4c36706d20dac1b6903ea08b0d9c1b4836d20a612548225061881a40ba823c36906d60db4836849520c1123e32d848ea07f411c24a903ea3ff47fc9b34499868e12643e088eca3e706c40a48176a3571aac38686cea3433f3c2068fc2a3071a2c847513585520d0a166c6750599319685887c718c9123e089848ea227055418750d18aa6460a852c50b27221992824c02f0a9a1e340eb4fd18b52102c2e742458cea0912498c0c9047d22ae14288aa90bf152c2e790d310bd23e637a86eb0d4122962b29268898713540a74497892e130a44fc89f126222923d9c36706d6107c43d88f88f031ecc3c04fcb9e8a09dc7ec493b9f9624dc38a893a9f971c3c3888932926324c449c4fbd8dd6132a498c4d91261227e44f84df09ca24b244fc8a109ae227a7cdc5a316893cbe1b4836d1d2f048c2514da38ca643726c7c5f106d20dac06284349b17415471f83bf20811b7e06286de9b1308ec10f4d6b85ce48122fec5c90bf9340e68182b099bb06ec9204ca5994a33726adc1bb1b4535566aa828b0f0135566aa8e7704ea39926aac273051a3c0a6a7c2d11a9b15cc33f92a299c306cc26c8ce09a8b10646de4d3f812e101a69cc5730ce64a8a23dc41d08f50a8e7cd82a29a4f154c9694d118cea498a67ac52325bd3366093885499971bf437786a4991b4ccc99a8f2f0a823cb2328c6470ca214f2642c7750a264b8a62dc6ed0949313e004820e984314ac2034c0d8116029a5fbc369073e369c29e4a8196aa12b45a84a578a8a158c6464a419e221a2478a4a1b81b22a024b7c08f214a213a457c1711ce522ae2a992a490cb048c42ac673094920a633f8d8885470a8c79847898f124c32234c04b06ca1f4c39484692525206699192928fff15dc0f990d103e1003e20c800f08363efa3fccd8f12a51f562158c0488b7116c11e84588ec310ac9c64515813216fc10f44f1a7461f62237c093085a10021cbc52d0a4a16921c2c4bb262d003e20d8409072e003c237841b070a3a7a237d0f30aae3f52007c515070a106c74f83bb0a82) (ReplayFast.packedGroup 6 0x12c448b4887916e01ac18c88cf10e713848e9486b85f210ec0084715a24e4a0a334c28f1d2914a6624802f10d5053617c80110a5211140a68889111612c42208886829b01ac008826705f214a42228319049202c438a81b71162474c8cd87c10eae0334033806b08761104334812321f20cec1788873029a227426a889a9163004447d8441096223d238ac445119d14a617c80110b3e111444288cf116e073e0db8249016201ac18c81cf23361f043ab80cd00ce0bbc10344bf8376469c086905289371c542ff42cd8b92280215dc1af0ed5071623984a28023092400885f5059905360a6806b063213648e988b6829b22c443988ca8023221429488cf0022231403583190492224445b919b23a6028c3e087b909b202843ab87f32222247440640118a52221445b88cf118a0924035831923361f043ab880d00561ee488887f323a6178493791c504564414208808b002212fc48e4011877a012c1b1806700d60c648cd87c30f721c640db84f3049202c41a681c510ee126c87887dd0fae00443f28ccd029a0aec39d491da4de471411583bd199a1fac3a392da8a6f21ec4614529923a14dc01184030a52006446a88c308a624ca48ec249044a2472836c82902752fe60308bf8a09f1c548d1504d8ca61c6c2cb4e1385ba384a7ffc15102f905fe0aa817e8ae3098c02f400783ba15c42b680069f373c9413d8ef49df3030c0144e0985c2481233bc15723e103fe2508c270cee0982000c001001603fa6aac0650051327687b8195246517f627085fc8f074634963458b8f0622922c4c58b0a1a16225a2c02d00e115be2b793728ca307dc11b4027804e1942074c02701d10ad601382b4951b009c9e84935804e4eea494c02727951aee01386ba82b7009c0ad4151804e0542337c0270cdd1636013858c924b009c995490b804e4132481c02715192406013927491b3009c93048d7804e48d22f7c0270bdd22b6013911e912b009c8b44575804e15d2441c02722492166013910a9053009c84c47ff804e426a014c027005114f6013853c8f5b009c85f85bd27a11e6e36485d08a37146c4404737807214c2371c43b11851abe85b833e8cd319a44858905095a2402334c669096212ac4944669926a12bc492463d8ce64cea046c525011918ae18c8d5480c7018c3ff447d8a5a11f22cbc6b70da911ee08c8596884703bc31e42f7806a108a0f0c547084901de08f8076824b04940f042b98e324d6215bc3cb08f50ab6073879a8183009c112824901810236296862a80d747ec035850b0119082e38f9106836709c473d406b80d6074c0e8808d22d63272035c8cf112206cc0e981d1011a45ac4588147055a01ac0e981d1011a45ac4588ef505ee09240e78ee7044e08a410588ad116e13cc124834d03a6073c38c919b0f821ee40c88f9b1059082e1248227045213cc1a686e280d7233c44881b303a60744046916b1162051c156820b00d6224445b824923361ee48889105118a23cc21e88c280d7032427981d303a202348b588b104920d3411482270cd222b40ef88b70e32466c15c87c103220adc7d3807f040238247dc854700d519a6124822703a6073c2798249069a22dc8cd87c10322045c17182ca8417233c44881b303a60744046916b1162051c15682490416221417c85f50d5e19a405188611f7519a61248229110a02c4279834d05ee19a445686e385721c6445b466989e609241a681d3039e20a446388b70e32466c7ff87b90cd2235a357c5f5110a22440e780a310c23d92298c2790c224a02156c8cf055a074c0e8808d22d60924298823d116e224446a8b450e6e23cc3dc88c3222208ac21e88c48a63074c0e8808d22d6092445b8891110a2d140a380b123361b8c3dc42f984920b36112823e855b074c0e8808d22d622c208ac31b0d5d023612481d3116e236c44a8115112223b43e087bb0ed21fcc42c808d059a22a415582ad01ee18bc48188cb10e622c48b984e709ca230c4678487083e10e41f0926f11890b3645b88db112a0454448808d11da1eec42c81d3039e017c77c862f059a240c45688cb0d5e21cc458408d91da1eec42c87b90f5a14ec0e985290a6e14c40e881ff04020ba4454808d116221cc18888cb0dea1aa437584df1206452c317869d11b1045646d8895116e1c3482788b1022a0b540ff820106ae1ee43d6808d05d222a2046c6ad110641b412481d3038a073c0e882431f063bd47a78fb905f2382410581df189200bc0468772822b413c45888db112a22dc0e981cf022a22a477c86af059a22b208ac1d302291abe16b86aea0db0b8c456504f83a607448894895916e074c0e8889506560c3c0aa88909df314ec0e9852904ce3be27ffc1d3039e0b941664895912a22da7cdc667219d19a6334882c914f00dc65c48518fe64712124c851119e229c11c82489e03048c03a4e758ca61a8a6c7ce7504da3c0249cc37b083d092645b8f9b114e24e4428823b08c2117c44288a7127223142ee81b90e2a09248cd87c10f7e1d5c3f9884d21d62a2c2ff8067071215ec1bd83de8493229c18c8d8f049222c418d925d11513e7e33093849f37229c11d88d48577045c87c42b985ee0ae415d91009e5f455419d4e13836a20c26d1c0b32339225618f88b090a32144228936911291ec60da87170f6136762bf91969b1f0c641248c9d916e)) (q (ReplayFast.packedGroup 6 0x21ea8e4c10d0b6123a647491c913ce13645ca538580d606040c1803f02a10c460ad84cc86170c2c077826482b30c540ac8afd062146360ad918c859f0d0c1a08255059d4e0e26e84d916f54dfe5bb937f16f912a625493870a794cbe33d8578824f049c997537f895a2dea415c66f10554df61a781aaa6e7194c9ba406180c2048c1d853718a560ec20b1c31102c54db614f8518a6d346d41a0536584ce0cea656c55319594d7e414802901c604f22dec5bd04394d662ac8386a6a72dec5bf89d909ca4cd65bd91d3168d4cce38e86d6a663127c2454cc1812a3302997c47709454cae388870717d94bd62a7855325ea3d2a867c5550da2433a991c3170d7a1b0298dc555219a1992503c2550681092e12584e509ae281a852c6fd0dde1a825b6c34f0e0642945b64109821200a27f7c6f526350bee7f782faa6430a94332522389ca488a98dc5c10cf94c660758afc99ab1b0c66a52d9809e0ec259bcb3716224b645735307809e0eba973c67d0e054b8e78a8ef304f6399a970c8d702754aae78992ab1d650b3e17082ce81ff061407f52df85d204e25b6c6bd0a7913fe27f867b0a792c265848b6c9e4f4b7c79383bb1e594b7e1e083b51e691a163428070a5b3052c5cc46c18d8214f26edcddb1d92377c1dc8ecc9bb74b641e283b71bb54b666ec83bf1d8d19f633e86790a794b4e112824906a6084c181882903554b460ad84d091932a3446445bb8b761c0a965c2a506854aae13b8faea54b1c3c3888b968d331a5434c8702a503476c8d2833a8c4b1894849527786060cea7f7c303035504e60cb81a51f3604e2725c091018d37fe1e08fe09b533fbc347868b207535266a4901f077640626a4c3b50782409a605c0b518160f146984cb59a9232d472183b71c9514be6d492770a5e37fa93bc3b70772380a3d9c7b324ee40627f7cfef0d123faa93cc71b0dad49de81383c51c5549d67f7828f1d4d49a632782b08b1330dc34485890f91220e3378882a4cf10d422f52619e420f146f4525d850e3c9292dc1510355494e0738028a4932bdc4da8b030bba465a497c65b125d1eb63d68a8ca48b12042514b0985b22c22514c7db145228b4920c2db147925364a8894d05b62582674c34319d20aba91ac15b099d48c635d84caa45315440c341d5a5560752913c171201547868f0914ca1cf4a0c3cdd0e70f3548762a685511dc11e1601a87851819484e3ff84a2981b00d46065211a74a12ca902c805096536ee3398dbaa3e716a443051f193da28f2659ca8d196534162d48d04a3d7025c04990bca3c349949a84afd8c4a0982203c5bb080d27ce36585d091332a7453d84ab155520ae1a788990e05147e04589f2801b15242d48363097a183c415851f0fca1cd400649ed93da12c42578afca3bb056c1fa809aa3973c3c0b88e6694e336bc53c8a71095a29d28e4c4e509ae277a8dac15d02b200a28d1c4ab1469463e2558ad48b131cbc2c4518d812e10128c5d22923bd45ce0cb91c8a2d30d4409081aa988331041884d1185ce34428a5c0bf017211827cdc105021e03023c0c7811f3639a28a4c1130cb60ac28a2c4732771450617e90e4a25748cc893c6ed21ed44960e0911f824604f26b4c5531ad144660608236a22708bc28a509d8a864272885cd3704f233ca883c09503550bae32d859f05d61a8a87dca7714da172453d50f185de04fa5fcc403080216ec267449b816606dc3aa884d2426126a027c04f17f115be027856ea1bb013c9c14cdd809e337217dc04f05f512a602784a897bb013c5ee50cf809e4dc2313c04f0c4d4336027937e80b7013c02d50bf809e4e3a85ec04f219915a602785688d4f013c3534625809e1892076c04f01d942ee02791ea90df013c4374883809e220a855c04f217d429602790faa137013c85e5099809e42ea071c04f01c51c0e02787028357013c0d54ce183762ffc09e4ccd883602aa659c66f0d412ed60278bf90759282e2df8099083a100a3d6c04f0b721eb2444ca0b1111040601a80331ccd036e06d816702012b8e28a91a4940315141bb49f3a31200d465949ed95ce12b457149338aca209a0d0c7750e5e0682129c61904a524760a48ce0922f12541c948ff895a28f2282c02f0a09211e01792532232211a47dc419253123161e18d26908f00bc67741a9806e0dda0cdc3bb11fd013e46281a90336211c47d804e83c30784002c77b0ebe05c4002491583ba081a0fcd0b10fee07e200fc01f09ca135c4d948ff892a236c965928c91f723140d4819b0406050247ac4c1172514a6024852891b712548784291946e28e426b8a3e801b4e5400682909197154413c9330918b080402780f70352066c0ff813a916301245a2489da36a272a44dc4870da9222e4448bbb175e137c4f74889910e27cc26b89ec910f13642728bb4910b1d145a2486b8ca6458a169c2d105a60b8413146e389c221fa32cd18b051e4522325c113277d134e2708d7486e31964325853c85f302fc06188d681ff03fc09384a285eb1a241e083710f9a1f24424872f215505360b086c3267a0c4c28a818509a5007e4da84df16010046442814d115201ac00f8339112209240088225047e028c37141cf8e4a456a00fc01f11b50096175878a803f004400f844105f1007e0088025003e008c00c886b110a0be42228605110e0bd447f8915039e) (ReplayFast.packedGroup 6 0x3ecc69389caa863242c09d542f82de39ca997c3a5265d50b605a83c3078230a2885d10b190550ae2068fcea8530a241458ecaa84f02d46938c8291770c7c45d54258ac6061aa11c6891a613ece78b8fb304f2408aa10cf1f1a4e407286ed0dd25394abe09184a509ff1bb427f51939c623c7c957901c89ff1bd437e84fe9227424c130811d0275132659a891281e303c42644de59bea09d46f250dda32617ea128ce73051a3d220acc15904be3cec86e4159862a05640cf8f3b280506a612881a882c7129c0e286f502c53a6674c942328413a661448e989f2b022c7ca542384ee4a647d954219cd24a6475b4e9984e24a6474c4b35966a3d141388fd8a7c31bd437e870109fd4d4e78f81711cd14b3e9f09352a2b304348ac50d3a1a6173a925c4170836390a8c5c03100924b3a5bad24b16e92e6650e91c514bd2b4e5698ae6968f2d1c5be82dd15bd2b4e5cc82dd169920ee024856310751d8e3b18cb495672574051899e93532b6456e89a915a6462c5594b0985ae2c62561cb09147a2b6416d8ac2a83f2ee42578ba6a83b299455482db14912c9e02781ab012200a2584cb0905ae0b7459340659052019233ec67d236d506e5ac8b0715a1441e0489106827304e411b541994622a1c16e8a5ca60b039c5ee4d8b8ff229b23b1c41b0832362a396c3a9075614ac982470b8ec61c2c39654179c4e0f0c7fe54158cc243a234fc86b0d3d40b611d8514825343ac81680cc818704a4061478d8b561e32a09c4191c7d0e9e1458ffc8187030c1d353dba0b24f6a3b1cff90ec6386a869d0d306e93bde77b9411882e10648084a6394be28746298a62a81f264c0518950a81b4224810841b2039502e26f8be2a8131814103483b90761612a03c64d0cba14f2a02d4051ff20f1c70d540587820f0c71153e7882a3c3a77bcffb08363fda3c6c54d0f1a076a6aacef704de3cc2599cfa91e0e09e47fe4883a7ce220c70d479b8a9a1e6c0eb409b8136242c6aa45cd8b9a075a4e3c9c7166519063458640980b4e3460254039626098230fcd271fc112a609184ff09521bf430f91c0a8030f1c71c406180c20f7a9ffc04312494ff61338342a7f715ac21a53f986860c4a9fbc5ab10c144ee0cb913aa7eb15ac98353f3853a495210bc217046d4dae2f886df018a4daa602cd53075230142b982d0a7e317c40628236a7df4a542464f2b842a3caa9f6c7030ade1a029f5c5450a964052902cb1304c919163e68689240918fe32285110c7d4fa61199120a7cf0f0c1da8e1ca7cb03bc18a5275a4ea3c128bfcb1304c52fae94e835d16d62faa599d17f16660c945ba5059a0b22d3c19689c8a7c712b453051e7a4ca479a9f0cb7f168e0cac4ec505986520c9c4f34f2b818217aa4d6c9ad1e553efe0ad840095e315448404305860a0cf24d6d05904f23efa450c8a115a226b41958af093970a2c1388fc28f032c4c2ba462b8c561e02450c8a116b60cb44e548a1864e22828f4cea11e4145fe4e389d49fdf1bbc11b4f3d8dfa3fba77dc52122fd2c4e0758b12982f1bd460b4a35895e28d2737c54723d2075a13dce6f1e7a09ec77d53cb8b760ffa9bed16f0c4203bc075937d04bd479e608833e91bb3cec86645bb8b6e16ea300c8dd0a8e479a254c60109514eee20c8d1ea6df4eec52d532b832e10d2973c35125cd088e183822304c9281e1588a07055d1a7637a86eb0d394c6622c8435262e4f144844fb98dfa1bdc316890288f311e491849f1977e2d6419589f09d433ee414482711d413ee67dc82771d81294e5448a831462265c3b28a528497140c125458987821622169c12105a521b60cb886c8a3b106428e5289834e4c6206dc03301b547fe2a686cc910f138c44346518be21942399c0370e650236299808ca28b1c3c9954e818d7e45122d6c6210b590c2e314830a800f0774003485f835e47fa24cc4df093114762d5885e88d314742344db183764dba5cdc28905163ad25b7d3cb14d12a7654e8a6094ff2a0c2568a7e96d33a0413b8f5095032a045ac4b058122025485e42e185c246da56bcad7160a0ca419589b4966b0a2c13a8efc96632da44ea4b0595b20cb44e84ad794222dbc1938b0495930b2c16881d30cf9130e5598ac915ae2b642618ad2960f0b7416c8b0691070ef47f840279106009c9444b1381de06aa587c417083236c21f2c02102ba0f92566c41320050416082813c938b27145668ad906422cc2566cb13064e2b324e2c9d1162627124f2cadf16fa2cd45bf814b161d26e64dc89e48e0f1c1c31b8690966f2cdc5cd418b831638c29efc7ff0949147e209851e9373270c4f3814b13714f7620c840d1ca503b624580ed0b014f6e4d58acf06562ba20c5d0331e3e062c81253d994b629e416e8a2ea7af29e452d82db148913fe27f8702a77b28fc9de8a2ca7a329640c44dcd866a1ae49e8435786ae373453546db8e3a1b6a6cccd9914c91ece6b78ddb05121eca200c09708014f5653584e114b94f463309332a797268c1958ab0a5e30c74978478f8ca61e3c37a9332a77b0cac4c6514985da45226cccd9915552a764cd832b15394eee53d832b13290d5e19483271349043e38983568213043c08453b99c660eec71553b584c23cbe7978342a6d305449b453a58836404a003c057000d23fe51c88ff14694e8e35588baa71f15bc9835387a22a))) (q (q (ReplayFast.packedGroup 6 0x2a9a2e2c55914c1029622a8589049a0dec11e85ed014a0a9488e8d99206902962c4837b049a121c1bf84550bda02048dc81bf227245a409d811d0b5a0b54317823d208a2db40528aee8b1309342438081037e44e41bf837b0902194c33090b723b2469c04091b9037e44e48b4813b023a16b416a862f047a162454180a594722a9c313813b022e46e489c916924da171c2e28aa914ca2a7c46788cd11a2292454b899f16d60d1c0d8905709ea0524836866b0f7a1f0404287a510c60644052800f08f6495c34882470ac6013488b46279e863b6413b8fd68b1308f42c48b6b17c62ee22c4c1bf010204ec08b91b9227245a4936858915de2d5458b89ef174e2ebc0d8905702921ef43e087a522362cec8ab915525a6110c55c8c57174516264cf84dd153d093624380812272469c3138589090e0dec240824d24ca0bbc2818081237206fc89c9169027604742d68a151d32099c15289c7206a3c7c7db90311d7e038463d424d8c4e1624243837b05de140c2f68081237206fc89c813b24da0b543178e99054a09345ac8bb3177e27c49d1424d8a0617b44e785030bda08f41268ed902de40d274cc1bf22d204742d68a3d16db0d5c1a18e988c4f121c0409139234e189a44ec5031139189e2c486610ca628f424380812272120485b837b05aa189c43f8a688c4f140c28386271af6515a530c2ef0cc92276a2c85068b130ba4530837b0a06121c04091390d0615643329103037e469c93682d5113a1622530c6830a06121c04081bf227249b41bd82d50902198485b8589234e227647f84ad0de212b4388868314c2413c44e882524d62d42530c503139f21fc4ea489d9af62982378c89d0de227aa44ec4e309aa27ea313d1a70a06227427189ce8b1306fc936823d095a2a62162c491021a0b1438e82e9098f1b7419d86b90da90b1616291c909210c26237840121590b1624882e90766114c220844b021a041c09b84c7055a17d43038603260a28ac87a82c50bda4f2c381887b061222847cb9035203a147471844c7892204dc083810d0896114c17485f50766004424485a105de0b8c1ef86070c06156c263847322ea127c2f68b6d27a21622263c5f5098e11fc2f686271f2a1622263d3c5287e131ca1c8fcaa87f21ec5294589a03a40dc718858920654f7e11892d2a70f458c35350f5a1ea0b149e25223a89a28f2483d223120d4cbe1f9853ca473106476e522d88323a2257ece43082638ea519c02108ee4f7a07fcc2701fd28aea1f8afc829f053c4d9c9b31471053e5198a31142e28dc0a78a2a97f32fe426649d593aa274425689cca04b02c405b89569f97189c9f64e119ffa09e47d44def9bde396c13c8e109f6b333c5f38bf3258a3f2a5e1c4f309ee13e45e14a15a45a28545df407b80f641b27d5cfe91e1e09c47d54d2d800e07c25f7c0f5032604f2233c68f08cd28462bb83de911334b42f6c5ed111227bc50884db140928569168a1509c62fba0cdcfb720624094819819b1ec5222e2648fb511152c1658288d69f37065c0d28f9b0279422e78f8fb704d63fa25cdd08b17360a0413e8f44939f274426a89ce9d333afc78f82771f6d20ae74c9352874f09f41d345958b2a20aa5ddc409270d0036207800c910f48e414645ed910e2eea111c0950445085e2f6932e817b02f410b4651818a1942929c1d324a52356008823d11a9126e2ee849a90571c8441550cf8da6433a24cc1b1093151a61428fe097d32aac54f84df133d28265f48a0f142a135c5045467851a32dc02f41d582ea3a9a0c0c03503a905460a88180815b02b40d2923ca8cb07ac88c5463947e26342728a38a7d307cc9f8823ea6734fa43814be9a672139426c8be8a7cb09849f2825e9d4f3a9c0b88fe8a8c3267c1938a64a5b313744cf42f58a860bd236cc71f0db149d689c83df24da4b62077c26104be03bc8a7491580ce245292ec1eb047d46867948a2c99bb328465b812119b93ed67da91a119493b160f58d5297373c7c1429036851b0a347628b9b24ba39a25cdc28104fe39da146d27517363c541468e66a7c31bb49f0545f810647525f1ca0f09ba2f8aa2ec45f07a210d24a0c1b71281516e30f8f04a117422c7f4545989c6515e26a8a089d8b0a0c13e82851d8951568bd81f0a8a70614246545187be10fc1d8544fa0261a24807406180c20502897cb1304b92eee8978bba96632cc451e4aed803e2bfa4d9c9b315d9513657784ad15d526ce26a84e313653f2e7e58edaa4cf499c231544b83822c4aa19c011079650cc22f544985f210d2933c3cb24cd511e20490d0a88b00d4a125443858a0c0438154419d6e0a3c811543f869e09728d0c28b04e24682a1ecec904ee3f02a1dc0b111e147be24491ef08fd332672282791c1514362868cc90e7950e67ca942697772eec26e8be4a86f0974063c6290629017602e80c6a86b021405551efa3de1242032c0650051502e0b881751d814ce6a058bee84eb3bfc79082751e914b860e092e095d32ba456f84e713554afe3448df495a300c401d8dce8987130c5684acb95962b3c18e89aaa25b135427189de9f6710c41ef4f95869e4f42598d12d16611d4679081a98d123c92053cfb3006e3ecc0d487d10ea2029c95f8f94a0c342440c2848a9f6b4ce47d9840d20c209e47da5433886a3be605f8ef893870c6c4e149cb9a4e) (ReplayFast.packedGroup 6 0x4764315c8f5226243ec2c4cf23204238d44238f6481db03b42c08727029a44bc2de88bf0b1103b628a80ec8b134e3c98c40eda32a03b2022c1bf0276080411c82ef00b601142d6806b0a3e048408e913924da0b5411e862b28620c3c35783b308aa23fc2c494610f67457479493e28b1316243d9841b211240823d9c82b132d1abe3ea86430f66296c5228a77143e265496e8a6d14a246fc121800e8b5b0ba40df813b024244e48dc92b924da016c1a1833b09161ae40c28f2f0472145426880ec8a3f0ba402d81bf008a44e409d811d0242147c035906d0b5a026420f45ada0da04ec08f811d237249b48ee85808a3f12442d6841f1e5e08e428a406d883e2ce406881aa80b706fc036805b01a604345ff81408527403c0b88eb080b7034c02d4081a682324c33d913e80b701b40df8141052604fc241811301020f5c1bd83cb0886115402d438fa4ca1aba02dc6a3027e048409181a7033a06fc11c820700b614b465b838f0dba519c51e8da91b3212b454e438f8d46032419d8f2f24ca282c1c78a3d1366513c347851e871f1a8c514838e8e831a3c864438f8d460e3c2e2c0a50af10e3ea27900f1bde1714181838e852701b43a088c721e601dc85985210aae048411c8292918f01b409f487d8a5a14942d282928e874fd48d782068e8301b404081bf047a10f4228841d00ee42cc09f9133221a0eac0908113090608e4266807f11f21a8c9ba857b068618ec1ab93612346366231dc63b0e821d0c8e98ae509562bb231dcb9b11d218ec43e890709560b5c58e84d9137521f643e82d726ad21f659489bd09be2c8a31dce19077a3f8a03fd10d14e101b603f921b00d913262a1863a86fb0c0c7a385491e910c0e2a385430a823d2a0cdc8cd139e0ef4489406d80da0444083830300d6236408981bf06fa0ab484c819b07961322316c02b2589132609b812f215207cc912913d02ba494a1bec30300da066c1bd81130906041c088808108aa0f2c1be8e9705de23fa1bec137025e132403581bf03e644f4014837d0dba17b21bec87d0df648d2181c06d033611541be837b0906020422183d70796044c0888107067606fc1a780d12132499420083028af32a7c96c8a8286070cec1a781bf21320c0c0ae8e97025e0bfc2d886b9063204dc41c916326ea170431681f3227a15e4014827b11a612b446342ff869e074c17f88d921351afe932914d04421afc26549cf9b0a397a489cf3520d209e47e348cd87760f1c2608e0d04f2393228fcf4120f6147c83747ef9e8241f413c8fd48e87463c56745c59f8a3ccc13c90648337034403681110226120c09b812f05aa02040df823d21520bbc100823903e61d0c03586dd11ea1fbc228844721ee0e1c37686eb0de614842918525227e171484c83a9033644f42e3815b11991fbe11e82d500da044c177823901021d0c36e88f503e608048548483026e04bc0df8a71227e3a5c23a86f5056e244c26587ef206640dc7188f631e3e40d42648549078e141247ac3570c851fbe4748a0909622fa23a1c2ef00da120c04081bf0b6247648b1913f14e11d0655a8ad9160609344da430ba4922b620acc30b02b118aea1b891280db01b40df80d3237244e48b4926d01020ba4878874108aa18ac47f41a98d1206a42a08e37265a3d9a3a0c0d3047243c4174806d010206fc8dc913922d20b5411e86430c57514c3154643947626345178a2d142e28f42ef857f036220c2036c2e900d913061e383bb1bd909ee53489a3150e23cc554406d89820dec1d981bf01a604ec08e926d01020324822820104720d0c19d86c523b20bc447a92550a2a42141e5806d04f61d04039873f0eea190c7a48f471ce63bfc2a48c708e833594911464383b64bec578427b891a28f484291a508fe182413d92bf0fde01cc2a087431092190c7a2841b244509ee2a381d90ef61de43a2884900e6190c70b8c731bc501b68428ccf17ce2fcc03692c50e821cfc3a58775263a09ec98a8f4a91eb034c8dc81bf227245a404094531e5d18ee344863a8fdf1a247a5475d9cbe377c1478df0898306fc069813b023e46e489c916924da4ae4040823d098208e41a191d90eba148429283af28063cbc28a8459107210d23aec34306761ae40df813b023a46e489c916924da02041c38015091a0614797821f23761d72260c0d321e206fc09d811f022e46e489c916924da0b54040823d08a20d0c19d820104721ae42468185062e14548d29085087a0eac8f88fb517ce4e2c07e89e3098223d2036cccf00da2fca111c1ab1626088a2e2d4030fde4f92040c4870102034c09f4081890e171404048d1a49a2fa2040c2ef0101171e9dc83c7077a409a040c2e90101162678f8fb71d7e31cc81940818b12020424084870ab206fc11e85190cca3bec30e8da70b4a01fc95c9139099e4c1c0f9834306264f440cd8a7108a2171c8f488cd078e4ee2466ca6d14e6136c53d45c795d228d451e45c580fe36c22c4c1bf23b2194c040848700fe49b453844c196d615fc5c789e1156e2d345c2814920ae06c48e7424d8bbe465a07ec0fd049a130426c8926849b2e4c2558bd681fb12b425889dd09b22e22052c6f1095a2272040c487010244e48d384550b12093424381bf010244e41bf837b05aa120411e80a52206499426685c5054a01ac5a1906d07f644745478a6501fa)) (q (ReplayFast.packedGroup 6 0x33e16d8a5e812b0254183932922fd009e069921b004d02ee59789c881733794138828b1c2d029e1ab93bc80ff26541938a5a80ef1fbc4d683c51bdd01b620a90d080c30b5c16e8b2a80b74904562404598420ea2013c045004e01ac02d81a5017202ec46b80cf22d9016e0698045027e044c01381bf226645a407c910d00b608f411c806d090a424403b844308aa1134030857b0b26168c03f8cf5230a1c9c2f990cc80ff42dc8ab85c500fe130c8d091d3061501fe5148faa80ef011409f81bf226645a403690910472009c035807711ae044c07c910d00b608f43a1807f029a4f4405386490cae4e44341806b01a21164481843507fa0fec15a85ed03150346341806b083e03441fb82b5226223a40c540a790fa3bec053414d847a0c4c18786eb0dee145448691f9263101fe0df806d23b2194c0df804500fd01b60228239004e01ac09f8113037e050408e913322d203e4886805b047a05341d9844308aa113482380610b36164c36e872700da017c51e922302b60f8428a89a926463ca4514945a829b011411c813f0226009c0df913322d208f40a681592722011409f8113029a08f40df805b004e01dc886913322d201ac11c815911f249e49e892250d46017c07c93f50af6429446b816308b210d41fd82912325058e068863a82b3489402f8a290c8505360228027027e044c0df913322d2016c0a688f90626053e0c28488829b011409f8113047206fc8999169004e053403b823d029e0c4c35e815882b7460c22b4159808a06fc886805b23dd053e43e8cb681a30fd420f40a783e24614103406da8063cec515402781a60114013850b268e0d0a013d0b502b2041c088833b069e0d0c11c806d0632011402d81bf047a03440d59169215a047c0ad814f0886058c0e885d5124a0864030857b0b36164ca0385f30a7a440c01380a7211e115c3208ca4814f029c0d4941b24460b7458441a9950235d437884ad0a0d01860308a11040d058e8b4833b069e06ac79781d32806242c299910307fd053e19d834f0356047c856916906861d0c22c814f125e429438d8597251210d498b8f2e829f1ae491d887d124a0f9428a814e82b70d0c11c823d089a039420f887d0a2a4ed20acc045027d053e21a8d93120501b6069806c81cb21ac931406da266011606981bf008a01b48ec845100b6044c16a823d05de08e40f982010b62115431540c3a66a27649c18b78814f27bc5db8b55049a2ae2052ca4f0642264a036c201008a04bc02d8113014a11d416a90a905de08e40f9909302b201b4242913f0dea47dc67a8c7f27a244c4a1088c728c6294c2268a51166e26e43b28a7a80db0114088810705aa04bc02d8113014a0bbc11c81f308ea42a4849815900d623640df80a70186426438086f3069e1bec91986d727a201b444440c3814e011416a812f00b6044c0888107014a0bbc11c81f308ea42a4849815900d603dc11e8095005244f406183a103521162053c0450222041c16a812f00b6044c05282ef047207cc23a90a92126056403588d901ee06fc0d480a721321bcc37d942d0dae50e2053c475020e0444089805b047a029c1ef81c502c64884321809723ee222a053c05b0ab601ac11e80c9042e0ecc22183a117ee3efc0ad80e5029e272c65292cd014d085e2ad806b0c8611640618217085610bc0ad853d0b821ad444541a985aa08f42268a4d0dba23d4898827a82b3044c0df834306760d3c06890ad0352056413ace97244212148b1415982260cec0ae816106860d3c18c805b037e0564317827508860e842268309052909d61c48493022603dc02d823d0c8609ec13a8459018610ac14ac53711ad09d6362805b0192102421e841f04ea169c69f427b932a29e453a8a73254a247213acc8d04ea338c14a85d30f3e1e7442287f30f7a201c5cc87c5021e12da13ad0d11a4a088e3578dfc82b3044c19d815d02b20e8422688d71122233c11188a882b3044c19d815d047a056422c80c311ae190c44888cf044722dc6bd88c282b30cec0b0805b191a08f406484090c8605644ca934914ea1364539415982b20f041e189ce82b320ac05bcdeb078e3cb2052c20102b2074428f804500b603441ef844d0886041c088812f037e08f485482ef047202dc1a780a5164e1c9c04a830d043e448429993ec816f086c10e801b26e102960df81130352016c2ea8389047a0d3c0a686b9044631fc29985b927da1c1443d80b7014a2a0a0d4c33b069e0bea0acc51f0886016c02283df22f2034422683b3022606fc11e80c921520bbc11c82ff0b621c9c47f83570b12509c13d909904ea05640d44275a84e45e477d8cf511ba17cca1088c727da17b43618a528353272c0d4827485ff147c221805b008a0f7c8bc844d0766044c17f840121221b7205bca2114fa297454289971506177c05b81b1183910068b58401118e1ecc4e248c78b12106ca10440194fe2a1a17fc51f008a041c088811306760bfc089833b19aa110c02d844d22aa100418c827b10f629fa415cd2519921abe1e38f9c8b5b46bc11b93f11255147e1778a7081db03b482d841720f503b620d841920a9011617485ad037e04ec090811d257249b402d823904020114076844324ea14ac10e814d0b0103b602281bf027608040f9823905de16b428f8121023a44e48dc92b924da0b5402d823d01da) (ReplayFast.packedGroup 6 0xb342bd85fb10621b942ed82c103ce1dfc10187732506379a166c027127e01d44c980f113421c5c8ce80af036a4a743e08757101a09d43c586a30ca624bc0538e191fd6020c0fa89951eaa3c142be944484eb09d4013893f132606d407889a105aa4a743e088210e2e01d4166899f095a12c46d1899b132a26640918437073607144cb83098fc62672166d15b05aa09d4121c6ed004e24fc4c981b501e2268494e87bf109a0b144cf850b134a090c4ca857f0f6217ec4cc85c90a6d090e37682c50486267a162c99301e2268438b8027127e01d425684b11b46266c4ca920f133103c6013893f132606d40e7899f0e3203c416287550f7e43fc1ad8319059a268c16e858f0b122632166c59f0f1d0b1603a856681e3264c0e7899f0e32009c49f81b500ea2694078936710e61f044cb875721d610ec4cc40f18632029c8769149132a12c44d1407580ea266c03380f1058a267c09f82d5059a268c257824313290b3603380f121e10b1603380f1027e01d4166899a81e301d44cd80f1058a267c166c4ad04e90b16078807513360b144ca82ef0a3d0b1607882d5048711242298243132d09d617789a28487268428589a5004e24fc4c9843f036a0b344cc40f182262634033913b226609d44cf81c1048645a4224898f132e03c49c889a305b23bda13ac0672266044c4c680751336009c49f8275095a268c2d190472286194c24284cf0b6109d625589948487265412193911345090e03a84d281e3044c4c680751336121c82389a3095a267c28589a5068632ac4c9407580ce16344ca80f1134201d474b8243090616841ef42438b1a265403a92210dea048c0e2899d1d2e03c44d08453133e019c09f82d51326090c4c680ff089616844cb83df09aa120459a8d748487264c16a887f282a493203ac06700ea04fc12182e91319090e091806700ea04ec95c813f01e226842c6899508960b540919161004e22444cb849f134a0f2c1629407266221ba03ac58d132a03c44d080751346044c4c682430896264c4cb82dd07963bda121c113131a16344ca839b133201d44d180f11342114c4cf87110246264c12183530e020d441a7898b2466263c4c88f290bc21ac44ce42438b1a265407889a11122112c4cb813502220e841cd802707960b14242913f10f61bd491a830881e301d44d1858d132a369c0338027127e090c37a87010cfe263c24d910d24da0b5484980f1133209d41c48a8b0fea1f0c27342758b1a265403a89a304861bd4380867f131e126c033926d1b4e443484980f11332177401384f902460d2c333870f0bea071474b899d090649cc4cf845f04ea107c4d2924d07c21aac262882e81e3044c09184c111220e6c17c8437038a10d474b90ad262e03c413a8c4089371c3c0918027127e07044c9899f05b621fc59287c10f7e1fcc24d89990736071421b899d09aa265a24dc84d004e24fc54592510712106c25b849a848716344ca812300ce009c49f90ef244226641c48a8b0fea1f0c121813f05aa139e5928992848748841c48027127e16344ca812321de266454587f50f8601d44d18113131a264c16e8b2480eb16344ca8123004e24fc03a82430ce64f0c1c489a5246626644ce859d13422a2c3f6881b0e56139a2cec58d132a19cc177859c8b1b048c0338027127e42d44c6858d13460bbc339889724c648cc4cf85b193260d5c9268c4c8b1b16344d081cf0b1d16362bf858d0b1f12c44cf458d8e1e019c85a898d004e24fc2858897134a0b541718637131e264c33593c11649090e43286730982224438d858f0caa42fc381898d030a263c1a7899313223ca419d824319e5162687689948acf08f449f823b098514de21c89968a3f12bc4d14507980a309a166c5dd0599130e84a898a8983130c4d184c1132a12c484b899e8987130c273d391133d130e26089951122130c4d085e30bca12ac464899b1b4e1632261c6fd05de498c26185d7004e24fc0db89a50bfa265c92684c1132a224466590a50ace2a342558e811335130e013893f0bae130c4d090fd0af60bbc66544c389861c644c944c3804e24fc2f38999016606dc26089950bae1bf42558c1d13360e2491044c18dde13048ad899e8983139c2618999004e130449f44c38842130c273cdb51345130e4cc86fd09ce130c4cf44e7887e47f44ca84d3895e266a261c4b1132a483c256899a898306dc05987110dee1bbc2eb86fd112212b44cd913f2442369c2398389133a307426a924d132e0dec8cc841f0b6e470225bc37b132d127e36281c106ae264c269899e84bf097412f8021265111d69179338842316ac1084459806a48a222bc6610b2d06060b8818088a31bbc45e444d827e07049ff442f88e6327487b86f51b01101e1d284a687fb0f0c1fe440193ce0fdc4ec43fd876a3922185c4c1061637c21fdc04307c90fde27384db13bd0f962ab83868643510478b42c3a2c61fc204ac2c3012a06aa187cae319a90c361de906686170ef479a42ff9c2a299a17dc4e30af1029679480a523410a566618a6a84f729746ba8a82849b107c2cb84070da9085e24f85730c461a02082c11d020907462a691a9250506fe35c86d883530f0c1e08df081772b2c05d83271385062e9ee8afc82c715341be415b81164e520acc5ab189d053632c8fdf1e9609dc7704143a5ea050a068c6dd014d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11340fd81231d164a3c90e80491d9e0ef468443eb8bc6378c73b8edf0a8e18ac1ec8ee125061dcc3e990b107d617347698ecf083a034c22e842107761be42fe43eb9cee3b84941877321623b7c2a383ea83a3104c04592831a0a16a420982cd09be07422f1cee11dbe19042f18eb48c833b7c73b8541005631243b990b10b9a1d0476745e383e6178a31dc067027d18ae770862b1cee17d411d88610b5616a474985151da518ae770841b1db5188e6f182031dbd17f60fa8e8a8be723ec73b45e5a7661faa2f1ce771d16177e1e385288b9b0adc76983eb882616a404582cd03a20fac26f8eda8b8b09ac00745b780964b0494945b3874a4f4a2bcc8af1e810bee03a857905f64422125c24b26a916c67dc8434839b073497445af9ca24fec2d2459f94661bd437e85c127c106262cf8a3d0312508c69b459f869e29648854595982636f2293c50b14190cce51e8ac705b62b72098c1bb021a167c980810d21e20ccc2cf810d034a16bc0dd8d6b02aa009c09881fd11f242942ca8317046e149c944459580fa04342d781310b6242942cf81a50376009c008882925a608642ca823e8b6304c40bd43338b5e043419982ed056116be08681bb2486167c08681bb0d3604f46b581a526fa167c0aa8027002216442aa834f0f5a4c8a2cfc10d05de04fc03e81bb021a0bbc09e8d6b0d46450c0d2859f0b5e4cec3388027002220a410c8a8c8b5f0434177813f00fa04340dd82ef027a35ac3519143034a167c0bd802725a608fa2cfc155247e167a2d6c41321b6022c66345a1845e081a2cfd37d062d167671382791c0d162601a86008afb0a3451e450d80e6084c12a86fd0dee3a6a05ec53d0bde02f227fc50b14e10efe24490f3091908a627f84a0832f065c0d2813c80e7008400a82132231018e03191ae801f3c0c2be877b0f9e01cc7e1858900e63f0c7818fdf0a9a15f43bd874f0e8a08a406480d31c2e14340078fc9077e34949548f8684533c0c0398fc3007a3f7c2a6857d0eee21043bd874f0ee642c447d83b3257a3f3c1148e170b3a3f241db82031fb916762be877321623c0c0398fc3007a1dec3a7877710823f7c2a688fb07664af47e7800f255210ac7c3845d084f17d486b422987660f141dc8fdd1f92181497242278842117206cc415124501ce7818fdf0a9a15f43bb88410ef61d3c3b990b10efe1f4c0398f53006a003c11480d91c2e0f641ed92bd1fba3f3c15b8fc91a8608942138ea51fb205c465c8226884f01cc7a984831fa60eec46d42299fbe003c781854d0afa1ddc4208773216210747e78fd9011642e416684df272903662ce8f03006a3f7c2a6857d0eee21043bd874f0ee642c43bf80731ea64af47e782b71f92350c11280d9044f14547c340d99a0e3c0c2be87732162167401a877b0e9e1ddc4208fdf0a9a4af47e782b71f9216347ee8c3d1d4a1dfc0398f531a860d84024800f215e4c3465c8d250396089c114859f028e06bc06c84268b3f01cc7a987d3077a1be22cecf0307960f5c7e4858d1fb9163e1e18cee8b1310246b4457d9e064a0c7ef450d80960ee49c943bf9e063f3ca158c0c80df125402590830a1a01ba039c07303ee3f72039c073045e3e1c1128f031a16341c2a381f51c2e07cc7d8858918d61dcc3ba90af0e5e15f4427820f1f9e144c2d985af077e161c2c78584877f0f141df8fc3056e3f222c7c70f0d0e212a0d0c54718920efc0d0458d8a8e4832039c1f51c2e07cc7d881f71fba3c0c62487750e5e16342fa89311e0607dc7ee8c490ef61d146ac8fc900c646bc1d980728b1b07dc7ee8f030a8e4a6a2bec225045e15f22c4c08b01123f3c8898f868afb30ec7c3456782e201d229bd28310c21dd428992ea864b02243c3874b10824c3405583250d99147e28f8e5f0782391228fc3c3078e4172273c42b07bd0ad632382b489ab1c4c34844d3a8520c82262c0491a11130e2a685cc898316b436f44b789ee13d45d2449f83da08fa24dc6d50d3e1ad435982b488b317bc11f434ba62e10e49a84309a3ea229a166c035255a31aa162cf671dce09e47a742c194821a3c3458f4884eb05d403a4243864e01d20c6d36b047d03c60c29265245502be87b872508b901d60c689a304ea03c44d0899300ea009c49f824305822634089813f058a02bc16d898f21da38244ca81c10b1d02be38b81b5253a46743de80b1015e218c4188eb103ea1b942ed80331eb63c449148690858b06344d180f1134215fc2c442c1848606344d18275132603c44d08717004e24fc0da807505ba4a746d187c113322084160857f132a10fc06e84370106267c4cb9133058a1a243f186f51c4e48044ce42c1836a0b7494e87bd10c61c5c8ce80af0162388c70981f50dca176c7ad8f1108b21a42121c18d1346264c07889a10e2e009c49f81b51126223c2bd82c1131a0b74709929d04861b942ec85db0f7a1f043df88631042213438386910bf6269431786330a92142c87085970612267a160c2750226079e101813e831b03c44d0899300ea009c49f818d03ce15ec3ac898b26f2263c16b898d040642d20f3c18d01e2268413a89930e2e009c49f81b500ea1e2c351898d0ca60b5c053898f26ce4de43e0875709850636013893f00ea264c07889a10e2e4674057818d036a4a743e08757101a130c3df884d0f7a1e9413a9379131e) (ReplayFast.packedGroup 6 0x15c2b7468d80ae2f7233ac057219919b602b90bc8ad3015c2b4461180ae42aa2e7c0572135038e02b80e28b73015c38141ab80ae06aa2c6d23308e64d322b6c057047a0044874886f280d14167f08f05118a386219eca3d146a28ba173c28503f503be077916a859f1db48bb82e7059e1414616858d03fa04fa167c50522ee096c167876d05ce009c00886570b1a15b419e853d0b7247940fe91328b1b1db41738675004e4cec92e433d80ae15b436090aa859f0b9c33a833d0262498c167433d8b1a344419e459582620cf22c6d14922ee0a7c282c6750eda0b9c013866d24b9119e99e820b11460a5603a92f10529109e2a39424881f06bc0d8802712d50e1602b910726bd0d4e02b81bb24b50d460e088ac869f10ac396413d838204f2195c32b077a0ed4714432ba0320f0c71542c385863b041a88e691d864a0c1a78eb71d8639a41a98eb9056e0caa1a9cebf069e3adc1618ec107ae1ddc420877b102a1dcc3e98ec31cd2009c20d81d11d7610741a98421081e17d42318503084e07ec3648ceb09d20e14747442780960d3c75b84811d7a0ef448b440f8eee21043b987d31d8639a42a685cf0a260e521a9c34f1d6e10741618ec107ae3b0c734854d004e175422e84271d1d0b0e734834f1d6e009c76182c31bae3afc94181d10ee6103c75d87d3083a0adc1a98eb90bea089c987440f8ef61d1473482c31bae00bc1a78eb70796054c75c43538586375c734834f1d6e0adc0d08eb885870b0c734834f1d6e3b0c20e832b9d76074475f42c38af60d3c75b83d925fa15640fd832b1d720eec34481fb1d863afc364841b05850cae195834f1d6e4bf42ac81fb0d1215ec2f98ec31d7e1b743648bbe869f0d3c73488fb1d850d461018dd6869f0d3c6eb83c104063b021a7ce691d860d3c76083c511f50d3e1e181f7108e39fa195cec306563adc15b8ebb081e3afa195cec3082a3afa037c02f00dd0c260138d8a855b01fc517427f887a24b2134c27d04d209fc73241a7834e0ab455f832b158d0ab619683271619069e4db89a7065227020ccc603268903e602b944a816b01e403e91b480af03e402b8765016a069c1a7819906a204f42438113021a348c51e833b110d03e602b87652515015e02b80b5090e07fc95c405781f2015c15681ff18650ab66e482ad03a236da156c7651b8602d46ca82b70b1a35f202bc0f906121d9402b81ff185200bc6de859503ae1ddc4208765110236aa02bc1ff01f20c241a7835300ae0ab45fd88230eee21046178467180e242460c81d11845119e6758c22855b00d4156927f1811015e07c802f00ae01242b18309078e1a248a940f983fe329c3b28c9f0a86015c2b180b503921bec3798c0119461b5464c841b0d9203e420e8c8f06c616a40068c95253e31f430890e081f303e41e38b7e86131d942a392b68313153428240f9804e35dc05a83d901f206640d3813b055a0bbc17483d70df60d3c243818921d20cf20c4c6fb069e4ccc0c4402980f201f401440d98a960c2486b40b58eca036434684671852327c05a878118ce1d640ff8d011a3609ac6a289f88f0302d4233876501b2327c6a28ced1b861e04680827713f1119e23381ff0d1a02d46008553185d119e2338c81016a4eec868446788ce02d23c0c34f06a24ad2233c03700ae158c58784668de31514904468d804e02d43b292ed0d1a35dc02b83c50ac600c42fa86f10b0a106441e877d1892328a346cc9f0d1a03246bb85f51a8a36f42ca88608d1b015c6a283c3195909d662f83c10d19036605a80d90a8a1d941a78353006e09d469a8c8308324c7447d8777181621040698d770bea435c86d8cd7121234aa13ac0b5006e036413a8ca3263a1dd43978787078a1e0461747879a4e02d23c0c0b501b2015c0ff8c5f1a3d09d606c80b5069e06641a987810b4e16ac10e8c7711f60f141db8c0719be01649c2827519c91e0605a8419006e03642a28781108a1f3c1e083748f0302d406c85450832173c2fa80271aed03663b28dbd0b2a1d9405a854b1a62327c01e81d70eee210406c8daa8ecb080c10080f88aa7154c01e81d70ef61f3c43c4759869e0d4414e92248e9715a435247439cb20f1c83d472b88be0dec23046d98db23b0c0ba8ed88e13322407d47018826436a378c3c514ad1b660b7817120691b5e0b8816f20651b3620f843726a11b0e0d892f28d7b459403a46b386c224ca358c5a91da11abe6b887908d3f138c03a42c396fe0b0c5be45878ac20eec2c346918836196415b90628807024c77c8402872b012c1de83948d0f0a7c9a5465988261962333ccd9218e098232cc41b20dd195630184628c4b1dec01c828f172102f615686248047008c05e41cd86ca07320e8c54d03a1191e2a58fd08b1f00c42c744c1818a1302085c10b19b911e629684788b2f1c7c2cb44078cf6101a05fc0bf26ed190e0dc8027128119061a987808c5743fc5f546238a96434a23cc52508f117f6086911e82a301ac0dd81508be70bbc35145e38b4208fa0eac1d51d4e05bc75743ad894a128c2b983ac8b9b06ec7ff444d889a1c5c3868bbc889b2d5c3848b5a87d70abc681929483f70fac77081fb0be63b2a1f5c1fb1d960f0c1e0862283f70fac1eb8e7703f610747698edb1dc248740e841fb804e39dc1f58557070e006400a80130406378c315846325c2)) (q (ReplayFast.packedGroup 6 0x151c3bd874f215e1ddc0158d4b1aae106c2d582110fde0c9465c82f10d8a49f469442a7840a13dc2798267054e344c643868f2592202425c4471840a11c42438d3a89df13d427981750d9613ba238c47109e2165c3ee877d0a9e355a2cbc3e705ee32ec0fe8c0e8a9f11c42a4d283190d13c623883919aae35441c887dd0efa15044444471890e08121ccc39105ee30aa1bcc3c114010bde27c84f7272d08161cc82050a9211c401b841906f243643e688130fae366c2388399040a00dc2a4841921b21f3440987d70fa21df43e390af1936462417b826704f234bc67f90e522820bc49868ce688e308141cc84f10ee211c420e854f01ee20422a7c4f10ee211c420e88010906316228dc51b099111c64008771040a0e6424184711872318c36487d7102e204c40a877d1086216c8c482f719d6232c13382c31886450462344718732081427887711002120c40885971936208c3b987d3056e35b427c84f70a9e36b42388c25009617922cbc205073213dc364841b0fae205c409877d1086208c6758c79262e20cc2cb8644902332446c38c590fae213c411480189e208141cc88011b064eac3fd88110fae361a400c771040a13dc279841d056e212c400888b174e106c6b68399091a30f4435488b894612840ce921e90030adc4008873a48e1bb421748018b2e107415b8205073213e427b8801173e2f2420d85c9178a35b4302886b8a9e36b2400c41d09ee1114223886b100225e44c385c91309200627b8873175a1b2440048738146280c2e489fe90d706f460886eb21ed212e27a84f7152a0adc74b48019b36200464d483388e62eb23b8c2050732321c447877090034eac9d988008ee31dc46a38b871a951dc66a586c92752205c40988150efa210c42d918905ee33ac46582671a52336c8a08cf689e30e64102841309f20fa43f38813275213c46a5464589ea13dc27993b7174d13c620984f907d21f9c40993a90e6a4eac6cd8c9b09f20fa43f5877d1046120c63143e789f213dc6af435f811613e427a8411273221ca102c2051aae0e641f38d7909e230c42a78dbf08e2155c1af8d908a9f13dc27983bb111513c61f38d79072713e427b84f3077a012c278839287cf08146ab82b707ce36421afc08b040a355c1cc84f909ea4bf4204835e87cf022c1028d57073213e427a854f06bf0f9c3f3873510264eac6d2848306be31b22a7c4111b650d7e4398db2840b0d7c1cc854f006e19144358dbf1b2208146bc83d5100630c46d283c3275908161cc86451b7e13dc27983b50ee21f1c3e687d3100a0ee42598c310d160814690480389f213d41ea856b085630c41d483c308e62e0a3ebc41b27510d7e1af83b307321f5c6ab83cb07ae35e46df83910a861a243e988330b0d1f5e1af83b3073213e427b8803108e22441eb83d91ae630ac02583930fb21f5c39a87e507d2363420e83d727563684425841b1b59224642383b309f213dc69d8d5107ba303c02583930fba1df42a4888998d6321a423c3cb07a23542401c88907960e641af8689076613dc27988470966200c3fb93ab1a8e212c447c41b1a9522261cc835f0d120ecc27c84f709e6222469d84b3100642c43fb83e92756358c6b3841d1096106c6b648898d120ecc27b84f311110d7e1af888e8a0321a4280435f91220ecc1cc803711460d7c6bc48a3806e106428087c70f9a1f4c4098391275235b2447c891111e00dc1b783b307321dc43e387d3108e212c20c8dbf1af20f741dc8c30908f13e427a84f3089210dc4238bca909713dc2798893087e212c2398ba6912713e427a84f7275e2e7a448c3b3073200dc1e8877111221f346df881308324ea46d64891873200dc322488f87660e6401b93ad1b4a14043e387d3111e359c1e886451b41223e1d98391077236841ee8c1e91171a24444d2110721191627b84f30c8921f69d084111a9521ce27a84f308224e72437c4f509e6306c6128411276121ae2068c6527410d7e1db835e90d3438c1c84645878219143b8484f8efa205a1ccc3991b95212e27a84f3153d211e5268bc28e730fa4850864687330e64654454b806e14062a5930a87330e646ae806d1b710ee627c84f700960ee41c94399873213e427b85011afe012c94187730fa617961de83928a0313e415b85e51b2d0e661cc85531aba10746dc81d11b2d0e6661a8399040637121cccc3507321ce46ae4399806a15341ed8dc5108a365c15b8d7f073207d466943998ac213e427b805303ae14041cc484589f217962f283e8907b13d45a984f716a213cc5aa882b8382048c89546af8d5e21a240dccbd147501ee009801b00f5203676383bb1d910d4e013801100fa01e41a94807a43607fc25f43fd900e0f041fe4807900e0ef41dd8e40900f500482147f18e264f0436147ef8a9a46a40eb47e3802208fc2f78796846b08d411f41d583aa01d2334d2e30cd207ec3e2c277001d19a613c86688f6715342a48f148f5b01d40d881af12a11e7e8028f1103a240523a5d42f1e41015e02b874a8f3b015c902479180ae47aa3c7c057220d08a602b822888eb015c23a409580ae02523c3c05728851e0602b8b048ecb015c957475980ae4c12254c05709511cb602b93ec8b77015c2dd470380ae4d7a37dc057219d1bce02b93068dab015c98d469980ae1a62360c0571769013e02b804e8adf) (ReplayFast.packedGroup 6 0x106420b8db28387006401b83b70a010066153801908120814243841d09020a9417b884503850a9627a84f31b0e31649cf8d8283874e843f3873518720d7c9cd8d9a81ff326c1af8c9080330814153855901fe0ecc2439287027e03fc153838d038608142ac83b3070e00549438481090e00641c9933f230e055c0c18bff0dda0a942528cf5071e12dc20286591b7d0e4e1d982050ab24a1c240848707260e9649b913e87270ecc27b838f185636b463483bd17b235cc1a78d8c871f0ecc1e383bb17fa30541a7886e8033070c10282a70ab2120424384f509ee13cc00c8bd5174e0e3c4fe80a3004e260a1c7cdc709fa4c840c14019854e08142ac80ff07660e1c00c8013250e1204243838f0dea4f841d293cd07250e9626784cb033a0fe41d6439389ea13cc5d78a050146009c4c4438f854e0814240913e83870a9c102855901fe0ecc1c38019002a12041c6848709ea13cc1c7823d074a1a540e1840710aa0e4c5ff8baf140a028c4c4440789ee13cc54b43a5840a0e6e2ac92870733121c09f438f840a0a9c2ac80ff07664a1c243813f054e08142ac80ff0766194c324865b070e006400a928709020e3424384f509e61a540e1838f10aa2ffc1c9866717ca2ebc5f08b010bda1724313439390aa06742c686bb0b662fe21c7c4f709e62e9c5ef8bdb0b9236fc1e38c30838708142ac83b30ca6196c943848124b2497c0e18193032a12940e284cd24ca0e3c15b8391a7a2171a1c6c2a7040a080c2438201027d0bde6d98c6d06be3642153c0ff05ee35441538d570c0a08142aa83b309e60e342d283910d2e004448688ce871b07dc65d856b1a760f9c1c687dc8723181410285550766169434d86970d2616ec659438d8efa152217bcd571a9603fc1d9820509ea13cc20d82f70e6a204c27784eb1a5205c462884850552351c97c83c7077633dc6078d3b20c20a9c3b08d4d026e46da17bc7790a910a9e6ab8c87108a35020e2c4f509ee27ec25b80a3130103fe07f82f7038a0e4c1cd843707220a9c1c68d4b17fe128c6ab841b0c890e4e1c882a701fe07141c684f909ea13cc6ad8bca87230a9c07f81c5071a13e427a843f0892114c99f8d5702ae2f345d085c9179d0e3662884f9071a10fc224845507260e444f4439380ea13e40518956871b13e4279838d072227da1c6c4f3086e0e344f7839182e2352a1c6c44309e62aca17bc1c509ee13cc17b838d13fa2f0c21b8443174e028c4c1438d89f213dc2248455087e0c964fa8b9f014625fa17bc1c501fe0a9c6a5838d09f213dc224843f037a2e7c5dd817c838b0a9c27c84f509ee13cc0e28b8917162e0421c844716ee25cc05189dd02af055c47741c5854e03fc62881c51a9605c419282f713b1071607f84f909e6352c0e28391170a10ac6a08411083e2dea1c8c0ff1a960a9c27c84f5037a05f40ab8b83087210ac5bc84111a81071607f8d4b054e13e427a81c5037a05f40ab8b8308722de417bc41b1aad071607f8d3b054e2ffc10284f909ea13cc5c78b85120a4f1c0ab81c50aaa0e420e2c407125103fe153820509f213d427b84f30ab203fc17b81c507260e645c78b85171624149e381571252240c0be83a526550e665ff8205079649141c6cbc3086e0e321c9c0ff17fe13e427a84f7037a05f40ab8393079610fc8c3927117810e4e10284f509ee2e242408c5b230d071607f8bff040a13d427b841d056e07140de817d222a055c21f92451711071615b80ff17fe13d427b84f307262e3c0e28b8a87270adc20e8bff040a49141c6c18306321b9c27b84f3174e2f0c20d844108862f6c4c192d516c50bde15380ff02ca318c64d803307320bdc1c68d87082636ca1c6c2050ab24bf461282b7072635b217bc399040a156497e8c25071a361c15b8d6d05ee1f743be8c491b5a0f5c5364399881210746c3838da742430465740ff81fe10741cc838c864b13e42798325089210dc4fb438d88da10742048c6318da31649d087e70e6a201440984ef058608142ac84f509ee13cc24084e918ba1b14278846b0966311c3048683071911b620e8409040a156427a84f709e611b45fe8c6318b20f6424093a1064a31743f381750e6a201440982c325f211ac25984e9188e182434186c5071911b620e839988120814240837b064a05c46cd8d87214e4e6a07fc2050ab24bf423883cb07ae03fc240846d17fa305460f93a7073111b62368393096a359a236c02b040a156427a84f709e631546348c6318ba0bdc40c84f10fb214443048c47100a204c3a084b309da312c34186c50536199207fc471040a156497e83cb040a13e427a84f709e6120425c8bfd18c6317462a817509e211b41618c4701ae0a7c34380ff24ca2f5421f8bc088e308142ac92fd09ea13dc1c38481002e006423884b917fa318c62e8175058613c4623829f0c421a1c1309265218e2e22278c4f909ea038497c846d0ff631543f282b718b210449d044b982e212d46cd4471840a156427c84f509ee13cc4ed89e113ba277c43983a5056e48c2192c4f909e6276c21c89e0854f0a9c102848709f213cc6a58d57083629d4537843914d90a9e1028471090e0f4c4238c0f054e0c946248c86864b08142438c87040a121c3b990b110fa350421584f909e60c942248a8e864b08142438773216221f46a092a919b6022442383d3181e))) (q (q (ReplayFast.packedGroup 6 0x4cc1c24297852e450219bc02f26490af601c82bc85cf23f44a642bd90461dec3af87730fee0a3c15e90c509be432a130c28305cd096620a8eae83a71fe4430410b838245a2079c651229a1b7a06aca3d136a12b44d84007804e035414f865d0da618840e9800720c247b4085878681ab035414f825920c247b417e802701e6081437e82c9281208fc89d923c81ab020c3689373053e03548308259804e001a06ac0d509fd03ce32e80270c42074c07940d5853e188436986d1184e15bc33f820503a632fc32e89010ada240c36080d5047d08d69f8827e824f1bf43018235236d042e480837881e717bc1bc40eb8822106c7294007853e001c085833a800f1564310829f197e0c640858261002e007407580f3216e001c329825905aa142c093838f070d049e1bd83cb024e01d417d827b01462acc4ac84ad12c109661308259000e156407980eb0da61b44329801d0c0a0cdc1ec92fd0a160e3e21d83ad14e10cde103823b1a59001e19b82050c42098412c80e705fa156436986d103a6194c00b80070a16107449c872b0b3e130413f4007802e4bf41c383cb07ae049c3408007040e46e43cb43378c4215640e9845884c3156431081d3066e116419b8621053e098417e8559197e1b4c36881d3040a4b9c24082c91e7a42dc20e846f0bd608fa19bc621053e098417e85590da6074c44a82050f0e121c79e841d25fa04fa10dc2310435042e085862106720cdc1318017003a30b40e985cc821718840c1908d02150e36013823e86f3225411f4373844a09242f7435f846622fa00cc0192201064600c819086a7006439d4325803221da17bc019105d0a9600c882c840b1b4c36885b883fb1c6c24d413b97fe06ec09d817d033e0d4a0e2c04919f5070e74093e082af29d403a84e514f5052e1d683aa8213155433a853c81ff15ac6dd93ce803303fc084801902ae052c1e083b5078631a462a83d517f9052e0a580190212055c6318417054a071427c84f516f210e45c1414b8212055c00c814b18d231b443c87c70fa6070c0fe8c54838708140848157029631a42aa801918c6105c15280ff0856430c9e7856b064a11f4997414b803204240ab8c63082e0a9407f81c509f213dc1e0814b18aa20ac2158b8082af071417b882b0212071417b81570386113c21c82a500321b9c27c84f713ea2e045ae835f17890bde0e281c3089e10e415282f701fe006437384f909ea0d2c5c18b5f179a0dcc1afc16f06bd0dce00c88790f9a204c20c84f509e613ac3998ce68387006415282f7083207141928445088e070a192c10900320dbc449848a83870a940e280ff08ba10ac9398019054a0bdc20c81c5107a042427b84b71752055c0e189ea854b071427c84f7087e11241528893074a2e7a17bc325003200dc27a84f3054a36cc6df82f723220de2192c0ff003213d427982a51b660bdc275880f10261fdc3e6939b06e636941da88031af107f61dc83e717fa07f461f414b8032151401b83b710d20dd207fc14b064a4e8485887c7021200646b480ff18710c960a58109003213d42798d8718b205c427588130f9a35a464841c589ea13cc54f838d038a08f4192838d09f213cc21d8a8e871b0e3427982a515050e361c684f909e610f4547438d80320dbc1c6838f08c20fb420f438f89f213cc21b8a8e871b0714192c4f3063f2acc54141c38dce05c40b78d6d0386465a17bc10918da05c46d941c5838a0c7c21e8011086e1024084801906de081427a84f317fe107c216842b07da0bdc1f78b8f094e4f842aa835307f90c7e08484f509e60a946ad8bae854f181c2dc41c589ea13cc27c8bcb1786042400c836f08e6122a084c2a7038a042410284f709e612140a584cb099a1bd40ce923323f22e9a153c1c50212081427a84f3029647e45d741c5840a13e427a84f7038a0a9c24283a517810a9e0848205090a3ef48ad41c5821200641028445087e10e40e2848502960a9a0e2c439100e07040138205090a0714893913e854f13dc8d284cb10561bac5bb838f1751052e00c840d082e361a084c2a5040a1214153831f064a0a941028485054e0c7c1d290c709f213d42798ba316362f2c48f92651d022d040a581090451052e10285550719042627984f9054a081424282a7063e0e9427a8bcb24ca2d045d183f51d02247c8638b1b080e0e841cf8109151a501c0a54407854a081424282a7063e0e941c9c02708c10c7e00c86e709f213dc17b831f173e2ea425b8b51087e49945bb838f0dd61c8c6088bab27924b346ce438f89ee2d4427c8b9f0dce461c9e492cd06bd0c7e00c86e709f213d427b844908722f045e28b8116ba499459f831f230e27d418e835f8782465a18fc4f709f213d45e09265167e1b9c375871f0e4630445e48bc713ea0c7c6ce42f789ea13dc2798bc3174e0fb45ea42a7854a13dc279835f054e0bdc5e183ed174d0bde227872505ed0d7e15284f909ea0d7c22784450e4a10bc5d0435f847a0044102848509f213d4279835f089610ec5e58e81071e155449a856b04510e3e27984f906be10ec102848509ea2f2c9328b411d02431c58d823d00221d941c6c20509f213cc33186570cba052e57b8bd102962f4a1afc205090a0a9427c84f317460c962158e9685ef08f427c84f7088a461c19242a789f213d427b84f317aa11145e042a58032) (ReplayFast.packedGroup 6 0x3962168d01f1ec214a4714407b804e004403d406180c20b42199c33316ea0b5c16e8b2c898310ac20f44b98d923d8a25bc2ef208d0996209826481b3106406c40578ce2015a10dc1c90d6505ae01b816a8123024410d44b5800e4db219bc03d066d11e629d8478896750cc23144a386c216da07ec50301f90b2e0d08e108527099ca33425584aa0b2a143ca2b05920a4a137c26f050e3992250c1fb001e09b4334449b84c625821edc26312950f561dd88508737073c1cd83d528be06ec086911f071d0f56303860507360f5406e90ed150e121c11486dd114236a21eac1cf07362a1c53684b115050f3e103806721d50e6e15f839b0d46121c1ea439b857e0e6c35141fd8ca60bbc0fe43ad81920a247f642758a8a09d2030d1670cf2328202dc05b16162b6c16c8b7080b7018402d431586b6467c18a40ff879a03fa1d2c037006a00ac6f5438783fe14e2188c2030d4508a62638342833b029c1a18054832b004423083a508c505ae01a80331cd5057660b91d082a31c4c3878a6681ab1c3443a91aa81030e5c8c2405583fe034c040939100aa080c04086a30902450c2ac92fd083a132c204848707b2060c00282c30ca61e2c03584610bea4cec69c866f0b4e12d40a888e902e20eec06a82831e31054681a88611e3d02060208081090e120c1018da90dba01ac089810d00f210dc51e8311173601d455184df1561020602a820302a20f3c24d8481010105460ae819702a10576101804107b20e1c2ac849a82a3010402a820309361564240837b02a2001420e84b502d61a3c155815d09fe19920a8c06b2426006c0a8416b8d1e01e41bd80d30406126c0ae804114e2113c8ad813d03821bac0908641047d0576934862108de28f20a8c06b20e20eb42508229032a1bd48fb8cf5033a0aaa02ac3d9008201ac259815107b64a1c29185250ab2128c08382f90cda044c09b86a31b5228f40b5815d02c246d420280548947054494385590945054620e84b300aa108425b81f50082054403582350f02159c16144b7a06a40a41f487eb0efa4a0c78f44b5a07240ac81981d11e4112ce2f885e701a608fa253c54d0a6d10de03c84368947080c0ff849b856236a4351857c888f111c61b447d8d9212ec274447196de4dbc2588d9888df0b0c90a828304da3bd2236c0790e05015602c805488d7118423183f108690e9677c83a488b329c4089911e81ab26d406a904510ca26ac25589b081ab19946d380d488ab0f1c84e44478fa21d1c2c7444383061af221ec3b50dd2454494844378f22235a131c0a300e90086010807304c510c6321888d13a110be20e82be881b121c064440787664a3c44144018b3a379a1fbc03d15a10fd601d803919890fbe0e0926c87cf14ac2918d6087cb06ec086926c864b048c8f143158e261c345f84301804e118a15fc20107ae155c94390f3027d040614782610201052e218814a857b196483d42938b720c04346425984b2100426f84dd16fd09665bc83f71729093e144828b03f507e604c86bf262d076614e8cb683430a142e2416b84ce15c20b3c5690ade0f7a06dc0832265014611f81f70bd501363a7875f02e2106c3844019816203348b8926e800b032402884810202059c147855103ea080c00288230ee61dec3bc87750efe1d7c424872f01b623dc0b8816b052634647ac944f0ac64a8439b863f0b06286c306860b0d8e17dc00c8325009a1ea415f81e8800b0a3c0199015202200140ec4167a3960962028c0c900a2102497e85590202059c789841b1e1d059e0b381a12019059e20d824f20150146064803303ea080c0fc848d0ab24bf420e82592396489c0b8816702d60a4c0e3854d06ca037c68c8f592006158c67e85a901161dcc4308729104e17e42fb804d00a2185c309801884cb15341664259897e01d2127c0df116507e6064900d03f2068408041f98192403406f80330ab24bf4808841d02e2401c0fc875a844f1a242c341a1a0220af478941018c76389c06490131e2a00e480b87b303ea3d7c67e87730ef61dfc3a7810120120adc80093a51a8605c41128cb90a2a3e4a080d0170f663c540b884110599002e942877b00162212064ceaf01923aa420b90d11ccd03267338eaf1d66074475682b71d56040420e80c8820317d43028eb1020206846ea40c99d66399c757825903a23ab415b8eab25061dcc3e9824f1d6204046ea8d59261e0324113424f9d66399c757825903a23ab415b8eab06c24a0c3b9877f0fa615340e381f707ca080c73e80171baa350c2b288a5049e068c1ca424f856642bc2d5930d104e0bc4127860904ca3a5212cce67062a375412c8ea907ae3ac42a383b30796367c75543d587b204fa18ac3d91d5209661d98eb31cce096494c41019d66040420e8ead1d5e074473341019d62399c97e855903f604041ec8541263a1dcc3bd877721621d3c42092bd1d5a0c542bd862f0d461a242a182b7083a3aac1dd8b7d07b237540258eaf0d92161c3fe88370fa6210441a8ceb08421754746431588363aba10cc5950685069634985bb02110676299819d034a1ffc3ce821906290ee68b186a083fb00440fe43b78326414a182c205060a1a621d2c41d08690e8610286fe873f180c2dc41a983520f0c1e08e5c8353416c1e38e42816f06a405b405580aa10d21c7d37f283e12ac2588baa86f3)) (q (ReplayFast.packedGroup 6 0x118420e8311090e009c00886a30aae120c17c886506e216c2188c13f19c20c44329865b03390646177819101ce010c9c88027090e120c35190a510ca0db40ca83718ad60bfa1b6c2ef03220bb62439046832306446b5836d06220bb4a294311862204fa1b6cd6b0cb64df2080c10101910646177819682ff15440bf4147828e06421afcb33078610021acc21308e90c4e94b85fa8613474c5a742b58826393a12ec60f0939054638b815114d1094e32c8d3c82f3038412941458b5215841b08541104e012c1b090b10e5211a40a29394812b155c6b0409181ce4fcc17e81790122025412e42958c0e1c9a13fc33f27a23522125cd8f1e25079e141826b1d45075603c812d026600fc09b802703ea08fc0d291d908c106960138011018a0e149f84115826600fc09b802700221e44216870282131c6c1dc40f3821a029c00f80f3090e009c09b8011010610dc8fc836d061250646ff8fea81e7043432980a7026649642428487059e424409b801f2286009c0868137002203cc4688437099503ce8198f1f203a422c95340818306075200fc60504021554040801f0ad63584101813f0d261a5c013801122b613d423140818402079c00f82010102181407986fd24c6275a079c01f010207dc013801104021554084867d212203ca084c3e70d6a1842079c081040618141009133003e009c00882b50df6142c07940818406080489d9133021a007c013860503ee02043b681090dee164484884870022080489a831319a20d7c14a85eb06560dc45178a5b14a2045452241098402080c09f86050102164434b84872276009c00881a5086a1b3a079d15708c61184079827e8103044c040401f89e6121c01380110aaa007c2c98201040644ec302824b09e61214084850b0c9a501c22890b700a2457c366945c849708041ee91328213080406d802709e60434154801f0da61b442b481090b46155425a8f2e82130044668833b0466085408441898cd6135200fc4f3021a44d4100855509e6168c27c81f722ce036c302810d0312044c242866509ee440c1ff8a090e4e092c8a286d50bae2824100857b07a217fc21e885315860ccc3e1890706b2007a1ffc4f30b46155410080db09f2044c27b8665220633d4242844907a210fc21e83ff06da506227cc2a10a3106262d184f3040213e484584f30b4613e40fb8203076638c47b1903503123c7a27cc20101b6155408984f78cca4f4430e8312887b3f9c7d38fe11fc610f478244f5951a16ec8fc44f384020f7409f40f5a272009c0088065105203d226ac4d510ce4bca278c1b5037225721fac3f51cd513b66ec82771c1513963c380bc89af0a643ac44a1a34a46cc19d41bd8ac61bc20bec343037a05f2211c0a50d72029a1e6c557079a4ac220bd36b08c105ee086817a87e7194c302869d21d10f960ab934882fb23ac0be4329823a03d217fd2a322661bca153c4630caa0a9a005c54d00164bea16fc1b109b24bfa067ca47019e2a4216ccce90561078e51e8a39096228ba0f0c0492606078a0e1c4b1124d052e2b185611eed034e101908103fe405c7a5907f01a607ec13081e081a7070c101908105b20eec83581ff249e034c2f98011010604b4086814b0cda0b7c05a903d0dba271a0a5c0590906052a16fc0830386080c84082d901a607d41dd906b03fe04b46a781331f02158c9279017056e41dc1b1801100b23d2c0bf8041038e19b41c28fa50e9a16d43b98779104e1eac30482df0846003a16ccf4b040642040ff924f03ea16247c041c38406417c84081c3082e41fa0e1d05f07823d2c01e814306ea1f2439781f51f02317c0ff901682ff153499b41318d5a22ea06ac02712be04c40bf8aad100e01d406a8a9901462a1422484af14ed05fe9c88131954e035454c8131095a0bbc5564131954e035454c82d905fe2a9c0bf8a6723361ef43d281c301aa2a641678a4b05ae21fc064911b14aa04c42b342ff954e28ec17481c301aa2a642568aad0a724efa0bfc1c314ce05fc17f8a3a82ff090c18d8329037629540bf8aae85ff0c6455380d51532452416cc4ad1559070e089810d154e03dc51d8a67048601d48cd87c10ed24b0c55080d51532070c256904d1559070e5538a671476090c8cd87c1104201d48ef8aae81ab035416c810d00ea120c89f8865218e1bb45568a4b22b62a9c0e184a114cd0b661f28a6700ea0bfc013895f05b2028c54242d981aa142c55381c310fe0b5416c837b24c629dc2588aac8387035446a84e309b22a1455083810386474217fc0d509ae2a9c89283ef05d2067206ac02712be0fcc553880700ea06bc285882b155e2a840a484df14ce0bfc38680d510be18bc07b849089430b6c43f43f387ca01d426b83f31542128424880f70dba0c64961910f0f76466c53344a189ca135c3298661155a28ec53382dd10fd0b6626b86ed0dea19fc3398a4b155a2c7c51d82d909d90fce013895f11aa4744239867b263e1224a0383f30941139626b88d507ca01d427184d9150a2a848e88e81149a19eca0343e5824604340dd851707c9135e55784f109ca135c03a815d154113c62788a6705fe474a278c4ef05aa13b2277c1bb0bf913b643f8a668943098c54243db87b628c2137c66909420a14137410ba26644ec08544eb91da202c8d644e9821a411226ec33b270e0d0a266d24b2826) (ReplayFast.packedGroup 6 0x16143d0855f045903662fa8eef1e4601ac06c8f1682ab03f4061823d0bea0ab40aa8eef1e4601ac2d581ff074a3c5c3fc862282ab181415681770bea055a07ec0c30c0a17d428a80fd055a05dc0aa824502af151c01a81572506321411e85f503a5055606182ad00ae04ac11e85f51e0a3fb47f287f923e503f628a80c300ae04ac0b281550b7a1b6c9b080fd02aa087430281650a2a030c02b936119ea05dc1818245006a055c1329389205d091630281770bea09720aac1650a2a030c02b812b0c0a17d41b3815526c205dc07e824504bb01ac65281ff03e60e9478b8a571dcd0916302936102ee145402b8547006a055c47d826520364e243018607205e42ec2ac866482af18140bb85f503fe07cc71a883b1ec903f67828fed04ca3f92061c0c30d8a015c095823d12a6201c0ab8075014629b2061c23d018603f42278d8a81fb4cfc53d40c381861bd407e8a7b067247da07ec057025650541f240c380ae04ac12283e514ea296c38e8057025621fc30186a70b724b5c35b912d01fa030c91082e9216a10ec15342459f3e29ea0abc44f07c9015e177823d048a055c02b810d1b15091611e844f24be362a02bc60502ae015c87841578c0a1a8c52d83f30c0a10ec12e823d0cb64d84122827f23a612fc0ab427f92ea2e145738b11036a0b5c13f41578c0a39d40ab427f8bc20d545fa87c103ba1d5c1e7425d8476287a07fc01f040d01ae79180551bd20bac78e806b077a0f1c78c8177079a0adc34180ff1e363c7c21083e90fce007c424825d1e4901ae035848704fd01ae1758f1d05ce01ac7928f1f0dba1b2448782b90aae10bc78d800d097a15749188b9485733c9478f86c905d60b9c36e8f1d0c1e05dc3a884c9173a215c351872f213a0ae2175c2eb09060b0a175c2e700aa37a407b84811e4a3c7c17582f3878e04fc100817685d71b240b886dd0306279a117c22518764c44777822f1dcd0b9e78f841b07ae0f2c78c837b04fe121c2418f250ea21b7478e86c9092a2efc9e98bac857307cc773427f83064d4c03a425583a238b20bbc14905861b5c0c1807481bf022c06f87311915052607b8f2120724a0c3b987770fa621040a482551f3205dc02a82b7141638cc8138421090e0e5481d8513110240ca12ad2830eee21042a9901f090e40ec675903282ef154c80f4149a5061ddc420877b0e9e1dcc858854d006a40ac32c81d1011616a498a8caf07d21c042e99395035e05242ee81770ece427a0cec011025a06720d6c067039e09a43028255035a09fc11e823b00ea0a1c15c8a6d05bb12c454342b9847a0ae40518960857308f405182b8850f2574a0e8a65144a50ec55441ad84fe181412a838904d2073c11e806708760a1c0d642a78c0a09541c48269039e08f403381ad8f5a08f411d82a7035a29943898aa8854f08f4153812912c20ae62588952854f1d4c3aa87ed0f7e43fc5cc42878876324c2b99341271a181412a8269039e08f4033812b0f5a01d406782e7283a02cc06684b10eaa47445348aa3103e0b7a13fc1f511c909a60868079047a004403e85cc84ab34e499d4249847a362a11fc60500ad067601f8378822b131c0ce405780ae4bf42ac86a280af073c11e865508b6004499d8d3900ae01e408a944880af4cec69c81cf047a1c8432a845b032e10d41db84bf2286015c351801104761454245823f07f22a3211fd33b1a72450c31e823d26860c5c1758e7504fe362a11cc07d038211b2110c50b068507be00c8915020506b6532895d1b462a3a09cc559096900560138015025608fa00ac139040604e41f393d705aa00540f5812101524b7c12a86fd044248f200ad3d703d60b5409c82391d8a0894095801b0a1a0054947841682734f5c0f582d5040e089412481ef002b0b549eb8249035a00840f58125024202a40e086fd027200543c79464827302a437e81eb02420954092802904d204e2010d3d703d60b5405491670dfa19e4010835115a506b612493d705aa140c50f8ec5035a29e45a482dd13d906b69eb81eb05aa140c09080a904aa1bf40f78139035a09a611083e7040d06b69eb80a90dfa0b5428181ef25be04ac11c8ec5003606b423541ef85aa4f5c0f58125025602a437e82391d8a01f44738029018211aa095c1cf14e24f5c16a8d5303de19fc09584451b8104ae13482d527ae08f4095867f1aa618148438c27218e141c215843b09060a9c43d92cf168e197c5c6426985aa0bcc9eb412b9aa604ac08681bb237906b68d783af0ae646da0cac0e7050d064e29681ef196d0646237826901920a241398ef2821306440dd8193035a4e441b7802701ee010c09a8311090e1a8c85288f90af6044c2418107021221942678461085e06542108389235e1db446882b915ae01d418487df0fc2443c3e1817702922d9c4768be486131084184896d12ca25d44b483c905ae00ac808937b20050c265328309172e2fb45f08bdb0792032c24c43098e2e217c0a48a9e85730ae4284881d104a443c3e1830906da0dc425589ff139a26c44dd82d725390dc69ed936713910db64a184ab12890c261b683092022404c851900286db0db425588ed15aa2d84196891c86db4f6c47692c316950c261b684ab27b60c221b6cb6515fe0b5c5904311890e064409a904685db0f1c8ce419185de064482282ed032306449c8802708c6)))) (q (q (q (ReplayFast.packedGroup 6 0x120c24380430a16041c29f852322b602bc02d83af0dd6036403585cf017e0d240238d08817f132c12c9035082640a205dc04f0226201ca06850b27b5016e05d81bf27b5013e089805900e2070402d81070222456c41580af0dde013c17c80bf03e6019202dc50b01c6016c0e7880700b20b5407b8a3100ea2974207844d11420d743e08769023e046c5d8876b1779047e5d98911177d046e2bf844d081e29741ae87bf109a1ef443192c721ba1b942ec85db0e0e1fc448d89190c7218cc87040e380b2016c09780f715be201c03a81c10a16456c05780e30dd6046c0b082e313c9046e0d5842d09a1016e1778059839e142c403805b00ea07040388141023e042c899822f0226225c07b83112722456c37586ef14ba103c45081b10f7a1e940a3811b02be038c02c80be823701d42078a5d17562c645df811b05ae2cf490c824127f1057e52e8b07095e2eb45d48b150c6e15fc0c4414795be2bac2578a3c81c72dfc12e8b7d05762de202dd39100e2044c0859133100e016c15f90f30906121c285915b0a4a1bac267834308c20a4c9c08a3e80b7142c0e080710282047c0858113112e038c02d93d71ded038e8ad86eb038201c489d80e3022644cc0a0889705fe1f54290852d1df6134423f83be80f7062c129405b880e345c02d85c9066501c609b8079039e08bc096803f038207d40d2838c809f01c421f915b0dd6013c03d834f09a20f2403e913880f7013c8ad86eb00b304441a783c8809f46bc8ad87230dd61bb440381c123b2004c00d801d00b2013c18b834502c24b341a784cb0906044c23c833f05a62794100913080e307040578807038247641d983d307a20f2c0a3804700f6013c0b092cd02260cfc06c802b00e21cfc6468775091e31842284147a2f2456c39186ef0dd61c141d8849b0a560f444038075081e07048ec8a5d020e0c44088811302be0f244508efb2552024c19b835b18de06ac8b487c1022e12641a18da904962cf455e8146893714841e5915b0e4607048ec90ed21bd12660788cd5234a10fc2ea44958b2219c43524475a6ba0c2213dc26304f511be372883088db0e4c180841d0dbd047608e8bee88d700549ec4469a4c211420d6c083035905462fa815088cf139426b44558d121152069c0d31cc1101e20383fc860b1a5418244318632119a026c03300990146302805080df0ef4037439f8c0e0e7a20bd14b08610256084809481df44dc077418b878e062a11ec3390c8608f420b435f83420d7a231d133021a3cba230cb9b147a117ea27868f0d1641f222ec43d150d11460358f1687f307fc90d43d99aca0f6412943eb87d606121fbc23b25650fd62fa8ffb1f164fdc783433787f2173a143c28905063fa211ec1b5047904ae1fb833707e9009e013812a833b009c0ce4021804e0a1a008c011004108e600882388887009c278405d804e0172014c011005107f601381fc80cb00440324437802210da21ec027093510c6013846a882f009c21843db804e0f6a028c02700a1102e0138cd08807009c3954127804e049a200c0270f590ffe01387e2863f009c18f435180220d4205ac01101690fe6008840287e700448da43e7804e4972057c027015d0f96013849e831b009c0c643dd804e1e5a1e7c02727d10f3601390248793004496843b9802248d21dbc02724cd0ed601384b2875f004477c43ab80224f821cac0271c950e260138ab2870b009ca0743798022501a1b8c02712990db600884a88137004404d436780224da21a4c01123190be600882f8868b00448364339804e2232195c01110d903a600880e88637004433743178022249218ac01112050c4600888d6861f004442c4309804e258a181c02712950bae013895c85cf009c4a842b9804e2582153c027129d09fe013894884eb009c4ab425d804e25c212ac02712cd092e013897a8493009c4ad4245804e256211ec027128d08be013845c845b009c22f421d804e2552108c02712f90046013801083e3029c06c41b183620c520a3c349028d079e20d8acc83a70a6c28c4157a556079c1254155890e0012098c80d076a0f04766403b807609d2095c3ab224a118206cce351c6203640bb812b1c52110c2438e370d12120c717860f1bd212749d9885c825737a406c81770e9a1dec3e783451c6103f601385e281b3080407e83d707a237a470c812b01b103f66f4813101fa38a2098c01f1c6e37a43028e3502620dbc0138285025627e4204840b08ba10ac716413184023862095ce29065622aa087c05714ed03f62178e3504aa38c206cc01f1c6d00de2bd836f226223ec6f4857b06de44c447d84190a82123c0248ee70af60dbc89888fb006e152c3e8874725b63c142a08419091e011c3e4872f0f8e1dfc85780271e3208bc94d857703e217d492e40c3a02e09e47d740b1824209a48ac40578476201c06180b10492113c11e805714b604ac18c80d90f8220843038343067608a4003830f14ea01d416f8a7281b3043c1aa81b512ed02c6061805714b604ac30285f501fa28bc53c80b101b205dc7828fed1f1200d43a680890b561dcc43084c3215e106c31b813104210366517936101b20ab2058c0c3145e296c0aa80b126c2036618d836714a102c60aa816514b608f407e8953036a015c0958a7925e61ee48888a1f016218142fa817701b2151c63587750e5e) (ReplayFast.packedGroup 6 0x3d2436485cb107e42c46458f3f090615e42d6404b8096012479a938d1dd102fe30280bf03e63ba205fc60500ba01bc2438e731e8e107479c85a906c63d0401581c901be120479f40bd83fe37c2037c05d00de107a047c05d081218142fa8e5d27ee380a037c05d089608ec28a806f0c0a07fc2fa810f016e021ea23805c80df017420486050bea416c7ce93f71e59017603783f900b901be037808f010e114c541807500ba0b54302860714ba227c43f8a8902ea0bec22b928102ed023e04384530882017416a83e114fa2a0c047926f04762882047c7f50f8643fc52e406f811e021c1d986050cb20f6412983cb04c63d1c833804b210601bc0bf80af890241e2047c23b010e11041f08453070a01d419c80a3063e09fc13a871909c6481c9374087900e023c1c28605010e201c047823b0cb2100403a805d05aa02bc05e87f501461f0c36183551a6610f418c8474817b11141f080a304fe49bc13a40af900e023c03a805d012623cc1c4409380ea0c9c0494099a6ba029a049c2e905de078a047c8070bea043c02e82d50c0a297403a81cf05d20bbc04783271461023e52e817706760e3c18f8d75096233e444e408985d20882043c05d03fe17d408786051cba0ef48338087088a013c0e083ef25ed021e30280871cba17d4087805d011e180c303808920e639747a3802f03e63df4024808b01263b7424190790e8605cc7ed82e30179024e52e82d505d20fe417782e300ea08f41ed845d02de05c4147818904f60952047c6050bea06a408740878c0a39742fa810f010e06a42fa810f0c0a02261de82b720cd021e30280be80bb17d4043810f0112502402e8605011e39741de90670ec202fa047c05d0836181404480870bea043c0478691077a395a047c60500ba1964043808928121d842fa810f0c0a1d8a043c0892812021c02e860508820774047826301ba121c2f9845d249e104c11d827f020609d2047d1d50113020c2fa810f039e09a411f845d09620c7a043c05d0c0a03b202ec05d00da020c02b406d839e0ecc11f82dd150501761cd940900ba08ec52e8a2100da08741d981dd0c0a17d49c68a7d196a35bc08185e10b52412429a406d8842297411d805d076650241cd86050bea01ec3b0806d200a3fe439c901480f7179c3028445073617d465a870b1ade01ec086812b1bb645cc14184350f1a1454297407b80ea4a0c3bb8a831082470c2e8406da8120fdc16790b5283101761cd805d0c0a416c94c8f4680bb297411d805708a611041cd86050bea01747968861144229f410e84430b5207ba02ec3a50c0a32342fa88fb06ea37c43e5851d10823bc428a86471e7101667fc8f1111f64052029c09300b9011e00182030065009e00383428007000c0198005211e3fec7f985a9004e3c1c12b8ff903ea31ac13288610f0a3d5c3b981af0ac61dfc85883e9064643ac02991cd1a85000e00280031f16011c77b83f50719014e1b0803503ea31ac7ab877300a6086c857877f039607a4304914701ae0acc98940479ff616ac0448f07044a1c541074003800a009c9938fe11fee3bdc0ba8002804f0014019807b1f523fec78382571ff201b43b9877b0eee210404380590e9e1dfc04780c9004e3e2c0758ff6804f00d488985151eae08940c38d43008e3fc41e9842b0476009a047c799011e089428a8f8b0b5602641b284fa81333fd42428ffd11023fda047c03522523e2c889914d01323d5c178818702f2011c0748ff4810f01b43b98ff900b23ea47fd8f0704ae071c138827716663f8406484851fea0d9430c882708ca169c7c5917d198219b2036c06d1ff501ee0028ffb1fe616a41b18fa91e0e095c7fc81c71a1e00d4847808b00da1dcc3bd877721621d3c42083e900e202ac98a90db0ba602cc35581af019a17e42fb83230ea60a942b08615104d01b69418f0680b3158c0fa8f56800700147fd86cb1e0e00d412b8ff918d6000c3bd87790eee1d3c3da8841015627cc04385f9233a0cc41978289074e09c417880c9185a3ea2006c22f039e116a002c033000a10dc019820302aa07d4002806d00b23c4478a8f0f1dca3c2c0e48563001a3c3202cc03300da079c101815502c64a0c3b9877521621cbc03d900f08be400c253858704ca1e1402c83e880f74a0c3bb88410ef221240e8879f20121b2428d406d806601b48038437000901b60198f13000a00d48088411090e034c0968203202a151c02081f5249e3d742b1813300f201b41dd853118d60b343c28faf0ee61dd40b6925321621cbc3c785831f220c8c047406d806a39ba019ce251bce02bc711807b1bf64a0c3bd87770e9e210471085ab00da386c20d88810066103471340eb883600ca057c06d1c360afc0368e1b083a02ba03dc07b015f387c0e88e2080f701b470d841d00f612040fc407b80da386c15b8e1d25061dd4397854d044e389a038c41302b500ce0b88033197101b6712836f1bce386c0368e2080b7048409e4059835e0c8a027c07100b2013c02d80af00f60fec05f80e3878e03ac15a8742817f196415e841120e501ee100807a815f016449d850b00b6013c03880af21e6120c089804307f60adc0838523066e025c202816123ce0e42057c1c1015e133421583c3077a345420d904080b7142c02c91c900b502ee2f485c080b70164089804f00e2070440380bb21e6)) (q (ReplayFast.packedGroup 6 0x47e00c81d481ab006406a411b8032105a08cc0190805045e00c881a822b00641ff410380320f9a075c0190a4d03a600c85ae81c700641f240df80320632066c01907b9032e00c83ce817f00641cb40bd80320eda05cc019076902c600c862a815f006450940ab80322daa04fc0190719026600c839281270064506408f8032274a045c0190459021e00c830080f700645b9406d80324c5c1e7934f07b901a6138800e80c7137c65c405da5a60d0202bc3c502ed00e693b85ce805b0c6404c402181720362005c033005a3c3c143800a803300e417385f50032043c2298a65036e015c52f823b143a17841a6844b14ba22e445a80210c0e181402e940905aa0ba417182ef145a290c534866b0e22018c0ef80690f4e0bdc23d86a900da1d4c3aa87ed103e49bc531850907c24f5425086da80db06dc875802b013e0daa034c1b710421fcc79b850880c7178435781172416098a02ec2e7036e297450e8a5f03ba07cc03d8103220a29a43ca8711104210442844039804217d400c810f08a6112c02b823b0c0e00e4302844300da01a416a940903ba517c03a91c300c609fc13a8309220a1e4c02e406380ea018c02e879304c629f48828a2080f712dc167849507325152034c34721fe21fc3e087b90eae1fcc034807b096e0bbc16784950732515407f4069a1fe1f043f9887f04fe09d410e80690d3d01ee8888129019600ac403807504c611740b4809d14fa230451084ad06a64714882858b0232128a036c5f50032043c229844b00ae08ec54782eb144a2a0c03d806d0f821fcc0518c53010e01d203dc5f50032043c229844b15060bac16a80a300ea13a4058941c80db110c1ae92f306aa1c34554831926ba2aaa034d26f07c2314c12491db0dc60c22031c165063e05948e18263151101763df8165233643fc18c82430d1e1ebc9ae8a3c804317d400c8083021d006602b823b0072006403381ff039e09a40fa81ad047a01d40108a5f143a01ec53240218766017409487530eaa1fb440f87bf11da00840fe8f01113100860318a8f144a00844908d53152d018e16f84b11b5e2a8c2398e9680bb0bac25582451e0212c415c401980ae08ec01c801904fe09d402e940903ba44141ea879480bb006417782b90962073c175401980ba015c11d80390032288c059806305aa01a4512844f00da2882031c03900c60f1c019406380c608ec00c805d059e286416b864b142d018e11d801900721a3c513401980ba06d402b823b00720f3400c806302521d543df808b05aa50240ee85350dc20d6c047868f1521023e18c805703fa2a4c476817b00e9022e81f88f1152607f45484063878e00e200cc039078e178402b83cd00ba06d411d8129003214d43a9875503ba44443df940904560b54104903f11e20d5418c8063089e022c54483e308622a92045c1fd04162a1c1f18aa280c701741d988070125017602b823b0072297c50e82e700ba29742278a65036e0f1c031812880f70b9c0db8063078e43aa031c7530fda0eec8e2405d900e0e1202bc441088a015c02e806314d629940fe806f896229a2036c80704c5018e031880700e901a638c82ec80c7018c02e816500d223cc121831d01460c241818dcd054d01a621d8165088a0c7a031c43b088a201c18f843b0882015c02e80690422018c17784b1049501a621d8a5d0e3206e402e844100ae08ec01c8a8900c607f416a835d09621f041e383691575018e403823b0882181421d805700d229743019409073601ec8d783f70aee018c33f839f061e1a9c2ad92cd000e44c202ec05d08762974222880700ea470c18f40698882015c21d81ff00d9017622080570c0a00e4034826900ba01a4222806f09c2136c043d1d7153d01be134844100ae00e41e383bb1c8d01a621d844500ea0c7c8e1838480bb10ac071404b868607c201cc05d0896017421d85f5021e00e4025860500d2502413481cf00ea06b43038f270af2121c09980bd022901a69c681f50bea043c01c8605061500e63028069009601742fa80ab00725024043808e80730174057837b0c0a01a402580af04d201d40e780390116405402e84090c0641ec03781751dba05dc243813309ba02f63518458815f00e41f0841f00b902ae05580390c0a01a4045804b202a01742048079047610ec1ca907b033a01bc76e40ab8c0a01a472e804b281201742fa80878876112c087938d061901a62fa805d081247cc01cc05d0c0a00e4839841d00d101be141818080d3181401c808720b500e602e84090bea00e405e93f7205a0174204860521a23e7201cc60520de017420486050072434482540398c0a00e4768805d081218142fa848721ce41d201cc04b0c0a40142a6805d081217d41418039084a300c3c6877b0b4e3e843a7805d081205c405580851b11012e30285f500ba102402580bf23e641ec01a806f00d2143c0bf84871dba05c465787492162322c05740698c0a17d402e8409009602fc8f9907b0896043c045803500de1e14166817502e205dc76e81370906397483c806902e63f6c303860308cd02fe025803500de017420486050bea02fc83790730f364a0c43090750ef6169c2d584870e9e3e8411d8ed1043e05c4a1a40bf80de02f620e805c8097012c30280bc809700ac037805d081218142fa8f471e82112c21d841d1e7216a402580bf06fa) (ReplayFast.packedGroup 6 0x45ec0678007212233d40f582c70592066424284a5032a514414a40cf80ba0a74067814e8167017406f80010166081a06fc05d053a031405a8d27019e4f5c7fe8ff90d1229e2067c0010206081a062c0710002147c1429404816b017414e80b5018a061400f8488818b07dc3b640b580ba000410386a30167040c848405d8002124402a829f000e188402e8c9721f24b2a040c1a9261a088a02ec001210d0156000813e808323bc1a1403f851e1f12007c00f0d123f02000c0830001000e7e085891ea100060ff800100e2019c001803f000a09f40208054807f000c01f81f5025a07fc0998079013e06940068437083d0106086811f0685005611b809e800707fc000807100ce000c020800504d60a0c130805b26b2005409c815701ca074420e8e9c802b00040388067000a016c04a8e750431000e00a8203191a05ac03381f503ae1dec3e78081008e000c02e4081800201c41418a2908d623940984015800201c400a805b0101005600082190ca6005202ec06703410056000807100ce098400a9411008d0056000807100ce005202dc27d028900568688261008d000608981ff0106080c03380010a160054020800500b64d643c58807224a281c16c809f03ea4fc402e405b8406000400a8067000a016c89288070f1610e402ec46b019e03541b884010bba02cc191878307162a6a00ac0010382201c00a850b013e01f40fa800d018a4fc416c805d0246188407c80b48007471c1e08002802b005400040b5824607d403c807d013e00a405a81730aea1bdc03940b5813e0484093878f2231005689281c122b60d44082819d0b010006043800103ea080c04f878b002a1564330864f032e04ec1b98237016a11c402a40b5813e02d41a040158002045c04f81f5013208d4246812911ca0faa000c38704063234133816b03b61dec3e7840900ce027c0fa807d00f2089406f801502f61f3c3af816b04ce19846b4847102ee0b0c7b08001084d005614f91670632102433081371ad20d9c02391a7002a0dc4a0e88d1189a01ba06fc1f5022e026411a8d0301be239408e41a1a1a2011a0cec6eb242d064616182771e9d062e17483428313107c04540f58da2001c36986530ab212040c0915506b2085410982310466186c1d585cf0e5a0dfc07a4181913644e20b6c66100e103ae8768070804b009403840e982220c441bc83a300c902561eb8201040604fc0fb82010226025402184870406102c21781290212142c2058071227644cc8ea81070382062c02e809a812b15ac04a40b1816209f41408f31078637d2058c0d9078611441429022815f042403d408f82fe075a027c04f010d0196083806480f703a40b681910162142c403809301420ba40388b31031215fc057808f065a01ea058c19101d2024c8fd86dd01420ba459884b115ad024e1d991fb0ab218bc0c880e902da120485a813f210e44e403880ab0a16021c204841d012502ae0e984f68127421409f82d50d8a47dc89f8093030202ac1388273078e373a055c23d13aa02c43de87a501d602ac4df4181878e3772075c23d13aa0d743de87a5137e15fc25880ea8127067411e8181012627520cec6d90e961b5c35887ee8323036417980e9876603a4243810d216a01c40c590b500e2142c1ab815c831b15741d4418b840202fc085829281d30ecc243810d02261b740438099083a0e0417c80e90096029c1e38148812712c4049846f09a906261278250830f044c038417382e602820c0c1c3141d05e60698de1051e37ca080c261020105ce3d1812282df0934045416d8402007c0504147828e00ca0b4c2e900e105961ac82150635058e59982cb1aa9058619a807082bf333c1e38be682bb03641e3817681fb03f404c411d87d6123205ac0b503fe08c417e82130cda045c01484810239030e0d080c2828b0a0c1614123855606440384117855e09bc03840e581ca09b41418efc81cb3a7c1358e7080a710cc02940a1851a02761588071945a0394038880708920f6a038c0e500e24e4451e4071860603540da80e50a16045c0ae812311be2b842ee80b3100e26ac9ed88ed0146465c49e87c1014202743ab87b70fe643ac8d8842925b61cf4858814509be01c2091c15d022e0354403812306060394285815f0f624d8c16d81a682bf12bc0af857f060606d40728ac111c623844d782db0312437441886310c6a170c2ed882b0ede2bd43f483e909d5048e072868302460cf20afc30315e62bec4d8415d822e1a0c18180d501ca142c53d8af90f6212bc199812315fd045e06a815f02c215fc072830301aa06d4189850b02ba045a0b0c30301ca201c4d580a308722b7a0afc0e50a16201c053415d88720392091c2e30382431c44b850726b6004c195807d07e645a2072ca2d060628e40728c4d10fe04f418c8a17024600b4053815f1451048e16a817a81cb28e409180e5146e13648fd807481cb057409191f701ca474447f412381ca28f451c88ff0962048c517920b00ea0cec26c8cf9146d0576072829128c6057447f40e585de03941489463043219da0afd1f70151056e041803282ab4c440248684828f0f0c7fc400380064fac8c080c8828319d4340401b84024752009c013003601e418b413d844a027a09bc41f07da026207ec4c1010d006600c80fc812b006404a4129803211b2084c0190211))) (q (q (ReplayFast.packedGroup 6 0x63201ecc8d000206a41fe8c6b0ee600f401f85531c8100fe1d980fd0fee001c00083c11c1637dc71f856303a238ec2428e3d06ca186497c846509760d2c6fe403d991a0ecc0008c6b0ee60ff40d483c707863dc40248039800e3f043fb803520aa0744825842b090a41440e6928d25f2021424984bb008900860388021007a00fc47d8071007e0f0401c403f800e0004276402180e2008401a8c8d000e075c3bd8745007e01242ef8b45287a48e40c7403f806a075c3bd87cf000e2da40c7927b2459008600383c3078e50f2006c003040207cc010848700e2001c750800d078e14a4003803f051206ca01fc007032100860018487004100f600380011a390086010800303e600041719139234e008e1a1809f01ea0cea010c0030ab20004011809f004208cc182921b001d008e0018021004500e6003800119e100be36886d3040a02ec1b6856f0281008e06581188043121c067400f8686027c19d86d10da608541b68a70801b001c00080d9051209c46e94009821a00e2001c0710402002401a81f3011e1dcc3bd877721621d3c420800d00e200d4047877b102a102400780212532000a010c0010352147c2048007083e01dc010834b0a0611f2006c00d1a4e000e038800700050036000803502fe001c1d9819b0a3e06a400692bd04f210ac7e683c71c1d003e03880070812008c94c8003816609e40078002804701c4000851f04f206a401a808f0ef61f3c3bb8841000e01dc9778ceb1f0900860038001076603f40cd400980e200bc10081f3000e00040048023029200842ef82c4805f001c1458068804708040f98009013e010c0038001026a04341a1833b27be1ae48aa819f1fde0602005c09700c900260388007007e0004667814d17ce07ec13c8e7b0a52343415b8e9d03a23a7a003c03d0046001c0008487210a01c404a802f00b6002406483ad051215340ae81d70ef601340054009805e00f40118007090e01c404a8183001205dc1448ed7281601d2004c023000e1564017803d03e6010428c82e522de035c00384870306000402583c70011010617180230ca6001c017803d090e00048b780d70126060c0f980010d7a00260009085263a1dec3a7875f0a8e01c42ef8d090012010414480fb02e23d8a020c2c31d0a3a240ba8ccc805f001c01184870272000487840238046015c01e81f305c6001c04a8041000203c484992250a66149431482f1010202440bb8e5f20fa42040ba802f083607443c490751f46107498b4091812a0104901809106f602a49848404815302a42ef8f811ef607447bc40a98002034c72d81d11ca9024604a804121e602441e385df14f63d9c7c086cb1ef5024600080d31cb6074420e8e5481030004038828b01b200bc04a81770c12023c3ba872f0ef2212422a84c909723d92020c0710002093c16180d902ee0a3c0ae85291ecd008e02b803d000e07cc04f80230086039c04891190dde04341144023813e089402b81f3000e02540bf803d00e2000402083b300460acc040875d01520a3c2628f7e81533a1c0f08c6a8103015c01e81f3013e089402080230566001c04083b30002421404a808f0ee61dec3bf8745079603140a581e51bf1020602b803d03e6027c112804100e20a3c1d98001210a001c04a808f0ee61dd4857872f015a30ec34480810c020a5c73c4023876600048428007012a01c40c280c7011e1dcc3bd90af0e8a008c05a828f1dba30ec74840238002421404a83b3011e1dec3a287730efe42bc03880a901be0f2c0628c3b0045037e000817926223e02020c05705c6015c01e9123018e032c04c850b008102a63ba872f0ee642bc038828f015a30ec05440cf8a1605f2063c2fd04bd031629481531eed02d60fd80010eba22c47bf4081876602540009085011e1dcc3e9828f0796020476a8e8711b63b32056c28f000205e422a8e88815339e42ef80228103180473785611d05015e00380570142010c01e8071012a0004103809f0b4207ac0f6888705260fcc0634057800e00f40388101008602543518001040e027c08180e3044a16840ec92251452494c30482f1000a0214017808f0ee61de48578849041a3e4c7c68f911f1e1a2424e403d85d200049a34023800238146e886251c01001e02b8023003e001c10081f70079015e01182010169008e06280ad20c203140568071010232340f9809f000e000402b92252126043401a82f10a6618a40eb92370b9e0c1c11b80231cda349c05380a8818b0b8c04040ad81020a6c14c84908103027c0038001040e07ac05a80710102424405640b580aa0a840038cb080af015c69384d28167000482e8e450bbe3dd2054c00105a1015e000824f0642015c06c403d80e202a401e81430002075c3bd80b304fa0a2c0198f5f282e1312059c7cf0e8a036461b83c319de3d9a056c0c51a4e02a61d3946920450206000807100b600cc06482891fc205dc1e2861e80bb03042e7400780ba0a740039091029d001e171800680471dec3e78773215e06a443c8080800f001c00f805d053a053c02e8007003e02b40fb80a9004602ca056c29d22821222011c59b0b260174000865123aa0a7419d834304b6142c0118373015a1bb40b740b38816001a054c007016a017414e8001017e328417e840b227602a437e923c800f02d402e829d0002081c0c980b307be) (ReplayFast.packedGroup 6 0x27409181730c42010c37b80528043201c2858341212e014a00ec0eb02d2017c00e81f502d205b408f80a102c2008200ec02503ea00740338169005e01d401cc4ef14e100be019802f283a12c453491c3156100ce52d8a75238629ea00ec1690039000e1008002806302c4014402f805e0f04023402980660f0c0184027807600aa010c117027e4fbc00ec0390082239401486fd023500061d9815b004e00c401080012315003e06c800f001a111c00e403b858605dc006803b00390026133800880c3059404f400180024f9a016c2670059017e9a3807080bb099c10c405b84ce0182008c09f04ce004202cc1a5013d015e13380f280ab099c052405380e6027a027c10500e10136133937c8097027c7cd80708093000405b40459e56027a021c641013d01061708070807f099c92a403d9c1201c201cc12500e100de1338184806b085404f403180023c1a017c0011e2100ae0008f04804f0004789402380023bb2010c0011dc900760008ee6802f0004785400f80023c92006c00108a1002e000814908a200dc79140078106001a004d13b027e027c2318237024e32da003c003040e027c0f580071cea42d451485a10d8a04fc00083b300663c4c77685ab005631d478383cb090e0022003c0070006099c8ea8342801300040198f111e2a18b4784400780e2000c24b8071000e0aa400180dc800f000c8ea800100060b04534807515620ae405191c3150e1124554400383fe201c000800b0012000c05780b68007002c004800302d20034646800302d2099c0f982ad0002114406c8031000d0036000806b24064162005c0010012002c646812b016e000c0b4826703e60ab4003400b8012002c177807a80170004035800300fe05a2004c00302d2099c0f9800d020e04440448009001e013c08880fd083e026421683f100c900260058008801f0034243816904ce044408381f3068620e488c809e801b05a4133800d004e0224006800322720bbc0b4826706863cbc32e800e801b124417182ef02d2099c006813928a5003689c82e305de07cc001816904ce00342408559065208840078559237244e401a864d0ab2021c04c8383083a0c54017809a801b00040f9816906fa057c006400383fe486c00140078002001c228400b8182027a001c02100161b742858003026a04bc00e83df03e6005c326865d033e04543c7831101d20e742df81888043002c011401d8016000c0b4920300020d5c035400b8016000c0c5850b02d2099c00b819f24ee0074326865d022900760b482670006062c285800b002e49dc0cf88390199005e08381110b9e017400e400b8006121c0f9818b0006142c41c83cb0086041c1bd811901720be400585ce800f036477381c506ed000e01c8021000e005c0f983b302d2099c8439139013e089400180a520c2455a01cc021004707cc1d9816904ce027c05382250005001e01081f302d2001c36e83568043005c1ef81690042062c13386d10da6059c84386d30ca6142c245865d06f2085c1d085bb0bd20622010c00103161b140f9801702560ecc0b48267237244e404f833b044a008492a8be705460534667815508320bd477540218ab645540468114801b003404f401d87be3ecc0298188802f00040f9816904ce421c87891b9227200842ac8481013e008c03584230156029428580ef22ae08cc8b78017003a0dec1dc806d017900d686a833e8043027c0f983b300020df40b48267001a0344035400d800208948dc826704520d0c19d86ef0d8a0bc40669255210a2f9c66781551cc63b8c6388eea8007000422880d90062000a003c00108d20004003806b02ee11447738751074a06f2003c00108a210647914003800205dc06c81551dcd000600181130001000e02a82e90003000c0388007001a000402f801f006900060388003001a00840038001013e00e400f80ff0b42040c01e8a29028e0162006c021000601c400380010af6151c006803f18920f1c04f8773044a1684857804104fa09ac6848fbb02b23e0a020c001008209c42824041807e001c7d48faf031e10547d5403f8002036413e8032801b000c000857b001900f673a9143188900e6003800101860d7c47d8162806b05dc13e82711f5900860018071000e008402f8487024500860018001012a0036003800d013e1684231400d80aa000e006800303e608040008021007a00e426692991c8200042668021007a00d46468071000e071c0eb92990ee6382c7218df71c7e158c0e88e3b008a38e4215803f090a38f201fc7f706ca186497c846509764d446fe4039840207cc001800d007e03b4010803d000200d46468071000e071c0eb818f0ee63f047b8905520b601240e8904b008a410c01c848520a20d9407081cb00823e72022c77f0fa60d846a186f9114a15940d182472575010627391e0807f08040068035191a075c3bd87cf10e208040068c8d006a075c3bb88410ef61d3c3b987f703e6000c010803d0a52483400381c71ea23dcc7b78f6903a2106c7b5842b007e010422485d514ba01147a691ff09d632e2020c1f31ed23dcc7b781d11ed610ac0038f510402323401a81d70eee21043bd874f0ee61fdc0458041008b121497c8f6c80833dcc7b7841b006a12ec3668f4d00c647fa01fcf730fee043c07e850b14f612142e18f6d06ca186494688270926)) (q (ReplayFast.packedGroup 4 0x140c04181f50056003400e83c1002100060098003000a025400f820303ee050c09f913b000e166c2d180010fb60484564805b006a0142003c003000a080c00d801f0026025400386dd01aa002c0a88005017e000c101801b00ea04fc07b913303ee025418c800914ea2474538832514e5002600980290fb6002401f9166800f01d49fe80068017000c00282032276006c0fb801f00261664852801500164d7438d806126c9002e00180050406006c03a801f0026025402e8007806200ca002c0050006517c06d80070106004c10380190206002c3ed802b06ae453c02a400b8106000c06e945f000e004c016800a800b000c002813f027a004c10380190206038c01087db0046021c04c831108120fc4210896f002d00868ea8075027e39d4084804900650016010811f0042000c0fa801d000a13bc27f4005800607d400e8013000a009c03f824300de5182002c021000607d400e807d00ce004c9b28a711aa61f6c0128005091500966a986b9006e11dc13780450da619741b6402180f201f40fa8003004204b409980590131008600181f5003a004c01c93fd06ae009a00ec0130d4639d4167805d00ae009c0918197005a06ec0264013802605a4101805e802705a402f8169003a0704009804b03ea01f411c81870382013c025803d0042) (q (ReplayFast.packedGroup 1 0x4403850b06ae4ff4001801f040607dc007400380260004403850b06ae4ff40018005021600ac9c887da800b004c00088070a160d5c9fe81770006) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29133 : (runProg 6 (evenMask 217) (s29133,get4 s29133 0) p29133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h76 h82 h84 h86 h88 h96 h104 h106 h110 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,Z7659,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5181,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1919,(R Z5962 u82 82),Z1919,Z1919⟩,⟨(R (R Z2885 u24 24) u40 40),Z6787,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z185 76),Z3886,(R Z7852 u118 118),(R u76 Z185 76)⟩,⟨Z1301,(R (R Z5385 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u106 Z2170 106),(R Z6186 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3068,Z7058,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u42 42),Z4566,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1480,Z5577,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6438,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4889,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u106 Z1755 106),Z5762,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6600,Z2668,Z2668⟩,⟨Z3500,(R Z7397 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7695 u118 118),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z5318 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6825 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u6 Z258 6),Z4176,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1324,(R (R Z5409 u22 22) u86 86),Z1324,Z1324⟩,⟨(R Z2236 u108 108),(R Z6224 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),Z7104,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4636,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1506,Z5642,Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z6487 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7245 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5085 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,Z5791,Z1800,Z1800⟩,⟨(R u84 Z2692 84),Z6663,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R Z7737 u110 110),(R u65 Z65 65)⟩,⟨Z1235,(R (R Z5340 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u104 Z2062 104),Z6108,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2989 u42 42),Z6845,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4277 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5513,Z1366,Z1366⟩,⟨Z2304,Z6264,Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z7125,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4757 u96 96),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5683,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R (R Z7287 u82 82) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5126,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u44 Z1832 44),Z5823,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2750 u118 118),(R Z6704 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3618,Z7594,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R Z7774 u118 118),(R u65 Z129 65)⟩,⟨Z1285,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1285,Z1285⟩,⟨(R u104 Z2081 104),(R Z6154 u110 110),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u106 Z3010 106),(R Z6883 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4389,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1423 76),Z5543,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2362,Z6316,Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R Z7172 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4797 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6570,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7343,Z3420,Z3420⟩⟩,⟨⟨Z935,Z5153,Z935,Z935⟩,⟨Z1871,Z5863,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6746 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3660,Z7633,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7666,(R u1 Z8 1)⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨Z2912,Z6807,Z2912,Z2912⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z4034,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1305,(R (R Z5389 u22 22) u86 86),Z1305,Z1305⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6196 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u44 Z3085 44),(R Z7066 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u106 Z495 106),Z4581,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1491,(R Z5604 u96 96),Z1491,Z1491⟩,⟨(R Z2478 u40 40),Z6446,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7229 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4894,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R Z2672 u20 20),(R Z6616 u110 110),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3524,Z7423,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7708 u110 110),(R u65 Z34 65)⟩,⟨Z1142,(R (R Z5327 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2002 u40 40),Z6018,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6829,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u6 Z271 6) u22 22),(R (R Z4258 u22 22) u86 86),(R (R u6 Z271 6) u22 22),(R (R u6 Z271 6) u22 22)⟩,⟨Z1333,(R (R Z5413 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2241,(R Z6231 u82 82),Z2241,Z2241⟩,⟨Z3124,Z7108,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4686,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,Z5649,Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z6495,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7249 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z5104 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5804,Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6672,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,Z7568,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7744 u110 110),(R u1 Z91 1)⟩,⟨Z1241,(R (R Z5348 u22 22) u86 86),Z1241,Z1241⟩,⟨(R u104 Z2067 104),Z6120,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u106 Z2994 106),Z6853,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z353,(R (R Z4292 u22 22) u86 86),Z353,Z353⟩,⟨Z1382,(R Z5521 u96 96),Z1382,Z1382⟩,⟨Z2339,(R Z6280 u110 110),Z2339,Z2339⟩,⟨Z3194,Z7134,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4784 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5711 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7291 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1841 u40 40),Z5827,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2767,(R Z6710 u118 118),Z2767,Z2767⟩,⟨Z3633,Z7604,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z148,Z3866,Z7795,Z148⟩,⟨Z1289,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1289,Z1289⟩,⟨Z2099,Z6159,Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R Z7042 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4456,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5550,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2369 u42 42),(R Z6336 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3247 63),(R Z7185 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u6 Z680 6),Z4834,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6580,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩,⟨⟨(R Z941 u20 20),Z5157,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z5868,Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6753 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7639 u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R (R Z7683 u110 110) u118 118),(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),Z5189,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u6 Z1933 6),Z5992,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u49 Z2921 49),(R Z6814 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4126 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R (R Z5395 u22 22) u86 86),Z1310,Z1310⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6203 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3093,Z7079,Z3093,Z3093⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4588,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1495,Z5613,Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7235 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5076 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1786,Z5780,Z1786,Z1786⟩,⟨(R u84 Z2682 84),(R Z6623 u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3539,(R Z7432 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7719 u110 110),(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),(R (R Z5331 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2010 104),(R Z6023 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2966,(R Z6835 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4266 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1340 u82 82),(R (R Z5417 u22 22) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 Z2259 44),Z6244,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3140 63),Z7115,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4708,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1526 u22 22),(R Z5659 u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2533 113),Z6522,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7256 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z5109,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5808,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,Z7577,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3831,Z7756,(R u1 Z102 1)⟩,⟨Z1259,(R (R Z5353 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u104 Z2071 104),Z6131,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3002,Z6860,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4299 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1392,(R Z5533 u96 96),Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6290,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3210,Z7149,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5719 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6559,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,Z7322,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1850 104),Z5833,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2777 u22 22),Z6733,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3641,(R Z7619 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3875,(R (R Z7813 u110 110) u118 118),(R (R Z165 u12 12) u20 20)⟩,⟨Z1293,(R (R Z5376 u22 22) u86 86),Z1293,Z1293⟩,⟨(R Z2108 u42 42),Z6168,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5558,Z1447,Z1447⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z7199 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u6 Z689 6),Z4859,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1733 u42 42),(R Z5750 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7359,Z3467,Z3467⟩⟩,⟨⟨Z969,Z5163,Z969,Z969⟩,⟨Z1901,Z5872,Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6761 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,Z7643,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7688,(R u65 Z22 65)⟩,⟨Z1069,(R (R Z5314 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u6 Z1943 6),Z5998,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u49 Z2932 49),Z6818,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R (R Z5405 u22 22) u86 86),Z1317,Z1317⟩,⟨(R u44 Z2193 44),(R (R Z6218 u82 82) u110 110),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3110,Z7097,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),Z4617,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,Z5623,Z1500,Z1500⟩,⟨(R u49 Z2517 49),(R Z6477 u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z7239 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5080 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨(R u84 Z2688 84),Z6628,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3553,Z7441,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7730 u118 118),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5336 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2058 104),(R Z6103 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2980,Z6839,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,Z5477,Z1355,Z1355⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6254,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u127 Z3154 127),Z7119,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4720,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1545,Z5670,Z1545,Z1545⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7269 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),Z5117,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z5812,Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R Z6699 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z7585,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R Z7765 u110 110),(R u65 Z118 65)⟩,⟨Z1273,(R (R Z5362 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u104 Z2077 104),Z6139,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3006,(R (R Z6879 u110 110) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4308 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,(R Z5538 u96 96),Z1398,Z1398⟩,⟨Z2352,Z6310,Z2352,Z2352⟩,⟨(R Z3226 u110 110),(R (R Z7168 u110 110) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4793 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z5723 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z6564 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R Z7339 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R Z888 u20 20),Z5148,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),Z5856,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),Z6738,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R Z7629 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3881,(R Z7840 u118 118),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1297,(R (R Z5380 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u106 Z2115 106),(R Z6175 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),Z7053,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4520 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1470,Z5565,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7218 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z709,Z4870,Z709,Z709⟩,⟨(R Z1737 u42 42),Z5756,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2645,(R Z6595 u118 118),Z2645,Z2645⟩,⟨Z3493,Z7376,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1004 84),Z5170,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1911,Z5950,Z1911,Z1911⟩,⟨Z2870,Z6778,Z2870,Z2870⟩,⟨Z3699,Z7649,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7663 u110 110),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5182,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1920,Z5966,Z1920,Z1920⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6790,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z3911 u22 22) u86 86),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1302,(R (R Z5386 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u106 Z2171 106),(R Z6190 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3071,Z7059,Z3071,Z3071⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4568,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1481,Z5581,Z1481,Z1481⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R Z7226 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4890,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u106 Z1756 106),Z5763,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2669 u20 20),Z6607,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7696,(R u65 Z29 65)⟩,⟨Z1075,(R (R Z5319 u22 22) u86 86),Z1075,Z1075⟩,⟨Z1989,(R Z6014 u110 110),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6826,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u6 Z262 6),Z4186,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1326,(R (R Z5410 u22 22) u86 86),Z1326,Z1326⟩,⟨(R Z2237 u108 108),(R (R Z6226 u82 82) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7105 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4675,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1507,Z5643,Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z6490,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5086 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1801,Z5792,Z1801,Z1801⟩,⟨(R u84 Z2693 84),Z6664,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3574,Z7487,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,Z7738,(R u65 Z70 65)⟩,⟨Z1236,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1236,Z1236⟩,⟨(R u104 Z2063 104),Z6111,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2990 u42 42),(R Z6846 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4278 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z5517,Z1370,Z1370⟩,⟨Z2318,Z6270,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7126 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4758,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5704,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),Z6540,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z793 79),Z5128,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1833 44),Z5824,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2755,Z6706,Z2755,Z2755⟩,⟨Z3619,Z7596,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7791 u110 110),(R u65 Z130 65)⟩,⟨Z1286,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1286,Z1286⟩,⟨(R u104 Z2082 104),(R Z6155 u110 110),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u106 Z3011 106),(R Z7037 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4391,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5545,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2363,Z6328,Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R Z7175 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R (R Z4798 u22 22) u86 86),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6571,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R Z7349 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R Z938 u20 20),Z5154,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,Z7634,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7674 u110 110),(R u1 Z9 1)⟩,⟨Z1038,Z5186,Z1038,Z1038⟩,⟨Z1930,Z5986,Z1930,Z1930⟩,⟨(R u49 Z2914 49),Z6808,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z4042,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1306,(R (R Z5391 u22 22) u86 86),Z1306,Z1306⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6198 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u44 Z3087 44),Z7067,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u76 Z497 76),Z4582,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1492,(R Z5605 u96 96),Z1492,Z1492⟩,⟨(R (R Z2503 u108 108) u110 110),Z6447,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3267 63),(R Z7230 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5073 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R Z2673 u20 20),Z6618,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3525,Z7424,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3769,Z7709,(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1153 u24 24),(R (R Z5328 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),Z6019,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),Z6830,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u6 Z272 6) u22 22),(R (R Z4259 u22 22) u86 86),(R (R u6 Z272 6) u22 22),(R (R u6 Z272 6) u22 22)⟩,⟨(R Z1335 u82 82),(R (R Z5414 u22 22) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u44 Z2247 44),(R Z6232 u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3127 63),Z7109,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4688,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5650,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6502,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7253 u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),Z5105,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z6690 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z7574 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z7745,(R u1 Z92 1)⟩,⟨Z1242,(R (R Z5349 u22 22) u86 86),Z1242,Z1242⟩,⟨(R u104 Z2068 104),Z6123,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2995,(R Z6854 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u6 Z354 6),(R (R Z4294 u22 22) u86 86),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1388,Z5522,Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z6282,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3197,Z7136,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4785 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5712 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6555 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R (R Z7292 u82 82) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5139 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),Z5828,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2774,(R Z6711 u118 118),Z2774,Z2774⟩,⟨Z3635,(R Z7608 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3868,(R Z7796 u118 118),(R (R Z162 u12 12) u20 20)⟩,⟨Z1290,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1290,Z1290⟩,⟨(R Z2104 u42 42),Z6160,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R Z7043 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4468,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1435 84),Z5553,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2370 u42 42),Z6338,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7187 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u6 Z682 6),(R Z4850 u96 96),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6586 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7354,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z948 84),Z5159,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1896,Z5869,Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R Z6754 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,Z7640,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R Z7684 u110 110),(R u65 Z19 65)⟩,⟨Z1063,Z5191,Z1063,Z1063⟩,⟨(R u6 Z1934 6),Z5994,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u49 Z2926 49),Z6815,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4127 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R (R Z5396 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2189,(R Z6204 u82 82),Z2189,Z2189⟩,⟨Z3099,Z7081,Z3099,Z3099⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4604,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1496,Z5615,Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1787,Z5781,Z1787,Z1787⟩,⟨(R u84 Z2683 84),(R Z6624 u118 118),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3540,Z7433,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3793,(R Z7727 u110 110),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u88 Z1159 88),(R (R Z5332 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨Z2969,Z6836,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4267 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5420 u96 96),Z1341,Z1341⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6246,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3151 127),(R Z7116 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4712,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1532,(R Z5661 u96 96),Z1532,Z1532⟩,⟨(R u113 Z2534 113),Z6524,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R (R Z7261 u82 82) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),Z5110,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u49 Z2718 49),(R (R Z6695 u110 110) u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3596,Z7578,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7757 u118 118),(R u1 Z104 1)⟩,⟨Z1260,(R (R Z5354 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u104 Z2073 104),Z6132,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3003 106),(R Z6861 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4300 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,(R Z5534 u96 96),Z1393,Z1393⟩,⟨Z2347,Z6291,Z2347,Z2347⟩,⟨Z3216,Z7151,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4789 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5720 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6560,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z7331,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5145 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1851 104),Z5834,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2778 u22 22),Z6735,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3642,Z7622,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3878,(R Z7815 u118 118),(R (R Z166 u12 12) u20 20)⟩,⟨Z1294,(R (R Z5377 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u106 Z2110 106),(R Z6170 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z7050 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4512,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5560,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7215 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,Z4862,Z690,Z690⟩,⟨(R Z1734 u42 42),(R Z5751 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2634 113),Z6591,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7360 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5164,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1905,Z5882,Z1905,Z1905⟩,⟨Z2855,(R (R Z6762 u82 82) u118 118),Z2855,Z2855⟩,⟨Z3686,Z7644,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7689,(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R (R Z5315 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u6 Z1944 6),Z5999,(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4154,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1318,(R (R Z5406 u22 22) u86 86),Z1318,Z1318⟩,⟨(R u44 Z2197 44),(R (R Z6219 u82 82) u110 110),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3112,Z7098,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4619,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,Z5628,Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6482,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z7240 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5082 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z5785,Z1796,Z1796⟩,⟨(R u84 Z2689 84),(R Z6659 u110 110),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3563,Z7444,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7731,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5337 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2059 104),(R Z6104 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2986 u42 42),Z6840,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z5479,Z1356,Z1356⟩,⟨Z2295,Z6255,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7120,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4724,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5676,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R Z7270 u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5121,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u44 Z1826 44),Z5813,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2743 113),(R Z6700 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7586 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7766 u118 118),(R u65 Z126 65)⟩,⟨Z1274,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1274,Z1274⟩,⟨(R u104 Z2078 104),Z6140,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u106 Z3007 106),(R Z6880 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4310 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R Z5539 u96 96),Z1401,Z1401⟩,⟨Z2356,Z6311,Z2356,Z2356⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7169 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4794 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R Z5724 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6566,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3412,Z7340,Z3412,Z3412⟩⟩,⟨⟨(R Z889 u22 22),Z5149,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1860,Z5857,Z1860,Z1860⟩,⟨(R u63 Z2811 63),Z6739,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R Z7630 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3882,(R (R Z7849 u110 110) u118 118),(R u76 Z176 76)⟩,⟨Z1298,(R (R Z5381 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u106 Z2116 106),(R Z6176 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),Z7055,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4546 u96 96),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1471,Z5572,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6414,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7219 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4874,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u106 Z1749 106),Z5757,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,(R Z6596 u118 118),Z2647,Z2647⟩,⟨Z3495,(R Z7394 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1005 84),Z5178,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1912,Z5958,Z1912,Z1912⟩,⟨(R (R Z2882 u24 24) u40 40),Z6781,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3701,(R Z7650 u118 118),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7664,(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),Z5183,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1922,Z5968,Z1922,Z1922⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6792,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z194,(R (R Z3986 u22 22) u86 86),Z194,Z194⟩,⟨Z1303,(R (R Z5387 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u106 Z2172 106),(R Z6194 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u44 Z3079 44),(R Z7064 u110 110),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u76 Z488 76),Z4574,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1482,Z5583,Z1482,Z1482⟩,⟨(R u44 Z2466 44),(R Z6444 u118 118),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3264,(R Z7227 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4891,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u106 Z1758 106),Z5764,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2670 u20 20),Z6608,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3517,Z7413,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7701 u110 110),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5323 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1990,(R Z6015 u110 110),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R Z6827 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u6 Z265 6),Z4188,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1327,(R (R Z5411 u22 22) u86 86),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R (R Z6228 u82 82) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),Z7106,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4678,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5645,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z7247 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5087 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨Z2694,(R Z6667 u118 118),Z2694,Z2694⟩,⟨Z3575,(R Z7488 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3816,(R Z7739 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z1238,(R (R Z5342 u22 22) u86 86),Z1238,Z1238⟩,⟨(R u104 Z2064 104),Z6112,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),Z6847,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4282 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,Z5518,Z1371,Z1371⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨Z3177,Z7127,Z3177,Z3177⟩⟩,⟨⟨Z618,Z4762,Z618,Z618⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z7289 u82 82) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z811,Z5134,Z811,Z811⟩,⟨Z1834,Z5825,Z1834,Z1834⟩,⟨Z2756,Z6707,Z2756,Z2756⟩,⟨Z3620,(R Z7601 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7793 u110 110),Z139⟩,⟨Z1287,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1287,Z1287⟩,⟨Z2095,(R Z6156 u110 110),Z2095,Z2095⟩,⟨Z3013,(R Z7040 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z437 65),Z4408,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),Z5546,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2364,(R Z6334 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z7176 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4822,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7351 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z939 u20 20),Z5155,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1885,Z5865,Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R Z6751 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7635,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7676 u118 118),(R u1 Z12 1)⟩,⟨(R Z1044 u22 22),Z5187,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u6 Z1931 6),Z5990,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u49 Z2917 49),Z6809,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1307,(R (R Z5392 u22 22) u86 86),Z1307,Z1307⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6200 u82 82),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u44 Z3088 44),Z7070,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4584,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1493,(R Z5607 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z6448,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z7232 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5074 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨Z2678,Z6619,Z2678,Z2678⟩,⟨Z3536,(R Z7430 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R Z7710 u118 118),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5329 u22 22) u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2007 104),Z6020,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,Z6831,Z2961,Z2961⟩⟩,⟨⟨(R (R u6 Z273 6) u22 22),(R (R Z4262 u22 22) u86 86),(R (R u6 Z273 6) u22 22),(R (R u6 Z273 6) u22 22)⟩,⟨(R Z1336 u82 82),(R (R Z5415 u22 22) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u44 Z2248 44),Z6236,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),Z7110,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4696,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1519,Z5652,Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z6518 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7254 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z758,Z5106,Z758,Z758⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨(R u49 Z2712 49),(R Z6691 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3589,Z7575,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7746 u118 118),(R u1 Z100 1)⟩,⟨Z1247,(R (R Z5350 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u104 Z2069 104),Z6128,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u106 Z2997 106),Z6855,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4297 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,Z5528,Z1389,Z1389⟩,⟨(R Z2343 u110 110),(R Z6286 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3199,Z7142,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4786 u22 22) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5713 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6556 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,Z7297,Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,Z5829,Z1847,Z1847⟩,⟨(R Z2775 u22 22),(R Z6712 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,Z7609,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R Z7806 u118 118),(R Z163 u12 12)⟩,⟨Z1291,(R (R Z5373 u22 22) u86 86),Z1291,Z1291⟩,⟨(R Z2105 u42 42),(R Z6163 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z7044 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4470 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1436 76),Z5554,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2371 u42 42),Z6340,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3249 127),(R Z7190 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4855 u96 96),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6587 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z949 84),Z5160,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1899,Z5870,Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R Z6755 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7641 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3747,(R Z7685 u118 118),(R u65 Z20 65)⟩,⟨Z1064,Z5192,Z1064,Z1064⟩,⟨Z1941,Z5995,Z1941,Z1941⟩,⟨(R u49 Z2927 49),(R Z6816 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1314,(R (R Z5403 u22 22) u86 86),Z1314,Z1314⟩,⟨(R u44 Z2191 44),(R Z6210 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3101,Z7095,Z3101,Z3101⟩⟩,⟨⟨(R u106 Z504 106),Z4606,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1497,Z5619,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6456,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7237 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5078 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,Z5782,Z1788,Z1788⟩,⟨Z2684,Z6626,Z2684,Z2684⟩,⟨Z3542,Z7436,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3794,(R (R Z7728 u110 110) u118 118),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u88 Z1162 88),(R (R Z5334 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨Z2976,(R Z6837 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,Z5427,Z1343,Z1343⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z6248,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨(R u127 Z3152 127),Z7117,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4714,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1533,Z5663,Z1533,Z1533⟩,⟨(R u113 Z2535 113),(R Z6526 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7262 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z5111,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z1820 44),Z5810,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2719 49),(R (R Z6696 u110 110) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,Z7580,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7763 u110 110),(R u65 Z115 65)⟩,⟨Z1262,(R (R Z5360 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u104 Z2074 104),Z6135,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3004,Z6862,Z3004,Z3004⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4302 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R Z5536 u96 96),Z1394,Z1394⟩,⟨Z2350,Z6292,Z2350,Z2350⟩,⟨(R (R Z3224 u110 110) u118 118),Z7160,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4790 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R Z5721 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6562 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z7332,Z3395,Z3395⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5146 u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨(R Z2779 u22 22),Z6736,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3644,(R Z7627 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3879,Z7816,(R (R Z167 u12 12) u20 20)⟩,⟨Z1295,(R (R Z5378 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u106 Z2112 106),(R Z6172 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4514 u96 96),Z455,Z455⟩,⟨Z1464,Z5561,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7216 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u6 Z691 6),Z4864,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1735,(R Z5752 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2635 113),Z6592,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7361,Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5166,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1906,Z5914,Z1906,Z1906⟩,⟨Z2859,(R Z6763 u82 82),Z2859,Z2859⟩,⟨Z3688,Z7646,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7693 u110 110),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z1951 104),Z6000,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2943 113),Z6820,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u6 Z249 6),Z4170,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1320,(R (R Z5407 u22 22) u86 86),Z1320,Z1320⟩,⟨(R u44 Z2198 44),(R (R Z6220 u82 82) u110 110),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3118 u108 108),Z7099,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4620,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1503,Z5638,Z1503,Z1503⟩,⟨(R u49 Z2522 49),Z6484,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3292 127),(R Z7242 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5083 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,Z5788,Z1798,Z1798⟩,⟨Z2690,(R Z6660 u110 110),Z2690,Z2690⟩,⟨Z3566,Z7450,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7732 u118 118),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5338 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2060 104),Z6106,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2987,Z6842,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4274 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7122,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4728,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5678,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7271 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),Z5123,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1827 44),Z5815,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2744 113),(R Z6702 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,Z7587,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,Z7767,(R u65 Z127 65)⟩,⟨Z1282,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1282,Z1282⟩,⟨(R u104 Z2079 104),Z6147,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u106 Z3008 106),(R Z6881 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5541 u96 96),Z1407,Z1407⟩,⟨Z2357,Z6312,Z2357,Z2357⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7170 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4795 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z5726 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6567,Z2594,Z2594⟩,⟨Z3417,(R Z7341 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z917,Z5151,Z917,Z917⟩,⟨(R u104 Z1863 104),Z5858,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),(R Z6744 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7631,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3884,(R Z7850 u110 110),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1299,(R (R Z5382 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2121,(R Z6182 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7056,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4550 u96 96),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1478,Z5573,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4875,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u106 Z1752 106),Z5759,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2659,Z6598,Z2659,Z2659⟩,⟨Z3496,(R Z7395 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1006 84),Z5179,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1913,Z5959,Z1913,Z1913⟩,⟨(R (R Z2883 u24 24) u40 40),Z6783,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3703,Z7651,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3730,(R Z7665 u118 118),(R u1 Z7 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5184,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6806,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z4010,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1304,(R (R Z5388 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z6195 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3080,Z7065,Z3080,Z3080⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4576,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1490,(R Z5599 u96 96),Z1490,Z1490⟩,⟨(R u44 Z2467 44),Z6445,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3265 63),(R Z7228 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4893,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1761,Z5766,Z1761,Z1761⟩,⟨(R Z2671 u20 20),(R Z6615 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3521,Z7422,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7702,(R u65 Z32 65)⟩,⟨Z1141,(R (R Z5325 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2001 u40 40),(R Z6016 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u6 Z270 6) u22 22),(R (R Z4254 u22 22) u86 86),(R (R u6 Z270 6) u22 22),(R (R u6 Z270 6) u22 22)⟩,⟨Z1330,(R (R Z5412 u22 22) u86 86),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R Z6230 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),Z7107,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5648,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6494,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u96 96),(R Z7248 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z752 79),Z5102,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5803,Z1809,Z1809⟩,⟨Z2700,(R Z6668 u118 118),Z2700,Z2700⟩,⟨Z3578,Z7567,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7742,Z88⟩,⟨Z1239,(R (R Z5344 u22 22) u86 86),Z1239,Z1239⟩,⟨(R u104 Z2065 104),Z6119,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z6852 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z349,(R (R Z4290 u22 22) u86 86),Z349,Z349⟩,⟨Z1381,Z5520,Z1381,Z1381⟩,⟨Z2338,(R Z6278 u110 110),Z2338,Z2338⟩,⟨Z3188,Z7128,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4764,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5708 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6547,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R (R Z7290 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5136,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z1838 44),Z5826,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2765,Z6708,Z2765,Z2765⟩,⟨Z3632,Z7602,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7794 u118 118),Z141⟩,⟨Z1288,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1288,Z1288⟩,⟨Z2096,Z6158,Z2096,Z2096⟩,⟨Z3018,(R Z7041 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1430 76),Z5547,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2368,(R Z6335 u110 110),Z2368,Z2368⟩,⟨(R u63 Z3244 63),(R Z7177 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u6 Z676 6),Z4829,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6579,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7352,Z3455,Z3455⟩⟩,⟨⟨(R Z940 u20 20),Z5156,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5867,Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R Z6752 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,Z7637,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R Z7682 u110 110),(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),Z5188,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1932,Z5991,Z1932,Z1932⟩,⟨(R u49 Z2920 49),Z6810,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4125 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,(R (R Z5393 u22 22) u86 86),Z1308,Z1308⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6202 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u44 Z3091 44),Z7071,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u76 Z499 76),Z4585,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1494,Z5608,Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6453,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5075 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,Z5779,Z1783,Z1783⟩,⟨Z2681,Z6620,Z2681,Z2681⟩,⟨Z3538,Z7431,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7711,(R u1 Z38 1)⟩,⟨(R u88 Z1156 88),(R (R Z5330 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2009 104),(R Z6022 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6833,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4263 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1338 u82 82),(R (R Z5416 u22 22) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2250 44),Z6242,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3137 63),(R Z7114 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4704,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1524 u22 22),(R Z5653 u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6519 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7255 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),Z5107,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨(R u49 Z2713 49),(R Z6692 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,(R Z7576 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z7747,(R u1 Z101 1)⟩,⟨Z1248,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1248,Z1248⟩,⟨(R u104 Z2070 104),Z6130,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u106 Z3001 106),(R Z6859 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4298 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R Z5532 u96 96),Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6288 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4787 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5716 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6558,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7321,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5143 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,Z5831,Z1848,Z1848⟩,⟨(R Z2776 u22 22),(R Z6731 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3639,Z7611,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R Z7812 u110 110),(R Z164 u20 20)⟩,⟨Z1292,(R (R Z5374 u22 22) u86 86),Z1292,Z1292⟩,⟨(R Z2107 u42 42),(R Z6164 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7045 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5555,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2372,Z6346,Z2372,Z2372⟩,⟨(R u127 Z3250 127),(R Z7191 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4856 u96 96),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1712,(R Z5749 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6588 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7358 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z952 84),Z5161,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,Z5871,Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R (R Z6760 u82 82) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3682,Z7642,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R Z7687 u118 118),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z5313 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u6 Z1942 6),Z5996,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u49 Z2929 49),Z6817,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1315,(R (R Z5404 u22 22) u86 86),Z1315,Z1315⟩,⟨(R u44 Z2192 44),(R Z6212 u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3108,Z7096,Z3108,Z3108⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨Z1499,Z5621,Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z6460,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),(R Z7238 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5079 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,Z5783,Z1789,Z1789⟩,⟨Z2687,Z6627,Z2687,Z2687⟩,⟨Z3543,(R Z7440 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3795,(R Z7729 u110 110),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1181,(R (R Z5335 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u104 Z2057 104),Z6028,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2978,Z6838,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1349,Z5469,Z1349,Z1349⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z6252,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨(R u127 Z3153 127),Z7118,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4716,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1536,Z5668,Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z6530,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7264 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R Z5116 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,Z5811,Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R Z6698 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7584 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R (R Z7764 u110 110) u118 118),(R u65 Z117 65)⟩,⟨Z1264,(R (R Z5361 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u104 Z2075 104),Z6136,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z3005 106),(R Z6878 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z406,(R (R Z4306 u22 22) u86 86),Z406,Z406⟩,⟨Z1395,(R Z5537 u96 96),Z1395,Z1395⟩,⟨Z2351,Z6306,Z2351,Z2351⟩,⟨(R Z3225 u118 118),(R Z7167 u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4791 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),(R Z5722 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6563 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z7333,Z3397,Z3397⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5147 u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1856 104),Z5855,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z6737,Z2806,Z2806⟩,⟨Z3645,(R (R Z7628 u110 110) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3880,(R Z7817 u118 118),(R u76 Z172 76)⟩,⟨Z1296,(R (R Z5379 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u106 Z2113 106),(R Z6174 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R Z7052 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4518 u96 96),Z459,Z459⟩,⟨Z1465,Z5562,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6411,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7217 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,Z4866,Z694,Z694⟩,⟨(R Z1736 u42 42),Z5755,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),(R Z6594 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z7369,Z3491,Z3491⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5168,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1907,Z5915,Z1907,Z1907⟩,⟨Z2860,Z6769,Z2860,Z2860⟩,⟨Z3697,(R Z7648 u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7694,(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R (R Z5317 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z6007,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2946 113),Z6821,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u6 Z251 6),Z4172,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨Z1321,(R (R Z5408 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2229,(R Z6222 u82 82),Z2229,Z2229⟩,⟨Z3119,(R Z7103 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4634,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1504,Z5639,Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6486 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R (R Z7244 u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5084 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,Z5790,Z1799,Z1799⟩,⟨(R u84 Z2691 84),Z6662,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3569,Z7458,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7733,(R u65 Z63 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5339 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2061 104),Z6107,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),(R Z6844 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4276 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5510 u96 96),Z1364,Z1364⟩,⟨Z2303,Z6260,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z7124 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4752 u22 22) u86 86),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1549 u96 96),Z5681,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2541,Z6538,Z2541,Z2541⟩,⟨Z3352,(R Z7280 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5125,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R Z6703 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7593 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R Z7768 u118 118),(R u65 Z128 65)⟩,⟨Z1283,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1283,Z1283⟩,⟨(R u104 Z2080 104),Z6148,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3009,Z6882,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),Z4381,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5542,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2358,Z6314,Z2358,Z2358⟩,⟨(R (R Z3229 u110 110) u118 118),Z7171,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4796 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5727 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6568,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,Z7342,Z3418,Z3418⟩⟩,⟨⟨Z934,Z5152,Z934,Z934⟩,⟨(R Z1868 u108 108),Z5859,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z6745,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3653,(R Z7632 u118 118),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3885,(R (R Z7851 u110 110) u118 118),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1300,(R (R Z5384 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2135,(R Z6184 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4554,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1479,Z5576,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6435 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7224 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4877,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u106 Z1753 106),Z5760,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,Z6599,Z2664,Z2664⟩,⟨Z3498,Z7396,Z3498,Z3498⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z5180,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1918,Z5960,Z1918,Z1918⟩,⟨(R (R Z2884 u24 24) u40 40),Z6784,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3704,Z7657,Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29133 ok29133)
