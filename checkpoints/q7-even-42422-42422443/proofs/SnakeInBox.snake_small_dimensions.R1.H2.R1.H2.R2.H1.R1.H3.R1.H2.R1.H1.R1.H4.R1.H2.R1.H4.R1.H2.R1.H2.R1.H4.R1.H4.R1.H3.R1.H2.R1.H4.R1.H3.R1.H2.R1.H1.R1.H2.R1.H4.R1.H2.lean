import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s26449 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 927837185985052718) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 945849386612178986) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662517) (lf 909818389160312868) (lf 16443662517) (lf 16443662517))) (node (node (lf 1812045835) (lf 810743601377476654) (lf 1812045835) (lf 1812045835)) (node (lf 92487031301390908245950482) (lf 900819986133090358) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 6124985639985762959368) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 1044926379995103270) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 7600869285471334072336) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 7896134315027861192776) (lf 4362543159) (lf 4362543159)) (node (lf 7047274567) (lf 74772696760328) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1044946171204288572) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 8855256896282189807644) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 891789698409218060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211047) (lf 1098955282677694476) (lf 7584211047) (lf 7584211047)) (lf 3326259))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 3825508361) (lf 7379517383576880857140) (lf 3825508361) (lf 3825508361)) (node (lf 1695889) (lf 115455096930364) (lf 1695889) (lf 1695889)) (node (lf 7986667575) (lf 945853783786012708) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 1116991674574110772) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579221) (lf 9298023806540972556346) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810651) (lf 828737101985251336) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672121417788) (lf 8117459203021131530290) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147925125) (lf 864770298393133072) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 1080981565829988428) (lf 136902151184567) (lf 136902151184567)) (node (lf 7584161893) (lf 9002920909869565952008) (lf 7584161893) (lf 7584161893)) (node (lf 3408145) (lf 8707809067571555745862) (lf 3408145) (lf 3408145))) (node (node (lf 990879889489084556) (lf 900805692481929244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687883271) (lf 801722103908155412) (lf 56630687883271) (lf 56630687883271)) (node (lf 13577380161132323242088) (lf 1098959680723779604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 8043645206227906461748) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443482323) (lf 115461539430482) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 5906071588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154239495) (lf 119857706909772) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299797) (lf 7896107289032050409536) (lf 64325524299797) (lf 64325524299797)) (node (lf 17181671584) (lf 8117315064743311228936) (lf 17181671584) (lf 17181671584)) (node (lf 1007735) (lf 9003001997752602951730) (lf 1007735) (lf 1007735))) (node (node (lf 5973155861) (lf 981863889644388368) (lf 5973155861) (lf 5973155861)) (node (lf 138001260109979) (lf 9298276037806919712880) (lf 138001260109979) (lf 138001260109979)) (node (lf 1117024664621449416) (lf 6789068428839538032652) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391773) (lf 1099005860212703320) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 8043744272225569259548) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 105015708942372) (lf 1646665) (lf 1646665)) (node (lf 17248952553) (lf 8707664924895688933396) (lf 17248952553) (lf 17248952553)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 8855364995867386429492) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360244374) (lf 1099005860212703327) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315284664) (lf 134148203937828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1224996691971768328) (lf 9150287701274697891856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 8043744292016778559552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 8117369107938839773192) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 9002920936257845018680) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 7600842270470639566876) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 945830694914506760) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224444023324234301610) (lf 828739303156154380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326245)) (node (node (lf 12953329821) (lf 819750794793762862) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 860280998456541222) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846315731) (lf 9002902902068126203924) (lf 16846315731) (lf 16846315731)) (lf 3211609)))) (node (node (node (node (lf 286727) (lf 3342691) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 1135002771931103278) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 105015306551346) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 1044926379994693668) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033517067) (lf 900815593925050414) (lf 5033517067) (lf 5033517067)) (node (lf 102816485367955) (lf 963870381587398710) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126020867820241050) (lf 666607515668217864) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732084845) (lf 828755793951522858) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 9150395787665754980368) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 8855401035659521736776) (lf 8120639543) (lf 8120639543)) (node (lf 16040927463) (lf 1098953083654209544) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 120952453791804) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 7600896313666168111132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526433) (lf 105012756414476) (lf 12953526433) (lf 12953526433)) (node (lf 7449731119) (lf 9003056020057410568204) (lf 7449731119) (lf 7449731119)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 1333122668064718856) (lf 9297978767246163886132) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 131955221397648) (lf 127550328922172) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130743) (lf 1098976173398310948) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797105876965343236) (lf 100066497495094) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299827) (lf 9298059835337991585850) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832853149) (lf 945830694041714696) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 909824987169898546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 712727) (lf 8855301925681393827856) (lf 712727) (lf 712727)) (node (lf 1116998273120780468) (lf 1117024657037197388) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8121032777) (lf 8707809033486695284744) (lf 8121032777) (lf 8121032777)) (node (lf 3522833) (lf 9003056051943247773766) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 8855337961075482624028) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 909808494965243924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723048) (lf 7453232284685629177876) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 1941645) (lf 900818886621462580) (lf 1941645) (lf 1941645)) (node (lf 1810581) (lf 1044950569250971730) (lf 1810581) (lf 1810581)) (node (lf 113643491687329514818043960) (lf 134148203708452) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222795) (lf 1080977171206242382) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 9298059838636526469184) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 6567806576947399835656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 945857082320977976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330573028833030750228) (lf 7896134284241535614992) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1126004372998078618) (lf 630578720997998600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449960523) (lf 8707529812508821061644) (lf 7449960523) (lf 7449960523)) (lf 3522845)) (node (node (lf 1237135) (lf 9150666010240467468316) (lf 1237135) (lf 1237135)) (node (lf 57730333745161) (lf 108858027065380) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986913395) (lf 8117396136133673811988) (lf 7986913395) (lf 7986913395)) (lf 3490127))) (node (node (node (lf 1140924421) (lf 1080953530431176720) (lf 1140924421) (lf 1140924421)) (node (lf 1433745) (lf 9298122882434240004148) (lf 1433745) (lf 1433745)) (node (lf 8120901719) (lf 6567671468958578475016) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 1099005860212703268) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 7379481334988652527632) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 8855419045659984740416) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852630117) (lf 828737102253850632) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 1062950674377670712) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 7084360458003596869660) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696718364) (lf 1044909887320743944) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68727060930661) (lf 9002839847275296391180) (lf 68727060930661) (lf 68727060930661)) (lf 3162411)) (node (node (lf 303139) (lf 7084387489496965791790) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 909832139229970470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007157) (lf 8707809040083765051412) (lf 2007157) (lf 2007157)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8855401021365870575662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 945860937456959544) (lf 16040714443) (lf 16040714443)) (node (lf 16443547829) (lf 828755793682972708) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624254603) (lf 981880387217866798) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 8855401025763917086774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605901) (lf 666607517547266056) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889492541) (lf 828760193877082162) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946329107) (lf 7600878292670588829712) (lf 1946329107) (lf 1946329107)) (node (lf 8120639541) (lf 9150666034429723279432) (lf 8120639541) (lf 8120639541)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 1062970465587003452) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1044912086343999500) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 828743699055018004) (lf 16040943791) (lf 16040943791)) (lf 3277117))) (node (node (node (lf 2483134469) (lf 3342709) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 7600896326860307644468) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 990900776048754758) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 945857082320945188) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 1080966176089964602) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286629) (lf 1116994970222952506) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353181) (lf 1062924286098178056) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 945853784188928050) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 7600959357463881646096) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8855401038958056620110) (lf 1531963) (lf 1531963)) (node (lf 136905372803301) (lf 1062924286098604040) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 8707908148962381332554) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 963856087936237596) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 81370236518420) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194345) (lf 6789203541226405904404) (lf 16175194345) (lf 16175194345)) (lf 3424585))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 9150485879449511854132) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587207) (lf 129749620555839) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 111056580591652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 6641530507245635469328) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 1080969471202000960) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876131) (lf 8117333079141820743688) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 1062950674377441336) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 9150548910053085855760) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 74773166325768) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 76971719819276) (lf 16846266603) (lf 16846266603)) (lf 3473695)) (node (node (lf 1318945) (lf 7084360467899201519662) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 12818513956) (lf 15638012103) (lf 15638012103)) (node (lf 7986896979) (lf 909808493555843092) (lf 7986896979) (lf 7986896979)) (lf 3227987))) (node (node (node (lf 598025) (lf 864780749122306076) (lf 598025) (lf 598025)) (node (lf 1581201) (lf 9298239976024551850036) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 7453115184498247565320) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 801731999043043366) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 8043564121643404345360) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 9298239982621621616704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 828737104132898824) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 9003002001051137835064) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 7896017197248293535772) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 666609717040283660) (lf 516151) (lf 516151)) (node (lf 13429788191944845590604) (lf 891789697939456012) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3326251)) (node (node (lf 1368227) (lf 8855301942174068244526) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 105014501244966) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681396) (lf 8560280123490093989908) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3178845)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 9298239972726016966702) (lf 7046750245) (lf 7046750245)) (node (lf 1695945) (lf 990893079467360312) (lf 1695945) (lf 1695945)) (node (lf 8121147479) (lf 828760191729549348) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 837768497676632116) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 864793388137316410) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846287716428) (lf 9002677715489687502856) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 68726792364093) (lf 1044932977064640562) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312403) (lf 837748700628860944) (lf 10537312403) (lf 10537312403)) (node (lf 8120705081) (lf 981897974504865868) (lf 8120705081) (lf 8120705081)) (node (lf 15503777959) (lf 909801897425715208) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 7748542346939895201862) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 8043645193033766928412) (lf 121506572181645) (lf 121506572181645)) (node (lf 1876101) (lf 81370236092436) (lf 1876101) (lf 1876101)) (node (lf 8855513644349823500462) (lf 81369766330388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375425))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 15772016811) (lf 7379562419573154644020) (lf 15772016811) (lf 15772016811)) (node (lf 16309248211) (lf 111057050468426) (lf 16309248211) (lf 16309248211)) (node (lf 66528440393833) (lf 1062950674377408548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140973579) (lf 1080969474624847936) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864357) (lf 9298239979323086733370) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 6789149491433807593480) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 990889780731117618) (lf 1056891) (lf 1056891))) (node (node (lf 963870385950048390) (lf 9150485859658302554128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 9298140915524447191126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664621465828) (lf 8707908112678497615880) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473689) (lf 8707908153360427843666) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 1134992876326453276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583378350214) (lf 1062930883168428052) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177961) (lf 7748434233061047418900) (lf 16175177961) (lf 16175177961)) (lf 3260747))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 981883680853688372) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 1044956066809110620) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 115454627168292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035172900632860393480) (lf 702640711807500304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508531) (lf 8043708263219759530048) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990891) (lf 7305712368694143107080) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 909828285704781880) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 9298275985030361579536) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 74773166522376) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 747674507984289804) (lf 16040943787) (lf 16040943787)) (lf 3195173)) (node (node (lf 270353) (lf 8043591159733843034158) (lf 270353) (lf 270353)) (node (lf 1908937) (lf 127550328922148) (lf 1908937) (lf 1908937)) (node (lf 16577896691) (lf 1044916484390223892) (lf 16577896691) (lf 16577896691)) (lf 3359063))) (node (node (node (lf 109960357789828) (lf 85767007789084) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 864791189114060854) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 8559919828922833928200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 8560118003799113007142) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 6862999522521609830416) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 981894675969966152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007269) (lf 9002839845076273135624) (lf 2007269) (lf 2007269)) (node (lf 2105593) (lf 108857557303356) (lf 2105593) (lf 2105593))) (node (node (lf 33537319477269) (lf 9297969746852769595420) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 860285394758287372) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 8560235083095773691916) (lf 16980484325) (lf 16980484325)) (lf 3162419)) (node (node (lf 1368103) (lf 7896107279136445759534) (lf 1368103) (lf 1368103)) (node (lf 128657491845258) (lf 1098983323579875366) (lf 128657491845258) (lf 128657491845258)) (node (lf 139104933028083) (lf 765703198936973348) (lf 139104933028083) (lf 139104933028083)) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 963865983540887598) (lf 56628003266567) (lf 56628003266567)) (node (lf 1495254456089550922) (lf 105014769680426) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 139104933028069) (lf 945847186716147748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 819750800632234030) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 8855337975369133785142) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 6272559592575707807752) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 8560280133385698639910) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 7896017190651223769104) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8855365006862502707272) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 990866690986704904) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 115454627168316) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 7084387479601361141788) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 909804096918732812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 8560280119092047478796) (lf 7584211023) (lf 7584211023)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 7046897701) (lf 819754093328646196) (lf 7046897701) (lf 7046897701)) (node (lf 1974473) (lf 12818513980) (lf 1974473) (lf 1974473)) (node (lf 16712130803) (lf 97862440861732) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143932939) (lf 1135006073083625524) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864371) (lf 900822185156345914) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353243) (lf 74770817515528) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 8560181060790966075442) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 810733704834072708) (lf 7600923328666862616592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1117010363385823308) (lf 136902151184565) (lf 136902151184565)) (node (lf 66528037642313) (lf 945830694444744712) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 1044943972181147718) (lf 3440913) (lf 3440913))) (node (node (lf 990878240020267148) (lf 7600959364060951412764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848834) (lf 860288693830090772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13577380161132323242088) (lf 6567788569145960087572) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 8855301945472603127860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007251) (lf 115455096979538) (lf 2007251) (lf 2007251)) (node (lf 66527500640313) (lf 120952453562404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301985295) (lf 131952334995532) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 8043681241621995257920) (lf 64324987297813) (lf 64324987297813)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 9003056040948131495986) (lf 1007727) (lf 1007727))) (node (node (lf 5973155849) (lf 1080943082922934288) (lf 5973155849) (lf 5973155849)) (node (lf 138001260044443) (lf 105014501302310) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 666609714691473420) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 8707908158857985982556) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 8855401011470265925660) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 101161445556260) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974505) (lf 9002812830075578630164) (lf 1974505) (lf 1974505)) (lf 3408207))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 9150512901047276126260) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 5460866824533992112136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933496) (lf 1044956066809085988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731956877) (lf 9297861653864642740240) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 8855401031261475225664) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 8560090965708674318344) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 945857082723811384) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 8855220867485170778140) (lf 12550627475) (lf 12550627475)) (node (lf 11658630518499585720348) (lf 74772696784904) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1941613) (lf 8117396131735627300876) (lf 1941613) (lf 1941613)) (lf 3211559)) (node (node (lf 1319069) (lf 8855256906177794457646) (lf 1319069) (lf 1319069)) (node (lf 58829979623499) (lf 860285396503117862) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846315699) (lf 8560199058696801173524) (lf 16846315699) (lf 16846315699)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 8855364992568851546158) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 105015708975160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114357) (lf 1062940778772611108) (lf 16712114357) (lf 16712114357))) (node (node (lf 9597722763) (lf 95668450983982) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 1080963973643862070) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126020867820175514) (lf 7305577260705321746440) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732019261) (lf 828755795830571050) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 9298122893429356281928) (lf 4362543157) (lf 4362543157)) (node (lf 16577798375) (lf 7453376393276635529224) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 127550328864828) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 8855274910680699322396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 76972190007308) (lf 17248559289) (lf 17248559289)) (node (lf 16175194347) (lf 747678904554389524) (lf 16175194347) (lf 16175194347)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 1333122668064702472) (lf 7084387492795500675124) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1728595) (lf 909835982755938374) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 101159096746020) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474035109892) (lf 1080963977066709046) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 927843783054819386) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766813) (lf 74772696563720) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 8117477217419641045042) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838659591) (lf 9150449830861283524624) (lf 5838659591) (lf 5838659591)) (node (lf 136351858475188) (lf 1135039055815114828) (lf 136351858475188) (lf 136351858475188)) (node (lf 108807751488355205487820872) (lf 9002956938666584981512) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178773) (lf 8560235117180634153034) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 9150485866255372320796) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 945860935041040404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200706664) (lf 8560036929110215540756) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 15839084684) (lf 7600959377255090946100) (lf 15839084684) (lf 15839084684)) (node (lf 2007189) (lf 120959097602136) (lf 2007189) (lf 2007189)) (node (lf 113643749955258445145505848) (lf 108857557303332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1135020366734786638) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 927847081589702720) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892581) (lf 765686707470549000) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 101160975827000) (lf 2105595) (lf 2105595))) (node (node (lf 10330573028832359645192) (lf 9298086833846011674640) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126004372998013082) (lf 666607515869544456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8255266891) (lf 747674506507878412) (lf 8255266891) (lf 8255266891)) (lf 3359007)) (node (node (lf 1564823) (lf 9298239962830412316700) (lf 1564823) (lf 1564823)) (node (lf 12101532535098123534344) (lf 111057050353700) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255348851) (lf 8560117993903508357140) (lf 8255348851) (lf 8255348851)) (lf 3539279))) (node (node (node (lf 139273) (lf 1134996725959720976) (lf 139273) (lf 139273)) (node (lf 1974447) (lf 8855419039062914973748) (lf 1974447) (lf 1974447)) (node (lf 8120901705) (lf 6789032397843495747592) (lf 8120901705) (lf 8120901705)) (node (lf 8389615707) (lf 1099008059235991588) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187981) (lf 783705505100316688) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 9150566950839874437184) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 7305739390291907379208) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 1098979471933505592) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 7379508363183486566428) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1062924286098661384) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 76971720015884) (lf 68727060930637) (lf 68727060930637)) (lf 3244331)) (node (node (lf 319523) (lf 837765193303277614) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 909818390569893926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867061) (lf 990873288056700948) (lf 68727597867061) (lf 68727597867061)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9298122879135705120814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 101160975851576) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513076) (lf 93462515236900) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476787339) (lf 1080959579020197934) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 9150666024534118629430) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398229021) (lf 8117233999950018412552) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366109) (lf 9002839868166017318962) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3557007381) (lf 8855256889685120040976) (lf 3557007381) (lf 3557007381)) (node (lf 8120639541) (lf 9298239987019668127816) (lf 8120639541) (lf 8120639541)) (node (lf 16040911015) (lf 8707754990291166740488) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 1098999263142838332) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 864776895462899740) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 1062926485121916940) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 81367887282196) (lf 16040911055) (lf 16040911055)) (lf 3309885))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 8855274923874838855732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 1044943972181205062) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 101160975794212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 105564055633984) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286613) (lf 1135009369000869946) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353181) (lf 1098953083654012936) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 8117513246216660074546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159239) (lf 7896107262643771342864) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 9298122896727891165262) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904835899593) (lf 1098953083654438920) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375385) (lf 9003056054142271029322) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 981870486714155036) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 990873288258060308) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194345) (lf 801722101559345172) (lf 16175194345) (lf 16175194345)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 9298059832039456702516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 129755190755416) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 990902974870536228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842263877932630150) (lf 6862891436130552741904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 1116998268757835840) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 1098979471933276216) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 9298122862643030704144) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 860278797419986952) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 990868890009763852) (lf 15906726091) (lf 15906726091)) (lf 3490079)) (node (node (lf 270365) (lf 7379508373079091216430) (lf 270365) (lf 270365)) (node (lf 13490512009) (lf 6376063012) (lf 13490512009) (lf 13490512009)) (node (lf 7986896947) (lf 945837291111677972) (lf 7986896947) (lf 7986896947)) (lf 3277139))) (node (node (node (lf 79174032212100) (lf 864776894858919964) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974465) (lf 9298276004821570879540) (lf 1974465) (lf 1974465)) (node (lf 50033349713947) (lf 7748263089678137262088) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 9002812839971183280166) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 8855220860888101011472) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9298276011418640646208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1908965) (lf 8117396129536604045320) (lf 1908965) (lf 1908965)) (node (lf 2105597) (lf 8707908139066776682552) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025421) (lf 8043591149838238384156) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 76972189581324) (lf 516143) (lf 516143)) (node (lf 16175177963) (lf 8560181039900245147660) (lf 16175177963) (lf 16175177963)) (lf 3359023)) (node (node (lf 1400995) (lf 9150449847353957941294) (lf 1400995) (lf 1400995)) (node (lf 128657491869899) (lf 990896932522786854) (lf 128657491869899) (lf 128657491869899)) (node (lf 13724918087124272316468) (lf 8707854076080038838292) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 9298276001523035996206) (lf 3825524745) (lf 3825524745)) (node (lf 16174932169) (lf 1044940129259290680) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 97860561813540) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 864790095440904244) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 7600923351756606799930) (lf 1482805) (lf 1482805)) (node (lf 1567303803656044572) (lf 747672307484622856) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 114852675792889672658419804) (lf 1098976173398392882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147925139) (lf 7896044212248988041232) (lf 12147925139) (lf 12147925139)) (node (lf 991289) (lf 1117005965339246668) (lf 991289) (lf 991289)) (node (lf 9076870068535266164902) (lf 8117477194329896861704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 8560199086184591867974) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 8855301932278463594524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15302459524) (lf 860278798225293332) (lf 15302459524) (lf 15302459524)) (node (lf 1974385) (lf 990873288056274964) (lf 1974385) (lf 1974385)) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 864790089602433076) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 990902975072010314) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122649) (lf 1098979471933243428) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1140973575) (lf 1135012670153392192) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864341) (lf 9298276008120105762874) (lf 64325255864341) (lf 64325255864341)) (node (lf 2105565) (lf 747672308961034248) (lf 2105565) (lf 2105565)) (node (lf 1056887) (lf 1044932977064869938) (lf 1056887) (lf 1056887))) (node (node (lf 1543675913) (lf 9298059812248247402512) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124557991190806554) (lf 9150666042126304673878) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1080992019110461640) (lf 9003056017858387312648) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490073) (lf 1044956066809086040) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 7896134290838605381660) (lf 1319067) (lf 1319067)) (node (lf 1035941177416278150) (lf 105014500835364) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17248952557) (lf 801722103438393364) (lf 17248952557) (lf 17248952557)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 1080962874132234292) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342726) (lf 1062970465587028060) (lf 135254360342726) (lf 135254360342726)) (node (lf 141303956185273) (lf 120952453791780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1224988445433233416) (lf 7600761199080276983824) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 8855365002464456196160) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925283) (lf 7453286321284087955464) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 8117477220718175928376) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 6641611578635998052380) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 891787499385962504) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250187) (lf 8560036924712169029644) (lf 16846250187) (lf 16846250187)) (lf 3227941)) (node (node (lf 532513) (lf 8855247898978539700270) (lf 532513) (lf 532513)) (node (lf 1646729) (lf 129749620613156) (lf 1646729) (lf 1646729)) (node (lf 16846332147) (lf 1062930883168141332) (lf 16846332147) (lf 16846332147)) (lf 3424599))) (node (node (node (lf 109960827576454) (lf 927831143905607708) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439284441139) (lf 7896071254737473241142) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 8707493781512778776584) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1044926379994873894) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 7084360451406527102992) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 1080973869248512072) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 891787497708158984) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 990900775847247932) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477261) (lf 7084369465202851627036) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 828739303625916428) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 990868890010189836) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227955)) (node (node (lf 3691372583) (lf 8855337970971087274030) (lf 3691372583) (lf 3691372583)) (node (lf 59929625469003) (lf 1098969576328912934) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114419) (lf 801731996492808228) (lf 16712114419) (lf 16712114419)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1080959575597350958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495245658989871116) (lf 990885382885965866) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16980582645) (lf 91265370996772) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033271307) (lf 837765199141748782) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 9298059833138968330294) (lf 102816619602099) (lf 102816619602099)) (node (lf 1126020867820241098) (lf 6567707497755597504520) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9298289549712696230074) (lf 8707908129171172032550) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 8043591143241168617488) (lf 14161191059) (lf 14161191059)) (node (lf 466999) (lf 9150512912042392404040) (lf 466999) (lf 466999)) (node (lf 7449927719) (lf 1044909887320457224) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 990907372917112892) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 7379535384781250838556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 945860934504169484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584210991) (lf 8707854071681992327180) (lf 7584210991) (lf 7584210991)) (lf 3424567))) (node (node (node (lf 729663413244969092) (lf 3506545) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046733833) (lf 8043600170231632674868) (lf 7046733833) (lf 7046733833)) (node (lf 1646737) (lf 6376063036) (lf 1646737) (lf 1646737)) (node (lf 16712130791) (lf 990889780730806308) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 1135006070465912884) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 8855337977568157040698) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832853149) (lf 891787497707962376) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 9002902918560800620594) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188423) (lf 7896071233846752313360) (lf 188423) (lf 188423)) (node (lf 105565532897460) (lf 1135024762163740748) (lf 105565532897460) (lf 105565532897460)) (node (lf 8121098345) (lf 8117513223126915891208) (lf 8121098345) (lf 8121098345)) (node (lf 3457297) (lf 1098987168514900038) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489035404) (lf 7896107269240841109532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 828743701672427540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792662171752) (lf 6789149498030877360148) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 1400973) (lf 9150449850652492824628) (lf 1400973) (lf 1400973)) (node (lf 1728661) (lf 990907373118521426) (lf 1728661) (lf 1728661)) (node (lf 113643749955258445950943288) (lf 127550328635428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956871) (lf 136350381572172) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 8855337980866691924032) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 8707610875103090622472) (lf 942183) (lf 942183)) (node (lf 974959) (lf 891813885987225656) (lf 974959) (lf 974959))) (node (node (lf 10330428900450144256008) (lf 1116971880478769168) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 855786745484361882) (lf 12818571352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742795) (lf 666609716570521612) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 9003056064037875679324) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 9150548916650155622428) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 6375833636) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105585) (lf 828743699323617300) (lf 2105585) (lf 2105585)) (lf 3440975))) (node (node (node (lf 1140924423) (lf 89619861962768) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959233624260750) (lf 9298086853637220974644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882121) (lf 630578717038575624) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 1062970465587003428) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187983) (lf 6641611572038928285712) (lf 1187983) (lf 1187983)) (node (lf 101717107957911) (lf 9150548936441364922432) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 8707664918298619166728) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 990893079266000952) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 6715425576528734748700) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696767540) (lf 74773166751752) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68727060930667) (lf 8560117989505461846028) (lf 68727060930667) (lf 68727060930667)) (lf 3424553)) (node (node (lf 1319057) (lf 9150404811357684154414) (lf 1319057) (lf 1319057)) (node (lf 50032947060747) (lf 860288695038050342) (lf 50032947060747) (lf 50032947060747)) (node (lf 16309182643) (lf 9002920916466635718676) (lf 16309182643) (lf 16309182643)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 9150512897748741242926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 101161445589048) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549861) (lf 1098969576328445988) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 927837191689322542) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 1135007169977614390) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020317460381850) (lf 7453151213295266594824) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727731888189) (lf 1044928579018129450) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 8855419050058031251528) (lf 4362543157) (lf 4362543157)) (node (lf 15638257863) (lf 7748524298456525225992) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 134148203937852) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 9150422815860589019164) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 990868890211549196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 765693303332306964) (lf 16175194343) (lf 16175194343)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 7379535397975390371892) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 945864779774967878) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 891813885987192868) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461060) (lf 102265520750650) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64324987412517) (lf 963872580610654266) (lf 64324987412517) (lf 64324987412517)) (node (lf 2072797) (lf 990866690986508296) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 8560199075189475590194) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838921751) (lf 9298023783451228373008) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 1135043453861691468) (lf 136352328261814) (lf 136352328261814)) (node (lf 136905372803303) (lf 990866690986934280) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 1044946171204403274) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 9298059818845317169180) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 945837291984273428) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192107241) (lf 9002758786880050085908) (lf 132507192107241) (lf 132507192107241)) (lf 3293511))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1433647) (lf 8043681235024925491252) (lf 1433647) (lf 1433647)) (node (lf 134155184259220) (lf 120952655151192) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955257345633878072) (lf 1044943972181000228) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222791) (lf 1135039058432458864) (lf 11745222791) (lf 11745222791)) (node (lf 101167217918100) (lf 963875879145537600) (lf 101167217918100) (lf 101167217918100)) (node (lf 1925349) (lf 7305676339897124077576) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 990893079265771576) (lf 2105591) (lf 2105591))) (node (node (lf 10330573028833030750216) (lf 8043744265628499492880) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 9224227823600260169882) (lf 860268901815189512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 828739301008506892) (lf 7181262891) (lf 7181262891)) (lf 3408159)) (node (node (lf 1564815) (lf 9298275991627431346204) (lf 1564815) (lf 1564815)) (node (lf 1477237858288345096) (lf 115461539381284) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 7852679251) (lf 9002839851673342902292) (lf 7852679251) (lf 7852679251)) (lf 3162451))) (node (node (node (lf 4899086345) (lf 783715955829489692) (lf 4899086345) (lf 4899086345)) (node (lf 12953444497) (lf 9150566944242804670516) (lf 12953444497) (lf 12953444497)) (node (lf 1549304248486510664) (lf 630578718649188360) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389615675) (lf 8560054953404329705510) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 7600842263873569800208) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 9298140903429819285568) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 7453313342881852227592) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 8560280143281303289912) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 810733699934355484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1098953083654496264) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1044912086343712780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260715)) (node (node (lf 352291) (lf 7379562416274619760686) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 945860936248999974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13724936103172250681444) (lf 1044916484390453268) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 8855419035764380090414) (lf 3825524773) (lf 3825524773)) (node (lf 16040714439) (lf 105015709204536) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 93464394285092) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9298276005921082507318) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605853) (lf 8559955857719852957704) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 97862440943666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931262867980292) (lf 7084387473004291375120) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532537) (lf 9298276015816687157320) (lf 532537) (lf 532537)) (node (lf 16577781959) (lf 9002902895471056437256) (lf 16577781959) (lf 16577781959)) (node (lf 3457287) (lf 1062977062656868412) (lf 3457287) (lf 3457287))) (node (node (lf 88521223348365) (lf 7600923335263932383260) (lf 88521223348365) (lf 88521223348365)) (node (lf 1876169) (lf 1098983321835044876) (lf 1876169) (lf 1876169)) (node (lf 16040911023) (lf 891794094777729044) (lf 16040911023) (lf 16040911023)) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 9150422829054728552500) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 1062958370959122502) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 990893079265738788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 105558217089088) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 9298086856935755857978) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 6272640657369000624136) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 8560235103986494619698) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642887) (lf 8043681215233716191248) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232307) (lf 9298239990318203011150) (lf 67624059232307) (lf 67624059232307)) (node (lf 136905372803273) (lf 8560280116893024223240) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408153) (lf 1044950569250914386) (lf 3408153) (lf 3408153))) (node (node (lf 778263) (lf 1080949679992700956) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1044940126843371540) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974511) (lf 7305712375291212873748) (lf 1974511) (lf 1974511)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 927840484519936052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 129749620613208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283625) (lf 1044946171204288548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 1187857) (lf 1187857)) (node (lf 134152768102548) (lf 1135012667535753280) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 891813887195267128) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 9150666003643397701648) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 860288693024784392) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726059) (lf 1044912086343516172) (lf 15906726059) (lf 15906726059)) (lf 3522847)) (node (node (lf 2214830097) (lf 810743595539005486) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 120952655151140) (lf 15638012103) (lf 15638012103)) (node (lf 8255332403) (lf 81369766526996) (lf 8255332403) (lf 8255332403)) (lf 3293523))) (node (node (node (lf 900799099506311300) (lf 85767007526940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974417) (lf 7084387493895012302902) (lf 1974417) (lf 1974417)) (node (lf 104575551798932480008470554) (lf 630578720528236552) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 828753594928267302) (lf 16980599019) (lf 16980599019))) (node (node (lf 1812111379) (lf 9150368766067990708240) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 927851479636213832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 9003056044246666379320) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237069837) (lf 8855247889082935050268) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 860278797688422412) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 8560199054298754662412) (lf 16980484331) (lf 16980484331)) (lf 3506479)) (node (node (lf 1466531) (lf 900815588086579246) (lf 1466531) (lf 1466531)) (node (lf 119860593516682) (lf 1044940128051331110) (lf 119860593516682) (lf 119860593516682)) (node (lf 13724936101522781798452) (lf 8707908119275567382548) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 6863008549512073887796) (lf 7046897703) (lf 7046897703)) (node (lf 13893181585) (lf 1044936275599810616) (lf 13893181585) (lf 13893181585)) (node (lf 7986896951) (lf 891810587452260388) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 98961147199523) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 8855301948771138011194) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567320846287716380) (lf 765686706262540296) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658419772) (lf 7748524321546269409330) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626117) (lf 9297996761853464100880) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 1135020364117164108) (lf 106115288719541) (lf 106115288719541)) (node (lf 1908841) (lf 8560199052099731406856) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 945864779305205830) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 9150449837458353291292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 747678908379611156) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 1044916484390027284) (lf 62129856946281) (lf 62129856946281)) (lf 3440961))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 15772115115) (lf 7600923348458071916596) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970954113170) (lf 1044946171204460618) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528306077785) (lf 108856349261860) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 113260637044812) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 900825483691229248) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810593) (lf 7748380183268449107976) (lf 1810593) (lf 1810593)) (node (lf 1056879) (lf 1098976173398622258) (lf 1056879) (lf 1056879))) (node (node (lf 3825377289) (lf 927820693310636048) (lf 3825377289) (lf 3825377289)) (node (lf 102816351084699) (lf 9298239994716249522262) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117020816129425608) (lf 9003074032256896827400) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522841) (lf 1062970465587003480) (lf 3522841) (lf 3522841))) (node (node (lf 1319063) (lf 8855364982673246896156) (lf 1319063) (lf 1319063)) (node (lf 1035945575462789254) (lf 93464864047140) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974509) (lf 8117369114535909539860) (lf 1974509) (lf 1974509)) (lf 3375437))) (node (node (node (lf 13355901063) (lf 734172510832263184) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 1116991671688069172) (lf 11745419407) (lf 11745419407)) (node (lf 118211594469526) (lf 1062977062656868447) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153058410315284712) (lf 127550328864804) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224996691971784716) (lf 7895909104260166680592) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93694038668630720082395158) (lf 9150512907644345892928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990819) (lf 7748434226463977652232) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 8560199078488010473528) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 7084333436405832597532) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 909801897895477256) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250155) (lf 828739301277106188) (lf 16846250155) (lf 16846250155)) (lf 3260709)) (node (node (lf 4362346513) (lf 9150395804158429397038) (lf 4362346513) (lf 4362346513)) (node (lf 15638012041) (lf 134153237332004) (lf 15638012041) (lf 15638012041)) (node (lf 16443662515) (lf 1098959680723976212) (lf 16443662515) (lf 16443662515)) (lf 3473751))) (node (node (node (lf 109960827576452) (lf 1080953531236483100) (lf 109960827576452) (lf 109960827576452)) (node (lf 63225878470707) (lf 9150449851752004452406) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 9002641686692668473352) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1098969576328626214) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 7379508356586416799760) (lf 5570453523) (lf 5570453523)) (node (lf 3825655861) (lf 1117002666804346952) (lf 3825655861) (lf 3825655861)) (node (lf 7449944167) (lf 909801896486076424) (lf 7449944167) (lf 7449944167)) (node (lf 2105585) (lf 1044943972181000252) (lf 2105585) (lf 2105585))) (node (node (lf 33537050976269) (lf 819740899189112860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 76972189777932) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 1044912086343942156) (lf 1957999) (lf 1957999)) (lf 3277107)) (node (node (lf 6912598055) (lf 9150485876150976970798) (lf 6912598055) (lf 6912598055)) (node (lf 51132458688525) (lf 828755796300333098) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549875) (lf 828753594659684388) (lf 16980549875) (lf 16980549875)) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 1116988373153185838) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495254456089550860) (lf 860288695843356722) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 139104933028021) (lf 990883183660941348) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033287691) (lf 864786796906020910) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 927841584031563830) (lf 100617462112403) (lf 100617462112403)) (node (lf 990912328639266970) (lf 6789068426640514777096) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2072701) (lf 9003056034351061729318) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 8855247882485865283600) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 9298086864632337252424) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 1062924286098374664) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 1044950569250865212) (lf 3252619) (lf 3252619))) (node (node (lf 85837127537679366701088780) (lf 837755297698627612) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 945832893937762316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927727) (lf 8707908114877520871436) (lf 7449927727) (lf 7449927727)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 9150404814656219037748) (lf 7046897673) (lf 7046897673)) (node (lf 1974417) (lf 120952655151164) (lf 1974417) (lf 1974417)) (node (lf 16712130775) (lf 1044932977064558628) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 837769597188259894) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 9150485882748046737466) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353243) (lf 909801896485879816) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 7748542335944778924082) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 450583) (lf 8043645186436697161744) (lf 450583) (lf 450583)) (node (lf 1116998273120780468) (lf 1080983764853276748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7584161865) (lf 8560235080896750436360) (lf 7584161865) (lf 7584161865)) (node (lf 3490065) (lf 8560280150977884684358) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 8043681221830785957916) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 891794096455729172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723052) (lf 747678906030800916) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 1941675) (lf 9298023803242437673012) (lf 1941675) (lf 1941675)) (node (lf 2007261) (lf 1044950575089516626) (lf 2007261) (lf 2007261)) (node (lf 113643749955258445950812216) (lf 129749620326436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 138549404860492) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025331) (lf 9150485886046581620800) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 9002758780282980319240) (lf 942187) (lf 942187)) (node (lf 909407) (lf 909828284765143096) (lf 909407) (lf 909407))) (node (node (lf 10330573015638220111880) (lf 1134986279256686608) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1126004372998078634) (lf 860264503768612872) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742763) (lf 8559955859918876213260) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 9003074085033454960744) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 108864469516324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 828743701202665492) (lf 1990771) (lf 1990771)) (lf 3457359))) (node (node (node (lf 40133315338247) (lf 927831143100301328) (lf 40133315338247) (lf 40133315338247)) (node (lf 1581231) (lf 8855401024664405458996) (lf 1581231) (lf 1581231)) (node (lf 5973401673) (lf 6124949611188743929864) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410180968632) (lf 1062977062656868388) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731940489) (lf 6715398548333900709904) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 9298122889031309770816) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258149) (lf 9002812823478508863496) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 1044936275599753272) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 6862999529118679597084) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950108) (lf 990866691188293640) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68726792478797) (lf 8707691942095406694412) (lf 68726792478797) (lf 68726792478797)) (lf 3457321)) (node (node (lf 1581217) (lf 9297978763947629002798) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385855918146) (lf 105014501015590) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224480056519836713138) (lf 8560235087493820203028) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 9298086850338686091310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 891817741928415288) (lf 13893198023) (lf 13893198023)) (node (lf 16980549813) (lf 801734195516096548) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476770955) (lf 963865988708352046) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 7896134305132256542774) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 7748299118475156291592) (lf 1810525) (lf 1810525)) (node (lf 70926889558077) (lf 828760191998033970) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1220629) (lf 819734302119346192) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 9298140907827865796680) (lf 466997) (lf 466997)) (node (lf 15638257831) (lf 891787498916200456) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 1044956066809086012) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 9297996768450533867548) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1044912086343737356) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 801722100888141844) (lf 16040943823) (lf 16040943823)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 837768491838160948) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470404365078690807826) (lf 108858027212870) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 909828284765110308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246859) (lf 927843788759089210) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 1080966172667117626) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810589) (lf 1044909887320260616) (lf 1810589) (lf 1810589)) (node (lf 1153060609606975724) (lf 9002920932959310135346) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159251) (lf 900799095412162576) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261812) (lf 8043744299713359953998) (lf 136352328261812) (lf 136352328261812)) (node (lf 136904835915977) (lf 1044909887320686600) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 8560280153176907939914) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 927827290380402716) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 105013293285396) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194349) (lf 8560054943508725055508) (lf 16175194349) (lf 16175194349)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 8855337974269622157364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 127550328922200) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098987168514752548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706439) (lf 6420169578360718196752) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102578) (lf 981890277923455040) (lf 134152768102578) (lf 134152768102578)) (node (lf 1990885) (lf 765686709349597192) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1044936275599523896) (lf 2105583) (lf 2105583))) (node (node (lf 10330573028833030733832) (lf 8855401004873196158992) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 35738222026805) (lf 666607518017028104) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040960235) (lf 76969840771084) (lf 16040960235) (lf 16040960235)) (lf 3440927)) (node (node (lf 855771900466610318) (lf 6715425586424339398702) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1646791) (lf 115455096930340) (lf 1646791) (lf 1646791)) (node (lf 7852679219) (lf 891794094777925652) (lf 7852679219) (lf 7852679219)) (lf 3195219))) (node (node (node (lf 4899086345) (lf 819744752848519196) (lf 4899086345) (lf 4899086345)) (node (lf 16174817455) (lf 9150666023434607001652) (lf 16174817455) (lf 16174817455)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 801731997163995174) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187977) (lf 7895990169053459496976) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 9150666030031676768320) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906709733) (lf 7748461248061741924360) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 8707854095871248138296) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 7600869292068403839004) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 860268902083624972) (lf 516155) (lf 516155)) (node (lf 13429734148749317144652) (lf 1062926485121630220) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309867)) (node (node (lf 417827) (lf 864786791067549742) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 945847187588923430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582389300) (lf 1098959680724205588) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 9150666020136072118318) (lf 2617548809) (lf 2617548809)) (node (lf 1071970524325265550) (lf 101161445818424) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147495) (lf 1044928579017981988) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476885643) (lf 1135002774548742190) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 7379562422871689527354) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718491165) (lf 8707529810309797806088) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 990889780730888242) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626131) (lf 7379535378184181071888) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 963883575726948428) (lf 8120705081) (lf 8120705081)) (node (lf 16577781927) (lf 7748542312855034740744) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 1099005860212703292) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 7896071240443822080028) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646725) (lf 105013292859412) (lf 1646725) (lf 1646725)) (node (lf 16040714415) (lf 909808493555646484) (lf 16040714415) (lf 16040714415)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 9297996781644673400884) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 945866978798223434) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1044936275599491108) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 927847087293972544) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 9150666026733141884986) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 6567788562548890320904) (lf 778327) (lf 778327)) (node (lf 1153060609204256988) (lf 9002956961756329164850) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429905047) (lf 8855337954478412857360) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8855419057754612645974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150666052579048063176) (lf 8707854069482969071624) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424537) (lf 8560280157574954451026) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 1116978477548535836) (lf 778255) (lf 778255)) (node (lf 1035945575865450695) (lf 1044916484390510612) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175177961) (lf 7453286327881157722132) (lf 16175177961) (lf 16175177961)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 963869282075770932) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 134153237332056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283577) (lf 1098989367538040868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035172900632860393480) (lf 7379400270195359711248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 7896134310629814681664) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 801715504489578504) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 8560181064089500958776) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 9298239956233342550032) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 74771019038728) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 6789149493632830849036) (lf 16040943819) (lf 16040943819)) (lf 3178789)) (node (node (lf 4362346525) (lf 7600869301964008489006) (lf 4362346525) (lf 4362346525)) (node (lf 13490512009) (lf 127556167467044) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 990873288056471572) (lf 7718199347) (lf 7718199347)) (lf 3342675))) (node (node (node (lf 900799099506311300) (lf 89620667269148) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 837769591349788726) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 8117197971152999383048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 828753596807315494) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 9297942718657935556624) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 963880277192048712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1941733) (lf 8707691939896383438856) (lf 1941733) (lf 1941733)) (node (lf 17249018097) (lf 9003074058645175894072) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 9150395794262824747036) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 765688908842614796) (lf 1564859) (lf 1564859)) (node (lf 16980517101) (lf 945832893468000268) (lf 16980517101) (lf 16980517101)) (lf 3522863)) (node (node (lf 10773348927598900822020) (lf 7600959373956556062766) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128656686538890) (lf 1062954526560845862) (lf 128656686538890) (lf 128656686538890)) (node (lf 13724936103172250566708) (lf 9003056024455457079316) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3293533)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 7084369478396991160372) (lf 7046750217) (lf 7046750217)) (node (lf 1974479) (lf 111057050353724) (lf 1974479) (lf 1974479)) (node (lf 7986798679) (lf 909824986230177828) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 98961147322420) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 9150449853951027707962) (lf 31339638579237) (lf 31339638579237)) (node (lf 12839492372788972978204) (lf 801715503818375176) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672658288700) (lf 891810588660383794) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147990677) (lf 7379562399781945344016) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297269) (lf 981902372551442508) (lf 136901614297269) (lf 136901614297269)) (node (lf 7584161895) (lf 8707773004689676255240) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 8560235114981610897478) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489084564) (lf 9298023790048298139676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 765693306889125908) (lf 47834058006599) (lf 47834058006599)) (node (lf 70926084186217) (lf 1062930883167944724) (lf 70926084186217) (lf 70926084186217)) (lf 3473729))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 15771984011) (lf 7896071253637961613364) (lf 15771984011) (lf 15771984011)) (node (lf 1810643) (lf 1062960569982378058) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 115454224334884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 117658683621452) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 7600959383852160712768) (lf 64325524299813) (lf 64325524299813)) (node (lf 2105505) (lf 747672310840082440) (lf 2105505) (lf 2105505)) (node (lf 1056863) (lf 8560280139982768406578) (lf 1056863) (lf 1056863))) (node (node (lf 5972860937) (lf 963849490866470928) (lf 5972860937) (lf 5972860937)) (node (lf 138001260109995) (lf 9298239996915272777818) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465800) (lf 666609713080860684) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375389) (lf 1062977062656868440) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 9298086840443081441308) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442438) (lf 105015306240036) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17248952553) (lf 8560090972305744085012) (lf 17248952553) (lf 17248952553)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 1135006070465986612) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342678) (lf 1099005865245966440) (lf 135254360342678) (lf 135254360342678)) (node (lf 9445854497302812360888) (lf 129749620555812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1224996691971784712) (lf 8855139796094808195088) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 9298086860234290741312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089999768121016482) (lf 801715506368626696) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1153058960071049406) (lf 8707773031077955321912) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550643867) (lf 783712102170083356) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 945860934235734024) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 7453313345080875483148) (lf 15772246187) (lf 15772246187)) (lf 3309861)) (node (node (lf 10805813393) (lf 9297969756748374245422) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 134148203995172) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 8560181044298291658772) (lf 16577880243) (lf 16577880243)) (lf 3178841))) (node (node (node (lf 1138699) (lf 1116982328255512604) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 9298023804341949300790) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733373595) (lf 666607514057605128) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 7748542329347709157414) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 810727102864588816) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 1135017065582264392) (lf 4362543159) (lf 4362543159)) (node (lf 7986815079) (lf 945830694041911304) (lf 7986815079) (lf 7986815079)) (node (lf 2105537) (lf 111056580591676) (lf 2105537) (lf 2105537))) (node (node (lf 51129237020685) (lf 7600878299267658596380) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 891817738975625228) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211051) (lf 1062926485121859596) (lf 7584211051) (lf 7584211051)) (lf 3309875)) (node (node (lf 30239724199943) (lf 9298059828740921819182) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 909820589593149482) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576181) (lf 91263491948580) (lf 139104664576181) (lf 139104664576181)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p26449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e641d8838a00f02c40d150059a0a31e40be8c94a003400480281810306318a802cc9302fa31da801c50f0a7140066448c6d02fe340a7ffc053006e01ca7fec6cd0da61ab27fdc15d015e066a7fcc6f10aee1aba1d7c62f075e11827fbc06b12710d261bb83488ee31e5c3b84a7d862a0c1453e4ff582ce0d2a7f9c05304213fc628b85130dbd3fbe11a8346850307bc1404fed8cf20d22558cad3136e0d445584ee98de23ba21c6c6f507193db60f8850f04191dce7b687729fd702f412a434b86ee0d2a7f4c3770cf20d2a7f3c15f03413f9637185eb0d3d3f7e7ef8fe09fc716542c884de9fc307b404182329fbf3d9c38b4f539ea63f7c50f8319144d3f7e180830914893f7636986cb0cc93f6e372869e9fb307b404482328e5f1fec3974fd789da1f344208829063617ca398c7970e613f5626984d50d093d5e28c8f569fa713bc2878fb09fa31b5c36a86d304120be40e482649f9f0dd437f81e707193f362c28373017a094a7e5c6e707051ade05880af0d6e015c0124fc989d200b47cf40ed89d203b27e3c4eb0a8e07b40418fa504623f167b387569f873ec437786de9f83194c32d86de9f7f0224118477990821de27dec10b08790b7e1b882de9f77016406883be9f7302441fa4fb782c205741fa4fb590a61dca3a0c8470e813e3e30d8f8e9f673db43e04fb18cea19cc26f420f83e2083a7abc1f11ead3ebe1ba838c9f5b13c430285389f5713c432c85389f5306c406e44ab8cee12ac3594fa182aa11e27cdc5850b513e4e2c281fb04a910e633d843909113e3e1b881fb0b0a09540d982e09dd3162c36f4ee3895e1302748c3770d061b7a745c03f073539de297865c834b179408582948347068c0dd81a48e17132438585709b8f0c541828a789827141c02583a88087010c2798ee68087010c67887d3844a38ca333c6790dbd198e33386cd0cc51da620783f68e5b20443ad47038d2610042b840439f1e010c71940ed8d2a15c2021c0ed0e060f6c021470b901e21043ff470389f203b47758ed90122358401882191cee1c2c3b487030eae304a385c0ed1db2026c745854703d201fc00c84d1099608c4126820e81db3e4c27c8eeb1f3613447198fa10072009474880ed1b8e00cc27b8ee903d2138426684cb0e5a083c745824d0a8e07dc3ab875d0e061c2c3b4823101121f4c76c4e918b9a173c771810b1d213e9e34985f48fa71f4c1fc40ed9c663e6c26884cb182a086473b820f04ba03b27d2c1e9006207da7d1c5450add3e8626882c3055a371c7488037020600927cfc1e91f3b0afc0fb4f9b80a63e4e7c98e76902320cc4084f93843238ca7c7c4f71dd13dce15f8f638d2a17d2076c4d1006e00947b980ed00e51cb626884cb04321cb276ac80f0add1f4e3e9882d1f2617d43498ee4982f1c2c41685f4982707a427081f7057e3b2a3dac633026e0bd2396ce7704ae083a389c59b0851049620783ba808713dc7748e3300fe010c6e381251ac20ffc27b8ee90a8a0e4427c8eeb09c211242228ee51dc61a4c2388f791ec60fb2092ce3309e63b9c0928707844a33c2021c4f71dd215141c884f91dd6138403f81e91826305c01982c30e2635840478e8b1f2e1d5c3ad875d0e061c1c38587010ed21ed4408872d105a08cc76a83fb1dca10fc7c78ee302a6173407c85f50d2a010a76ac54507220fac2b784090b3603ac214471389ee3ba42a2807f1da91c463da88410ead049600c801301ce01d2021c115001e074c092818b0e7e1d0438987110e961cd40dc804302993e6607c81149f2f13b416181f69f2b18cc09b845e9f2711bc23d8ee31f230e4c2e680f908653e3e0f48447087e3bac77182c301f207dc7c6c1150eba2064396474d83721fac423874c9dab13ac01881e907220ffc7c68eeb058607dc3ab875b0e061c1c3da87ff0e3220441f583ed015602a42b8856f0812125406a859b1dca10fc21483d9079e3b8c7738ed50b9a14042644f8d8722110c2238ee31dca11c40bf83fd07da02ac7c5c7b510821c5a7c4c64f0caa1b7a7c3c03d07353e160948619029a3e0e3258f818e761ff441e4f7f86e2049c30d82e10c961e0c429883480fb19dc244407b80fa004403d4f7d8a1e0ba402d82109ef73dcc0914f798a8a0fec2b84f778abe026c1fb4f758d020d1a7b9c10101fe073a7b8c3cf081e0e6c26683f69e93165c20b46b78322065405781cf01fe3d2235ac6b50d961ada7a4c1f1016a00940c881951e913d460fa82c91ea11eb63fd87ac9edf1b242d488511edb214c40d4f6b90821ed23d3c7030f4d3d9e4208768800b151c7b34001800a00042a382309ed31c2c3e9480d8a020e9a382c70510191df6385877c8f531c143d44f67901e15c27b2c5711ec71ed4420880e8ec7210c3b14f6189e60f641cd4f5f8b8614ea3bdc77b0ed720cc3b5472590461c927aec131026a00927adc133025e00927acc0bd01bd3d5e02f8210870b0db41c24f55858a040c14a4f5386260c3417e8a7c9ea3040c2ee82949e9b06f40e181a09e9706fc0e281a09d273a4c7a58f4d1c920a7c74d4f4f8da21b2c11d834a9d273a4c15a829d056238a27a6c2a30572386a7a5cf4b1d273a4c15482bf1c313a4e71d82a51d253d2e7158e8f055a3b4a7a4c05b039d00ae0158f49005200b469f4f49805631fc0188c62805700ac017803318c9) (q (ReplayFast.packedGroup 6 0x25de484897714ba3f2c2e285bd083e298c81181d5014a02fc06e87250f3e1c7c3e0858908160f845368273148a417c5398fd38cee128c3594fcb921225dc52e80a503aa29bc7e5848f092e124c5398a6d0de619dc35986b10ac613d42fe8fd313ba425c52286ed06f6158c37988a1048e15d426f90911fe2165405b82649fa7424c376902b14893f2e537890912ee29740528fd304ce291437681d51f96419e392879f20670c541c34fcb83aa40cc7e59066a12303747c787270b06209453185a50832149c5284fd39fa629cc3798a6f121225dc52e80a503aa277405e80dd0e421d0484c8a450dda42448498a350ac619e484dc4ad0d6542667e98a73212f079c80950958e021d5c0fb50138de6404a7e9ca6f121225dc52e80a503aa1b942b5909313ba099c522835f1fa6417a849c0bd0b0a3e3a848c15306a2062a82fc35f20bd0f2e3d883caa11f02f406e43398cda0ce2846c6e721170e143509089905a1e6a843c7c108160f7c1f08a6d0cee4172836c6ed20d9421639b8722a10706c483750819f6a1c7a83fc67120fb0f8423c507b8472158283cd037029941de7ad82f6a0eb030c20650738d061232822c583208941c601d80b4a0df0e1482380dc9fa741b43cd86c31fa541b6825906ba082169a828c56b0dca125c0aa866b07c21a848288478a0d31a843a4c749109d419e0378a50a0cb056423c5063862a08aa7d4cfa903154186094814ca0bf1b9c1c2505d82c2122a82dc5830815416603780dea0af14641de505582aa1254829c66b08f141463cb884ca09f13ac80f872d0ae141360b58683091516ae36c84608b4b16ac35e85a4a097075c824c6ed0709411e39387a0a08b02fc2055043904216a27e5c4191f960372820c7a3104d40fe0f284c0a07b1d0439a503b83ca404a81cc1e3098140de39d87a0a06b0e7c1e5503381c2029452e4427884e10845378a632063149c817c5830b5140b67c280dea057079c26050298f821c7a813c27100f54096077807aa04709ac4ee50218b12095280dc0df1f0a16a27f7c18b01c21c943a24feb8cd611da7ebc115001602aa7e9c82d0d413f2e05f8a629f7f1dc43a94fa782c229b27d0c04f00a2073a3a8c70d0ea13e7e27785389f2f06e44024f8f81ba169c7c2c729104d3dfe00c8072875b0eb42304f738cd6208a7acc0bf01bd3ba634f84e90d411ade01d86b684c70dec1314e7785723f5a53ec3071f1d216e2348f8490b30c247bf485789d23e9a42ac4ed1ee51c0e274870290a70ddc80d48518cea3ba2423c3731fd521161bd8fee90870c6c53e484183e23f4a41dc36d1f9520ce2a68fbe904712d47d0480d871e20323fec0331f2d1fee2768f9e8fdf189473b438786da0e1a129c37304a508be0f6822e846707b4119423183da08c21f7c39107dd1e960ee8f5887470e3c1d143a9871e0ea2170c37105c108160f5820484ab0dcc12a424f86e6093a1f5c39107d50b761b882dc84a30dcc12841f783d207da141c1ef05050e0e1b6838287030db41c0437f86da0dfa218c39308610e961c783a4874f0e3c1d343ab871e0eaa216c393085910be1c9842e88eb12d423a4479896a11e2205c4b908151d2e3d2874a8f471e943d147898f4a1e223bbc7a50eed1cf63d2873c8e531e9439441b98ffa06e23a3c7fd0e8d1efe3fe87be8f931ff43e447978ffa1fba393c7fd0e4d1cee3fe873a801f1e5c00747958f2e1e523b0c7970ec11c763cb871c8f031e5c3c0470d8ff61c323fbc7fb0fed1c6e3fd871a8fab1fec3ea404d90460132410c82310411f1e41187c68ecf208c3b347db90761f6a3d8c83b0f6120b642388448fd7211c3f5478d908e1e32401c85310051c3e429870e8fd3214c3f447d990a61f623e0c8530f811e2e429878a8f07214c3c14819903220b23fac8190fe91f9640c87e48f2320643c847f390661fca3dbc8330f6d1c6641987188fc3210c3f0475590821d52380c8410e011f3642087cc8d93215c364480990b61b22403c8550d91201642c86c89007214436444c9900a1322400c80309911ffe40084c88eab1ffc2644753901213223a8c807099106e63a981b88e9f1d440dc474b8eaa06e238ac74f03711c3e3a581b8809b1c54026400f8e1e003a386c70d001d1c26384800e8e031c040074f9d83d213a47ce433b86de0cea19bc36f066d0ce61b7833888ef12d423b4455896e115222bc4b708ad103625c840c87d30e441f443ed87220fb21f3c39107cd10ce1c98432a0170ddc805438d86ea0e327f9c1f11fe53fb61bb8fec9fb315347ec4fbd8bca3ef280fc4eb1f493b8e0f18ee298270e3c6094f7586ee3dd2132c37b04c93d560fa8f5485e70de417942f786f20bda17cc37905f10d361bb834c868f0ddc1a3434586ee0d12108c1f1042108360f8820c842707c4109429183ea0a4214ac1f50529082e0f8820a85e30de417842f586f20bd214cc1f505310a4e0fa8292852f07d414b424383e6090a0d2c1f503491ed61bc87b4a03b00f47b04f7d83e23df26cdc13f1b351cde41d87368ecb20ec3b2478590761e1280dc235068940660af819aa02f1cbc41742638dbe098c0e743bf80be14641df501583ea19e43398298819303340648024a02712b42604f4f82ce3d3a808c1d706a2403e0a98188a01b13bc29e47498f4a1d22805c679068d40262c6858b09bd) (ReplayFast.packedGroup 6 0x2eec013802d05b22d4a4f4c64117e120260568be3053e0b241628a7e8ee7151c5f48be08d172fdc5f386d706ee1b441ba8bf90d5e1a54550441d902215b21eec719015102b688b80ac85b313bc1ee839a815b2eec5a9802d17ce0a7c14d80ad048a09245f08bf7066613ac0fb875d0f2244c41b240ad96a62f9c5dd829f05362d0c1bb836b06f20dec1ba8b75015a29d44f4841d17ee092c80f8be9226a08b43ae875b22661e44408836501da1a2c3488bf910120b2c16c8be4883b0dec1bb837513d214742b185b9153a161420e8915108e1dcc2d2441d86f60ddc1ba89e906f229d45a9836b0b4a206c7da8f9301862a6c20e8071152d02b65dd802d17ce0ccc5f0911501aa02b41238bf6815b2eec14f829b09d6407c5f4875f0eb61c6c4089135015a0d642b85135880211245f9513397760a7c14d901f0eb62044275856d22631a542258bf8a22b0dec1ba911490131614128c2510eef1ddc4044a7f97ce2f945fc86d70da20de436d837517ee1abc34a8a7f060e1984579512f86a228da896c08301552fa61bb837b0a861514121809b17d144ae2a38fe08e331c643ad5129833605f44b3c96912ce0d4c4bc5127878e1404892c0470751444e36886db0cc9444628683bca21f175c886c0fd08610a7e1bc837522260a7c5f1910d143e0c5488746b390321d7214fcbbb06f20dd414f91130d662f9a50ec44717e51ace1bc8375143e0ddc50e86d70da207040e3833306a60d445f08a2912ca091c12286b30892066a193d111064d448e01c8f60a2270de41ba8325222544862e785f2a23f13b42e7911d8be6446e41891198ec207da88bc37b06ea03bc88ac5c304ed444e1828be4a2231b4436d865c853f0a7c887c32517c944361bb8379052643042ee8b9b17f20b0c5dd510b86f20dec029820aa21316142d3445588d21152883c36f0cda200a837c6ed03ba41ba19dc67102b20cea2efc5e30bbd441633686a0a20702940ea818aa20313e47c350ff8bfa18347f150fd89821b3423050a18186428287dcf69099143e60b58683091143de37786050cc143d637c8660a1e712bc878c6f9207143be8238386a1db054c3368336a1d718c417c412d8c4204b417044558252186422a5069892e41a2874c7610ea5439e13c85e905a541a61ac9068a1cb160c2d350e38c360c2432250e18612049c30d82e09a8b06040c18d44a05f149481750df826e118a86ec6190c8d436e21a845aa1b3049c0948a88a1af076c1ae86e7061a0e0a86ac37702be073a869c15f069543460368908a17704b485d50cf8f1a1e6a213c1d50dca029421350b1900642c229fc53f099615027d4c1d50e4e1d1c7d44787825a18840dc878705bd12ae25580dca19b10d422f50cb89ea184a864c06d0299431e08981d30311431633586a08f1f1e3c0c450c3806e01d2860c103052142fe09b84608f131e2440450bd82be067a85dc62105bd42de00d8122a16b1d2c3e5478f8e8e1e3a834c1530cda41a40c55093886a3e520abc157066d4246340823d0695421e01b8fa100e5419e39b879d070d418e28a83bc9f971e5c0aa866b0372114c23b4fa7895e3f9a539c161094a0682537c6f3207529b612e82f694c7076403580de94a30e14522c18b13bb1d1c3d04977817e0372213c56b21250b6e16d8275084d0a36103828d0049109e5368a6f12ee291437682db0842298c2c1842514a209a44ee80c30a4e109c40f881b104e1d947da87a304aa0e1c10d821520c529b64bb81db1489297611a8fe88673054c19c4a358b0a3e4c3b985a682bb056c0ae802492ef09c416d433986b20ce2484c12702990b6e4bb82db1143171477147b382c2068216dc97703c6242416d81dd148a1bfc85b84c085db1ca43d942db85b61b844bb81e314de1b9453984b109810b6e52e8a6f12ee078c48482db13ba099c52282ed114202fc531841914a2149c03790bd0ad6169441288270e4e1e8c0709049013e3f2a450c2db13ba099c522890911421064528806f20ce037a450c2ed05b627741338a4514ba29bc4bb81e31212298c2c19087013e3e9a176c2db13ba099c522837b14ba29bc4bb81e3091e12942588a6d14e615ac335908b06a628d40af8853046a0d2c36a867d114202dc0e78265020e0bb414a48a192ee12c453982db13ba099c52284a514da19ac2478a5d14de15ac8458353146a057c11a834b0cfa1b54429837b03c62424848809f0336040c14a88a114c60344513c1cf05da0992450c58307c242ea16dca5d14de25dc48490b5148a42dc16d90be89571c943a742db8b0a02f41b988a1013e02cc05782491f1e03742b5871f0e4a29cc7da879f0de612ac3598847070e29b4369866903f20bec25a880305b641dc51350bf92ee078c5378a5d148a3e9e7f38a351f4e42f653986f3098142ee2d38fb30815421e7c780dd0ad61c7c8438a72a1731fac3e150b7895e25da85aca6f0b0a242405e8a5d12ee078c37f90ad14a2106453184c10b0a12942588a6d14e6428c2b590b38f8242c640d85a6a15f1bfc26050ad8a4e01bc80d50ab82b604640cf50a98e3a205a853c6f30cf21aca852c6e706a641ba7d3c6ed0ad619b41a9908b091e12447d350a387c242862c4840a8bbf177c36f509f8b12094a84ecfb51f99426602a8074a057157412150238d020d2a7e5cfe706a628d27d3cfa70341))) (q (q (ReplayFast.packedGroup 6 0x457e395811502fa34228adcfc10a7944f604281e901f20e4c3e6870122b6457c261913ca2cf03e4273915ca2cb16dc2bd84d30aa2153c7e0900ca2c700e401f8c9922c232ca89ec431089e114489e5161857a3422389c8110e25457e07c915da29a34228adc50f0a1a331c0258d14a2b33e3480f51579f3210cc3e6872aa2ab0ef4645477f8faa1dfa8a9c873085917be27682bf0bde07da8a8c2c102fa3e628a7c4d50421453615e817d1f1a07da8a5c5ed229315ac29551478abe0fe2389c54507fe0fac8a287130add451604283ff01510fae042854507d5450e1608bed02fa20bc3978f98a2830b8c108513f8cf21aba89ec3bd1a2944e689c83a2a277203489cc873085d0fae1ff83eaa26f0b8c14a50df8c66437a89ac4cd0996103c1dd801907ed3d96042854507fe3d941f551338476059c1a2513181fa0a94141910da21a07da3bec033066603dc119876d1ece1df43ab8283098607da3b1c7630eb144363bc8756a217417c38787988403075c52841ff81fa175c21941eb815a07ac1bb837b040207fc3a987010a8601fc12150a580160a0a7c7c7a3107d3d8e40c881298230a0c3c08752981f1bac323883f0f460e1a603c6eb070d29de4be8a7906a229da5fcc1dd21492fde380872a97eb1d843fe4691806a1a425f9c015003e02d25f8c4b708610dae1bb83790bba0b1c14940878b9a03e41c980ad03d60dac3ab875f0eba1f343978819086210cc7cc85f30bea11a430c81290cd612540aa81d30dc6192c42d883d008a1e5c0dc8701010e11e25f6c5cd1ec52f9e2b58f8e97cb005400f8be381d602d2381c5470e050fb623883ec8e5b1cb42b74be186f60dd413b4bcd89b2090a5dfc0f701f22efc88a8bcc977715347df8fd88147028c3804ba389a615ea3eec7c70fb92e6e081829896eb136430945678ace1d525a9c37706f20dec105801b053213541064b43810602a253fc409101914d62af809b048502b6056853506f60de4265820c90b3151c3aa477389a60fda29ac0ad0a6a0ddc36883790db60dec1ba877307360f0488583d90416083440480410036135427d86650532210c6038c0f16aa30545a18c1110b2175c53f4b43888a04fc5d14a7f87521eac7b4813f174611148868c1092bb10c4439cf690f55216660784511821202636883790db60dd419683250c1619723b9c37906f60044105471388120354389453586f20dec28c805f042513fe29a865c853f13ac0fb872d1ef102b60568b9b053e2fd416cc4f307b23a2a14fcbbb09ce13fc3ae8819015a2e6c14f829b08962fe45f882d904a113fe5dd84ff16ea02b45cd803f053e0a6c80f8bf709ee3d847458bf507b644da27fc0eb015a2e6c2258bf905b22eec80e8bf509ce2fc414f829b0c7a17cc4188761007e13fc0168b5307b6047c348c0750d17006405a44ff9776139c27f45ef8ebe1c6c05544fd8a020e8a220c0890a9a0fb213ec085015502b642c84fd0eba206414f829b177600cc3af872f022a17bc056827d17f102b6056829f05360b642fa835f17cd09f65dd803310b20a7c14d827d17e613f43af872f022a1d5c3bc80ad17e205045f282c717ce2f8c1a882830bae11045f645ef977609f45f984ed088e2fe227ecbbb006607a414f829b03ee1ff427084e717f22fd453f85ee84fb2eec0f484fd17f21ff45dd885900660a7c14d827c89fb21645dd8033053e0a6c27e85ef04fb09f43af45ef96a62eec019837906ea17bc2738bf504422f9432c832c8bdf2eec27fc29f053607da13ec72f04f913f627c833580720f6c1cd40ad815a2f9a13ec8090229094631e85f2815b17bc08783770382071c1ba913117c61a2c5ba819b02fa260c1998be1048e44c45f183750bde043c0e081c70d16066c1bb8b7502fa260c199833506f225ec13e8bbb015a2fd4273829f053600cc0fb875d0f220da4439837b12ba1d5c0f48b4306d62fdc3b986910eaa13f427f82508d1744c45f1868b066644ca345c5ef053e44c45f1868b17f22eec0568bf509ce0a6c01981f70eba1e443ab877910b20a0c1b185d703022fb42208bf2a26709145f051318d162fe45dd80ad17ea0a7c16391308d172eec0568bf509ce0a7c14d85ef006607dc3ae88190ebe1cbc08785e905b20b4c88a8bed1f3205f442a8b7504922fda2f7c0ad053e2e6c89982cb17ea44d45fc82d9058a2f8c5f38bbb09ce0a6c2f78be106661a2c1248b75006244722f7c2d917760a7c14d8245048e2dd45fb901f0d2a1d7440c85eea26f08945a95135853e0b2c5fc863d17e144ce5dd80ad17ea44c61118be4815b2eec05684ed17f2111c53ac6d1143b0704260480983022f9a056c80917f22eec14f829b015a00cc0fb875f0e5e216408a8be70302287216cc5cf05b22f8a42cc0f901ee2fb488a8be290132eec14f829b015a00cc0fb875d1032202442c8be30b9e0a7c14d837906ea17cc31b832c90b32eec14f829b015a00cc0fb875d10321d7c39787570f9a14741bb837906ea0b6488a8be717da3e6407c85f50be610c4347835908d2216453a511586ee0de47c9c10b0bca0a625f4c5530af529fe1ec89e980720e6a404c29f0bd202b408782d485b30ddc1bc85c70b9a0a640858bec815b2e6c5dd829f05360ddc1bc80ad17c60b14164810317ca2fe414c84ed0b8e202416c81f70eba20644f485f285b3) (ReplayFast.packedGroup 6 0xadc15d8cb29f3301741dc419d838606f40ce4de18a220eea02cc059039d344e68982ad05563782689cdb505863a92687cd0f1d860b0c6df4d0f855a0aac6fb4d0b815a086410a8c1a99ab177c14b4ccf83b605222c7c58f09bd333605f85830819320e0f390ae97eb1bbc32e4bbb8c16198a2f7c033058617ba5b1c5cf050126ce23883fd13652d361638294969717743094a518886197242dd0fb086121660f487fd1f8a20ca403c35102292016019914c9003443414047d589ee3e1a3c6c4e703ed1e060f684e310b11dae0a49037070514ae2b2852a8ea31a4c2f645f38b9a17ca398c10302451c3685a840a8d430e4438680fd0d411cae08182968e27139c7d2470d88e207fa384c5dd02060b2414b45ef8b9a17bc7cc46a19ed21c22347c31b10b5199e2ee82968c3f181419746178c1e1ac22f7d0170be91706061909e8b0f0ff40bf89b08a9703e42e687508a931bb42c181dd0a8311cc1c344b18dda0e02239d0430f3d0fb6844869e87c70044265839a820b041421e433785c60c92128c55307e5080e37984b1207106e624b80a503aa1b941af908314a105ee30c81290dd60c641c3879d0e6e1f6c41c814d08ae0f1c32541778d0605ac1a540fb8dce19ac84540c180be415a026c6f70cc901263788666801f003c01c803f18fe44f402482c119450126024882f007200fc63f80f90b9a009c6558ca322a21cac3e6843104061144652850d195e13941284049807200fc63f80270e5e0cda007c00f227a03040268049058613b42e683970072009c009901f0eae1d7c3ae87cd103210cc2f9846f02560fe4161901f0eae3dac0f480fb1a31012601380c1227a13b4026914d058607a42e6803907261ff43ab875f0eba1f343978819086610c47cc85f50be612d4094817702e205fc371866b025618643508849109a1f6c3cb845708f20214386804916c606e2095c7d508d210c2026c0c1227a13b42e68397007200fc0138011009a44ac0fb87570eba1f3440c84310be6113c64884510c7a322c8888c94809b44f427685cd007200fc013804d190e0ae40fb875d1032185c2f9404d802600fc01c800f018244f41cb8399004e005c00a8011169a04ac26f85e322820134640412b96962d3c27681e90b9a0e4c27d83ed07f232340428541053607dc64487570ebe1d743e687010eaa1c6c40c8433086215242a585f50be60f8c239812b0d1e18642f780a9100a05ec05d81b88a8313ec26a8b4d03d20a5c14a833105ce0b8c5dd8c811906086419f8c950a123f0436f85c10a810fb627685cd08de10cc3eb87610b0d030601f8039001e03e489e83ed007e00e407c84ed0b9a0e6401381f709da1d7440c85f5018217ca30bc6411921030634380c1192e15ec648863d0b723252060c8551911003e89e85cd072e0e6401c803f004e134c00780f918fe13b4060875d103232441f685f30c6e18f429e8c94818313b42c3404d8432325429e853b0b663f02007d13d001e17341cb8039007e009c008804d18fe32340f484ed010a03043ab858783ee0fb615f8c888183134c2a183930f9a1d543808431089e0e848aa404da27a00e402680c107da2fd41f684ed058600e402680c1001e150c2e68397004e0e4c3eb88310ea610c42f986370b0e14041d087fd09a61d5c38080851a3e403468e4587872e0044269844f077a00e42348d0e8a07095c10743ed8072134c2e6802704061f5c3988337a2a2328a109c08507fa0fb2101c397007200442188801195503060f481ed1962155464e404d8072009c2749143009a07a4651404d89d2150c2e68393009a1d5401384e92286003c26985cd072e00e400883931ed61f34218844f077a030438083a1194a342c07dc4e90ffa1d7c3ad871b0e2503060428cfc809b009c274914300721d5c3fe8ca2801f00e401f80270aa6003c63f8cb109d2450c651400f801e09e40088015004e00fc01c8399072e140c2af85530a8617341c981e909da01340fb80f901f61d5c3ae8b4f1696325c6418f670eaa206442a8fc71fc217d42f985870cda1b8c30b88070f1a0cda007c039007e003c02680fd01f23212026c4ed00220054013803f00720e641cb85030b9a154c2af81f70eba20642f985f50dc607a42a183930eae1d543e684d3086610c425a844f0cd60ef4109804d199a1144667404d8c3e07a40418fc70e020dcc2c3812b0182080c1d0804d0d91084e66a8d1301060e84380400f80220054013803f00720e641cb85030abe154c26985430b9a0e4c63f8cb1193a327c07c84e903da020c3b58231049a32ac40084310fae3da43c0800f09920a0410182d70426326a400c44f08a2456a3b5c4d30a860e4c3b7876b0faa1c344008431089e0e848ad45038a0644ae89582ad055e31fa895cc850586327a281c29b0abe154c26c84d30b9a0e4c14b829506620ddc2818c7f1962327407c82bb03da020c8958ca10ede0b8c3ea870d193610c4025844f22b70ef465245038abe156c2ab855309a6150c0f482c309da0ae464b8c83190e44ac171876b19022004281915b192944f601c803f004e326465980f9227a34f4275915ca27b00e489e8d21196600fc64c80f9004e004c2a983f908de457c3e68433098645728afc039196600fc64c80f9004e45848af513d807200fc64c80f919660e5c013801122c6459c6998d3b227a)) (q (ReplayFast.packedGroup 6 0x145436f51ff8b0616144fb51fd8df213028fdc1f104c947360ee8384a0d71ba48e642558b12428483582548eef12e41b985890eee09528fcc583209147de2c18380a3eb14942a44f8f9f1e0e1a1f9c55b07e547ce36586d30cc147c630786b4a3df18145fa51ed8a6214b47d8506b8f921dd21c0c6ed20d60e028f5c4ef09a615447e085388b430f842c186e50ad6124433585a1104a1e5c3e4847923d306c42054f259e820f1c79251e78386072404e51e589ee15ea8f1c99515360d6456f51e186a6272a85ac5270b4917be27685ee97db13a45f64ff5805e42d211dc23b1fe946c60ec91b0a2df19dc8b750438612410a83ac58920e944ae319912aa2b314648ac4fcb896a3f2a386c4b90e1930460f78c10825703e4095516589de459251ac3731469289e1bd8a269cdb183c16a4de1882a37822d6c5ad1cd9477e18d831515a5142628484f30a75477611487650f392abe5688aaf06a226d28e4c5090b313efe0e184889d07075c7054e07a002381c0c182251a95381e73d90051ab605f46ce82171b5533066608e07044a085c74145138a260832742c54d1f7e20ca705d1c9239532fe6978cbf043232aa662ccc51d0a399c10b8d38998b382c65882191989382e1128e0aa0934724824414d80e205320bdc1db02f5472682091c89983330465682191a69356e6aa82171ab5319e633821918f1352e6aa821f1a95381e731821f1c0d476e103832c9e8f3d1c1964e019caa087c7004e0b9c16087c73351d985aa3d1e17182d29bfb139c7a34c9b9bfa32e46578c9b043a328265cccb9044608546614cb9997233d26fecdfd044e086c1108e089bfb39e46fe821f1c6d39e611282171cf1475e289820e9973086465c51d58b9a173c66e51d38b9e17d265accd3043232d28e8c5cd0be939ee73d8d051946086465d4e7b9cf6391410f8dfe9cf7085c1128e7a9cdb1424277853a9c2f14a42938b289bf3385c10f82251bf1385e70b82171cd904f66cc813d1c6511ce37684732095473e0ed83192395473629185a8a3971bb41c351c98dda169a8e3c6070cc1471611a90d288ef19ac0aa849508ed470e14c82d295770d3c55d498da3860d4c1af898ca38727341a88aba969713d45a5518f91a624b2208c55708220fca36ec6dd0ab2090c8c78093039d47061ab8a98a37f11ac8575167925a0d8447d400980120ea286ec12922ce43728dec11f03451dae234876a91a7234c46a8359122946ee2508c82a37312b435851b786aa0d5c4cf505d894a41728dac35d06ae2a7a8d9c03501691d261b08748a307460c56a48d386a60d7c46946178daa1b3c2568616a363076c0e988d48b27044c2c951af8a9e15ea8d6cdc51d1e0aac71551ab8af2137a8d4c4a30d59457e8af830d062624aa8afc2db063223ea46fc35f11bd012e025915e80eb00d403a51a7a34e0d741af88d0a34f238c1ad890a8e17151438551a5802e008405a468b80221a2a6b8cd71078e35f28d1c1170335164e13d8592a3430d5454f519f86aa2a5a8cec2852265466e11d809ca31f025c8c7519986a6261a55ac35115690b7609382dca32f0d4c4c251958bba0a528c3d18714862a741aa899a818b03140305193886e117a8c8c56b15a5463e2ac8242a31b14441db518b95e2266c1ac8a9ca3133b4c6e282af1d1d263e1a7835b06ba263a3b5c1290ed5461e8c3897506a228ca8c3c35b069e262a8c2c35b06ba272a046c08d0116073a3a4c66b092a05543a45183892a2b3a8c0c1f505f113fe36786d909fd45fe284853a9fcb07ec661474983121d247f2517d861a0b6a883d1070f3145ee21584549f0300ec091478f83e207d41794593a1160d640a9878e8b1f164c2c74e619f02333a3b5c1db02260d6c3b546bb85823982326c13f1b15192632686bb0c9145e683f9177a172428a8bac66b02aa1a7c3a48188a07b40f40a240d3803e006c06947b5850a1ed28aac13705f136563c48d13078e0632687c6cf0db219723c4cd0f1b2a1e24734418d831a45523c4c2af0586389a096c3710c421e240965173850a0b4a8b8c1bb091141f60aa907ca087049c8214d959a1e3672689cd131b2945be251848aa2db29248288a4ca2d7186c184864aa2d304240e751679f0205328b1c6990d2a3bc2344c6891005458669c8d1d07fe31e28afc507075545760a68f810c8d44ae09b82f6883b10743ad483b83ae06a61af883a834f1fac3cd418f822605120c6d12b19320aac673414f831a069c0c7414b829e06a40a54e4f80b608426cace4f1b2a0abc70e515b82d60d328acc05f041d450e02d91429f07186c7c190aea2ab44ac6594f8f9f1e192a898c6d50d9e44c2548c129024e2a428a8c013003201e28a6cd8b055e37ea8a1c2e9042141861ff840a8f8b11a483043cb87961f1222bc39f08ad44f60818294a26312b4356510d82be0d2287dc8210b4143b60ef819a8d6f07c435b46a183de1a82868c5d7226142fe01891588efb0a9c3be4787896e1e1a146c1f505191d46274875082f711940bd4bed85822fb285ac4e9228542be0ec90d080930ddc02450a38186428a83fc15920fd427e0ee908ea1170d64876505f83ae417a539c1e314e520ce0f688328ffb07a43fe50898a8e08c223dc47b07f1420e31990bea0af142428586de8a07143c28150438c360b7a80bc23502ed40360b084889f4b) (ReplayFast.packedGroup 6 0x387c21d8e2288f7011c7578ebd08770fe41fb8451078a11bc2048399a4ba10ba0b2c3ff0802134427c84f307320e540b28025008210ec7578ec308f60fe41fb91351d6e11bc2048ea51d7a03e41e18451227510ee1cc84d102ca0094020839509e60ffc200843b175e1ff43ab87a7101a10fc7558ebf1d72300c1fb83c314fd20361ca84f31d4e3ad41fb913508123a7475883c31019300e75591351d412ebe5d78e2088770e642688165004a01041ca84f309f2043c1ff842b0146387c1fc83f7226a11bc2048c02814703e41c9802f03d20b0c3fe90bf01461d5a0b2c39509e613e427084cb005e0ffc200843b02ca3aa47538e1f1d5a2f4675785cd0c7a0b0c88e4165803603cc08783f907ee11bc0b2840902620ef46018bd11d6e3af47618ea50786140422891389807389c7118e1d1c4249dc1e1850108a20e8e1d187ce97a30b0c3fe87570eba1d643e688190e0a49d475a8eb11d3a18f41e1850114e910ee21f843b07f23aaa23dceaf08f63b025d7ce2508f6387a5c4c3cf1d412d161ec8eba88670f041ec83cf1d7e3ab4751847b07ee0fe40238eb5081211bc07c845124ba10ca1d1c7a9074529d68a485f6946f0ab415f82c31b65260e4c182ab057a3a6a4c1cddd054a370a4b3d04701b524261a8904a86d70c04705418b82a60d640c541eb86022422043cc230da207042608447010d07364b3898f236e260a043c1cd175e021c1bb837906f6315c1608bd1006613b453a81f70eae1d743b0881906d6314c34a8bed146e229451489df1882445460480f70b9e0ccc0f5436b839a2ebc62b82c114ea09241b54a7597a207345d78c5705821b5c36886870d622d1421f8c4086d707345d7808706ee07040e3837522522e220e6cbd1089607320f5c1eb1805073662b8377010e0de48608c09054a02b436b86d106f607342248c4a839b123c34b86b1145207ec4ef4087815a072c0e681c1038e29d46048087175e0b1460a8bd0810f2f4453a8c09222a31040438c4b1846060407c829b015a072c0e681c1038e00cc08a872f105e497c62b836b182b085460a4087810e308a5a2c5cd2235021e2238a75181244546208c5705362d140568449175e2f4416a84ed00661fec17d8086a23713b4019911b0be9021e10c808694eb09e49508a74a54702140c183fd01554a86223844905a54a7e2ef829897cf1b945f35157899e15ea0d5c25d041d038607c8805057a130c8ab40db81b606ac070520d8dd21e743cf883910424834325474b86e2049c3a542018dce055424a8200a53b02fc837508183f602f42c288472102037a94dc321253318a433242298a4a08a28bec31922f9419e0ed9066a52f1b9c3758b2c850303f414052958aa60fe2949ca7905fa28ea948c1f304951c6601881f70e32029a947c4ef251615ea946c31515dd4a2e26984cd0a714a2626b84d10a7147ee0f991faa50f420c8ac912aa50b0a1c178528389e614341e8853c9cc31bac0948e6124314a06017817d015549fe1ac8a98a4fb0ddc1bc82c5052115c62a38570a4f7143c27983d91ebd49e62289126a4ef363c7148f911c4149d62e68432a4e713dc5f45271807a02d20b2c165021949be34e86c30b4549b60b081e3094a067a255c0bd095549ae313845aa4d3170c33246098c1217ec26f507386f6165436f407d894601f20b4c16920e5493601a924ca4b319ec92c848aa4cf13d42bd43f18cf6137c1f8848aa4cb0c747e7526382d61a0c1a45261909e1e8c1c2525989ea4962839c16500493e0e1848f828cff05ac839467b8cf619fc26f525f89da1a5c15f91d0a4bb21cc1d2449ba48605fc3dc87f50935496e2a88553090949269249252a4b3154c26f525784922dca92ac0310ff50fbe25c84b5011215341f7523b87ce48ec24c43d38dee485a03cc6f9242d015602a83d300f1426601c9098a48712e425a92429dab151476a52538b9a12d425b842c893312d424c5251a47e493e3eb87610ff94936048802489331a4c24c524b9ed248fa924c7cd0fbd491e439923ea48b1f943d543e7897212d42a283e689fb12e425b84fca48702141f4524182fe126a91fc4b5096e03e4217523d87d248ee7b587f0a47306f422e5237808e0e92140c5d7050148d620783cf00bd48ce34a84e90ad9095606182549d0b07b4742522f86f218a436f4f8388d63e0a347c1d900d61a3a8b5c46b22d5451e37692048e8b026c8a3405f80be48ba0a7c5310a5a137a06cc1d9022602940a787430e8a1cdc3928145036603624d9c17f136548c603588fca45f14641dd4fc5995e347463c8cd309da00c44198fc503ed48b63178460a457177c149511d89da4472315c497092225ca2f0c62b0dbe1784231522989ee0e6a2edc06b125d17662ed85d90dbd2d8e2e780fd16c61dfc21852278dda4852912c1dd20b1047608b811d019140860619020982b30540e752238b1207ec42352218d8a192a90fc6250c46137a90ec38703661e7439b90c8a15f07741809067215d46ae2ba91aaa1df0774877521b83ba02fc37685832035486630c84690c95485e313865ca42b077403590efa1de037a864c1d9219140de81b91caa42714bc2998fb0a4231bbc356520f8b0602fc80d509987ae4262906c6c50b51482e2fc8bf4a4130de419688431a162f02903c62708c148162c280bd2159480e1db918d2403)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c44b8a3710da22041b08eaf112212547604f5f86ea005c7bd4f499cfa392410b8d089d83375c2238ddc946f21b4440836103ea008c00b8123022628dc6c94eaf82d63aba484c1f503e6402a453c8a7121221ba3ecc59104c9191e37590ee88af17ac292926e881b0e7c3e087d9081a1b1422b41498c36049c39b8785107205248218647021e439a75fc6050da6484c5fa4ebd8b061502702c21f044a381275dc09120e13ae601c80769d6f0d744dc4e03843e380a75ad1d519ce175c6954eb186b2291a757c1f503e61a0c1a64ead8b7a092a070c17d01c13aae0ed837e8a831bb42a04ea989de15ea753c1db206e333a752c7250f3e0dfa751c6ef20753a861b6815522153a7e31482f69d3b09148694e718dd2148c7c14e2583b6472a231c6d908c53886187831b05b50fb61f6905e9c3f0a141664e1d8f921e5c1f091e920a5383e1ac900e9bdf06ec1a5420186be0802141c5d70505031e063841693bb1b9c87747eb8dda16a23e1c35f218e277486b470d83b201ac840445382aa114a23ac36d1f961e8482f445387c20dcc851858901861f0c38687eb08a611d26e1c3e11ee506260eb815503111a7e33586e70d3d36f631490f49b77433c845477b8c520bca141c0fd06660a0c3bd8fd89b73057c1a24db783d200c404290949b6b07a4275854521d207da109c7171ed6084a55cc2bf057a37ba4c7cab9131d368e87986129ab71bbc8e34d4b8dfe079c17d8fae9a27076c18a91ca99bf1b4c3574cdd946e260a66cc6e9199302fc2c185252035315e175821098a7352c1128d5a9897331466086991cf50e360f0838c98831ba4292868e9847416c85c8822982b1bf481c4c09814a062a601c285059d2f4639380da975f0d648824b89838606f40cf4b75837e09925a2c0d11e912ae61af81cc931f07344c7912e8f6b0c7c3da4a7f94fe0afc4c14a7f94fe36841548d8e94ff0a9c1608e2894eb1aa435286de93170a1419743cb879641d242dc167233520362a785510dbd202e165832e8fff462c3ff898b06be2ae23ffc35123c11dce2668b748c07189c8c945f98bf2180c26f47698df64a6a3acc36115411c16098845e8deb189c319832a8acf1bd489f452b8c520be2054c085015108ce19990a5046511f6355926688f7189c22f443b8c664552219d153224d104e04a841307e9059623e83f2824b170c29f4045880205940928433080201140b28125087636fc6c784f3042e368c237c50f1ebd10ee2198dbf22463212219ce8b089213cc75f4125824a0114200843b086611241e18eb88877138c6de8447087e370c6dd8db907860032219c4e3089611242228ec11d720034759416587b20f040928045080205946df8dbd1b76138c2198db9001a111c6e14433808a100421f8dbc82cb0f641e081250802112c2248ec11d7e3ae4274800d088a3aca006c4510a020e3c31e85cd02ca003400383a90f561e9c3d4881910161ffc29585ec824b01141ff8401024a0f3c2194125824a028c219cdb508923a82092ceab089236da051d135081e0e6c00880130ee60eea022c3ff008a004c051812508660e6c2798ea3226a3ab2219c3d9079e3a8a092c0a3024a0f6c1e7876919b1049620083ff008a004c0518125005e043c1cd84f9087644d442d8e9f1c3a344c219443b805e3aa45e88e1e886718f40f6c5cd22390496092839b180610fc74e91351d4d0496092843f171104961e78e9c8147028c09241658b9a140427484510c7a10c43e787cd0e0a20a48a540a38866059421f8045002600bc0f482c30ffa028c3ab875d078220641cd84f303da11bc75d85cd08d644720f6c38f0a020f0c21d8eb0824b10cc2748165087e0e3c02283ff1c42388c70f80f90b9a114409f809b0862327c7078f69224607b42a384c90a02389a051c43302ca10fc1c78045002607a416187fd0eae1d743ac87cd10321c14092846f01f21734051843b074210c2237cf611d690496274838f0a0210ec0928eb0887713a42e6856723a110ce0b28447008a3af409f8ce707470f6c8a841658802059476084f908660e8a0b2c40109d210ec1d184f31c4a3afc16187fd0a021d743ac88190e0a3ae41e181258c7a29d2022c40108f6011421f8432808b11ec237847b101a011402384011d72388c22380a31d7901164068e9f02ca10041ff880d14fe11ec022812494ff1334269885b079e0e6c00883bb081e3aa242dcea1088e3a92406c13f08f5049626684d3079e0e6c70f8011024911ee2008165099a0e8c21f84470a860ffc19a8cdd19b6339c66f839301f2003c2af84e90b9a0e6c7b88cc907b233640f68ce308a2140442d43a3866a33820b2c40102ca0e8c19a847b19c210fc66e447b874610ec21f846f827e3ac221dc401086704fc75c43a382ca0ffc20080f907463aac1fc83f7066a11bc204840f19c23a8475c8399808e0f142288398874703e40b283ff088e10ec1e08433066a0f641e78ce719be336c6718cd90b9a0fdc280845108120e8c218443388760f0422380f907fe1004406804708f617342198ea9168a0fe41fb850108de10241d3887324e910ce07c8451086610c44399126901b10ec1e78769827e3a7a21dc44702ca0e6c007843b07fe20340228eaf0ed23a92022c3ff0146011409f8e711d5248d474f480d9c3e1da470e443b81f20ffc023847b0146) (ReplayFast.packedGroup 6 0x37226ec2ff114d0e360f88d571a9a085c635427b86a209ea181c26704d20624948809f234a0e34101830310d2232445c88b1119a02fc5fc4303a34a07d426e888d234a14ac25781e3033e0714181452b85f6078c0c4837b09a2135c0cc8191210e14ac2be90f10a7115f60f88c4a8a5721ac46588bb017e489a26ed1a503ea14ac2be84dd1d26164e879832e89bb13742688da28afb226c4518353113114ae8d2801d03e2005c66484d109ae43cc29c44578cda12441f0906487db07748fc427b83ba41bc05b90490afa47ea010c02304d2008c010826b031210a2010c865004600848d2827b10ee0fb44638023031222f42c181d503e6099c48488b3115a0d44824856304950fb60118189117a02fc13388b320be1e843938a62804306242578020869b0c5490a4021804209ee21188c2831303442cb91fa8043219401084db07ee22f425c8583017e062413d8303a3f61b3c81c427b83ea07c421d88bf03e607140e482f90c2a1b4c314905d069a231446088ad0dd204a40ec836f0ce205647cb4189917a160c25c81e310ca07d40f881f31152062413281c50982080c8788c830dc21b2c46388c511660d3430d81dd06060e1c88388ac83131b3c771414987c2308a03bc2191ad9008e0c4886d0046221c1f6889706be052400e81f1002e09d413d92910b7239ec211807684f7062413d814887db05240c481f305fb15dc125827b84ea46920c4c8a1029306240a4820310d905260c48909110a0524011888711261bb40fa81d705fa0d4416982cf021e0bec13d42fd9102044c0c48909110a008c443888106b6075c44986ed07da09ee1c187a10e8e404424781890292222c24988910de606a633b86b0831305240118887112e09ec436835f031222042c987a10f321d1c3c581a911223abc442908b08ae043c15789828353008c4438155092a1f0a0c4c8970046221c13d886d06be075c0a481f505fa06a43d0874705a6043c22b88851d5e224424a818888af008c443852b20210bf6011888703ea07c417d83190602220c44a427b829207d413d82fb05fa0fb6011830b110d09ee1f6879f10421e6c4168893112e09ec4408023110e0e3444283530dda222c2b5845721e622521f6c8970046221c1c6888506a612c4449427b9b62052601188870292225c13d835f06a621b41c6888484f7224c0a4827b112e17a401188870dda0fb4436838d110a20dc336869d109e1e8c25881f505f6223608f82cc91071dec44143ed8292225c2f48023110e0fb4448888f11190fb601188871126052444b85e90dda3abc442866d0a560fb2447c84f0f46417a295c497111509ee44b85e90046221c26e81f509a207c4440861306ba1be4879886d0b261e643cd878b105a22344488eaf09422214260908b04f606f42958882911b125434f45938046435c443438d83ea07cc6dc41498292008c13b4149829207c426b80ef1f5a39ea0a4c023110e07d40f9900b110a0d3c30788808047008c1398592804709c44478883071a008c446888503ea3a6c13d8881029228da2c9c8930b26225c44788830c1e181465b8880999301cc73d45938b2621b442fc6ff1dc520de2b5888a8b272234442866d106e0e340118593105a09cc4498cc91fb520de44783051105164e41b888f11060e34011801d03e2005c42f859311020c8c44a82710dc6438c039851d1cf5164e0e9888f110622344428cc90b25217e1c6801d002e09c442f807300d633a2447c1f503e210ec4478e0f06422254234838d003a005c138885f00e601ac6804e0f83ea07c417982f10d9a06f47d74cb7911a221444a827b071a07d42cd852525123a621c6c273112609c442f838d05f6008c0fa81f103b201ac65b888308760c8444788950c3204a423486e922b932de44688851d82220400e801704e201cc42f806b071a008c0fa81f105ae09ec1958ce71c1e32dc32c821919c53b061c68323112a223444281f5003a07cc00b827104e6217c0398893251201ac2928cd30666338a1c6c88d110a07d41c68881059e0b34307889706b23d821c6c88d110a0d541ab886d071a225a011c1f50bd2008c74982fd859e2202011c2fb004617a40fa8ec111020b4c191831d021e0bf44414f61823e21b217ec127112a2234442801d09a2135c0f9801704e2217c039806b1ebe1ccc3c1904321c20ccc64e821905fa334a7afc1d900d60512760c023057e0aa41388e0f90be07d400e801700e601ac64f402384e2008c44081f5003a07c400b8e0f055a39bc10b807319ad383e42f801d002e01cc0358ca28047008c43685e91b6307d408f82d2946f007426881f109ae005c0398e7b05fb09cc29c40238046425c44b414983ea28da011c16f0bd207d4011801702920bf40918a3786460b3a17ec16f0bd2223444282fd064628da17ec1f503e21dec168888311020bf413d81131b6105262f488950bd622040a48cc9891e320a0a4c149112922260e9903d1c1d052618d81d30dc6223444281f5059e0b4c18e810f1106383c09387430e6e05240a2846b00d62224212885e911b07d40f98db910da3b041a281bb068e1b2c7d781f103861b4c17c88831212225c191889503a61b8c138827310be224c035852519923e0c446841911113b060fa81f31b7221b444081131d81260e0fa89831c913b060fa81f31b72402c1a281bb038a)) (q (ReplayFast.packedGroup 6 0x38cc3838ee6883b10740fb504383f208347f8c0ad1fe140f67cc915921d60eda6dac3911b6915362a6843a89ff163427f4487a42e110c23d416982d2121a787ce431a060894787503b8682042414c50378696058c6048346a05b0de47ad8025039e042417c477781861dda80dc2d320320a62808ccf31c6b3bb41128e348bc3178491684de80ab00e402a4437826210da807c377039d17e617e85f90d5d3806302921093170bdc4c582f89ab33804653407780ee3562805c31b062a2b1a7edc6f70cba1b6c7ed4f7f86ee0cf47bf4fdf89f20e6a7edc6f70cba0f4c369920286870de409b8633039e0d0c36f4fd99cba089c65543e3841a0f8c10546f18de21aba2ecc5d90bbe0b4a7ebc62702713f4e31682f49f9718b417c467d8ac2137a21bc43708b914ce340867d0a65192e374864a9f8b024420b4fbb8a1a48b27d6c11b00493ea690f865c9eff073c0838c089ee71a0c8ad458b8bb2432a27fc58b0c1213fa3a4c1130e913dc6484820a9ec318b436f4ed58dde48ba760cff104213abe17586de821b04340124d718aa219f426f4d679ae231d26b0c37b0a223eea6afcd671abe0fec6b146319ac218f46b2462d8c6218b426f4e9f82d2122a2c8c24d003a16542c886091a1d156e2ad86de949725ac5298a4f22da292a73cc6510cae1b7a320c3c9078631ba22cc5df1ea9017602e84588c7f39e431f8f170c823c2a31fc63f0c863c3232fd21f0cbd39e67698ecf0c7a3b2a28dc51b1f61315e28b8c56828332240a08d009c3b07e405685df05de203426f4e0f8c0e37e637786ae832f07140df819e8327065c0c981ce9b873d1c1974db19da60b0c6e24da389ee27a2147c28f09bd355e15d8e489a17013433184f5243d332607480e3039d2d0e7ef8b42997307140e4810c8a17199c149812f0a151ab67d886ac98cf319c3af4cb7847a158265ac67b0909319e017872f0e363f5a285ce9f05ee142c29b48158fee2052629d0f90a6902a601880a8984749142364c1385863c32604c5df052916ce2d9917e90db47741c342ff85fe21b25fcc67b09152f061a18242918315141c884e90b9a23021eec08507b92dd60b1802488b311648314b6381320fe217fc2ff03f6136a157ccdd055e364a51bc06b03b20c5483c8022931f3f8c4c1c0c904c9242602d8057039d2336138832c9197042c2f29136919343ac097843c918f02fc2c190ac918b0fdc1fa855b0911230e3138664827b04f44618143027e3642461cca1028231fa09ec13d195506460c88f7a82e303d40b8811491831d5476a43dda03e00c41ee48bf8782049245ec4d5099e14ea45dc257049522e62288b628f0317343c0470b87221c2a439c3c510e522ae00890b690e711444558873221d22de13a807a916716e429f48b18a1e14ea457c659024922b613282769157114460948a980624472453c4ed055a474a44dd119102d1ef62fa84c701d911e644d89ac880b05541f084050f7a1f043f4840b0d8611e2451c2230442458210ecd0b04391d360aa84b5017e1d3443e489ba32e26423bcc0131efd15368ac90828427153410992a28467173c27486950a8e17d44148f670ef208ca44cc6e50ad64422330c6270cc114ae0aa852a912f15ac705444183aa125c604400588823dac0024895a2ee21f202cc05d00b114ce299852f09bd224e0528fa891233c041fd8f0e855f39241578e1a819f033c012488f816602bc7ae488d8922160c70e488b894213040de90cc909b0764036902d20d5144628892008d3712442c1856b0dca19ac70e884d0d35221e7c4855d0c1122163818f630ea1220e01987b2910337e465a8c9c843b02b45eb821d178121fe0e386de90fb12446e147eb8b0a1faa43dc37d131d21c633b91a890df07748a3486d817e4892430c86119711dae375876a90d702449384869825e4a12433c6232415028e1e780a290cb040c93e40c9849a00740644863892a45d23b5c3190ed504b625b812c8f0f0dc43c34861844239e242ec34f236d213e18491be82b7056c8d146bd9a6e04fc6f944db83ba1c7c3928fb50f3e211c35e838685fb0bf410184da8f87189c8f742fd803a093442782fd0f8609da427ca6f09b520de3798fd28f87425c26d436b8b0a0daa30fc60f0c3d1ece156911e85fb07cc17e84da8a571254863407780ee353a26dc4db09a2005c211839a89b714ac00e824d09a2136c0f982770af603ac125477b817a0d32295c2710a5519c60f087b28afb158c04f824a8a5709cc37f8ee30a5514e60ec90808a57134426d81f30af64694125438d8a4a16a2181c6050cc509ee05f90ee8313160c705407383b60c542a0402383ba472a010cfc51a750076011802104d6099c134818903ea134426d81f103e60c0c2b182490af6402c101801d00e609ec42e887d10e207742c18e0b05f60c5c17f887f0ef621ba13dc0a510d2218c430858306a241b2039c867014a21ea00ec1f503e6134426d857b2016158c0c4801d10ce232443d88b704f622ba00ec1f309a2136c2bd86f303e2135c1c6801d00e614ac7d586b109821b545ba452b83e213766298c6718c901ce26884db095a15ea00ec01d002e01ca1c6c4d109b615ec0fa81f32016158c00e801700e607d426881f109ae326c28e85390ef60e3426e88b905fe22aa26ec5a5104a209c39387a309ba218c43880bf03aa) (ReplayFast.packedGroup 6 0x381c6604d2588423386068827699a344743d985cd1d650a0e6928ce11a0633441418d1a9f3740245644e51a37e09da2d5ce51239511860fc8f57015a118436685aa9c1b14942d24b538a4a3e6a4c7cb531c190a26144898e9c1b08347b8903b1fe112ae6598e69043e3832154ccb30552327a1b9c373095542fe05280daa083109c4e94a3591fe297c52d89d514461b9405e8a3497cf160c5f34ea991fe296c52a910b12d9396652f896d06b228ba728d0410b49388e6ce82c11cd1385672c8e151ca20a0c7114b638bfa1a8c28891aa92cb1e441b4495ba17e3aa229cc97512b6259429c88d08ca319448ae45538aa62d8a807d00f052946fe0688f5716890cfe7218d9302fe353a04dc09b067e090a873c68121cd459e16d831914793a6e18a831b15b9129e11082271cc50aee253874485473a6c15d82a31b653a6e6ee82a11d35458e8b18ef70d2e3bba342c33f0d0919f6312867c9f8b022c7e25079a34e459c46a4d0ba37e41e204ac095039d15ce2dc85731a15302e8d68c0b24552f4611d834705120d2c01281c3038a01823bad02104aa1dd41ff8bd0a3e309ac8ac51a597e63e02382c2991f261c128c5c4ad23e1023604680b48e5b13ac39681f6a00733e41618c869fb308fc05a4b9b859e2e6c16a4117822e1ada11fc091047e15824c6c98d231505b600d816c9dc33b7431e8ee09f33029463d4e81888e320a342c55d0d0935867f88e808b2f017c2cb4d4d895a1ad202ec05d082d221e0f988868cfb1b4c311867c8e0f31ac6b282251a990efe1df8d610fb118b6279900285ef18b417b4597a2560edc7cc851505ed03462cb80d0861f1c1c7ec8223061d392e65583c71c9503460688264848309048d2416d803205b448451f98ab215747c44e0f9c1e1b4c6ad4fad838a09922fbc107053117c603581d919b1130e2fb84c30be135a60908fac8c6318c46b4430f844234ba182c30f062a0c1450f4e4f9eae393c90345179f2a3d5c22d845d0a2e393a8f7c6f7245d04d6943820b22b2083409a922ca3d733cc3498cf69b6336c47154297820e0a5a0d2cc09034a040c22644cfa53e0a6426791aea3531ffc8d48525231547068e08ad4a3d30d3c1ae8ab2a317462c54f835915e546fe8df8ac906c226428f0c0ef07b601ea8eec607225e383a8eacaff157a0d7c4d051d3958e149456251c795662b541a889b8a37f0d741ad89aca36f405435851a98ffe14944c651a581921f628d1cacd08d22b4a8d0c4d31fe61f6238cc1830e31466e58d8469162d465e8f1898d156a11a44dd4ab586be2ad275bceb7147625b41af8a5e9bd715d46f551938b9e22a2157ca7f055d3ade75b8ad506c2264a75bc35b1d6d462e4c6899ca1c7070c87151698dd21a3a083c10722d145fe37c9298a2ef0cbc19286f922eb18a432e516da1d218228adc30f22b54576406855aa2b70c5451d500f8212041c8078292a2330b6c2948525149d385e70b9118a2af1b942c1812ca2ab155c1fc4b299eb23e148724773964211a4594447d88fa1aac3b951538dda09ea431d1b110c5156e30292668aaf155c2ad414b8226052a839c77324cd40660ef901884c741cc8a182629dab3b541925065a45e3b02433c8671fc641928a8c7371ebd43a62ae85591cf1218e089886297470de4314880c8caf132c5d145e18cae43a22d5c5ab0bc1452e25791bca29344d475451478a52149c577508d8d8642328a2c6f90cb944fe0df84169ec30de47b04deb8af241926bdcd7b02fa37aa89dc617235d2f362ba862d0c2e29d219ec33d179a0a6289cc31b251944d626984cd0a7544be36986cb0cb944a63a292630a69179e36c86d50bce163a88fc35f152d41963779064a237149c29489c8a2332bf42928afaa21f26d429289b6a217075466c4b2d965a2b4c1af89b6a21326d4595835f15a1441e26c9156a20b2514234893e9d332ac42928aae9b7f3a6415e82a51b7d3a6674c82ab1bb143ae373827aa1d319444068608a1cf0a141a350e3837a066a119c2a90465435e08f85929d43075c750436b83b60daa006c3c3001905c601781708ae313ac2b84e6186323982818c6ed20612d362ee8b4ca077178c81d460387b6368a098c1310c053fc60fc8ff0a19f145c36f4475892a11d26dbc3911b6d3a8625a8ea0a18f03bc65d400d89ca0032817c6e9205d038601980e09d0b0e447424e6188d23982860c375241142fe2a791ea9b9b0af415f8dcc851f058c147467d85fa19f23a4c1d30e911dfe0a990c6850307fc3bf82809fa73f4c0f882f0a173044c4c850779ec615b25fcc2f105ee07d4316478f8f1e41da246c48d087e2fe2147c2fd051e0d2a85bd14521523e8a76dc3ff1db542967858e41044a340284acd5107fe3942845c6e30bd61912758d1a105b50a3e11e828f069121767588a2a8eb321743ac50879476291c43e8a40a1033d7422f4e5b9e76396c1128d2ca0130d44554467da01219f21eec3ff07b93fe617e91ed0cb23fe2378d1ed0de141e64b58a3906be294a83ad1ed1f8141be90f91eea0cb487c7d486a30dbd418e04c83f49d0324241074e058cf21bc265fc60f065d32ee65f8e051d02085c72e421b9976088410d8dfe9977328c10a8cbaa097412c8298e4504423412829c223044e328a825cecf1c56089467450479912369c10b8d929c6734141e18cfa8e0f))) (q (q (ReplayFast.packedGroup 6 0xa0a16ecd23001e31d2141cf471a4a10a2098c2fd0de646e4256920b0cee4054226842915663ef204ec09d09ee15ec09882830df2480a14cce150c564852141c131065d09062348a688313005401f91c282630274939824704920bf427b857b0cae441c1cb8189032e0b4c141831f0c4e393c098827704821c12141c2fd0492091c04e92730312065c169839709ee46bc4334197872e112422281970d9a42048f3845e832f13041e7923883130e5c27b809d0af615442a191070cae46bc939829b0782091c124856305f60624198837702ee439c8118f75051e3ef47aa815104f2113424782830c6e478437c84191f8209dc01583bf101a09344c1861503f2065c709822f1ece1d5c14c82dd027e3414636871319450b766ee8d9303da374a14ccdd51e1a1ff472041978056236c14c91b105ba065c3c3817d080a04fc80444059b0235440f68d76832f2b3456b8a7b15ce265c0cb8ae085bb1e3409f82dd2212237c3f3835f080a02fc59a42dda396382c3ce87a10b061e1439382dd01b62a1c052897e8f1b1e3488488df0fce02940358c7491bf2cf41af89c28f1b472c705879d0b061e1416e8a37151d0a6601582990f1a11b40358c8b08a2323a3c3c9950f0e25ea3f3c981137a1e1e05f87868f1b1f7c3f38f670ec208bc6c6878d1b5d236e8d888b91252248c4868927125a12e42c183710cd61b9485848b99172237c4ab48b9a396382c3ce85830f0a244485d8948853336646f6822519210a0e2bd910721ce0ddc32b86351191062627b809d0af6154488391af048e09242b182fb05060b4c45c831f23c21be420c827705320dec00d8fc120ca1f6405b8e7b0ffe46c426e818914c61c94393879f104a008c8f190e50dca2b54052899e91730a0c1698397013a13dc8d7824710cf3d1c903428389ee02742bd92730536091c124856305f6043c2248445058a496c14182d706f20c7c8f0895b04ee09341e78419004222e488288671d2a34047818d6b1dfe3c2c77c84e701fa011c6db48b9a48a0d0445c894b23623aac3ce873711b604a47af48db8bfe2cf424b89c291733a5c7828f1311723bea1a0cf0f11b62554234894e804346a44c68e6100d60082141c44509ee02742bd844924b6046c162810f072e46bc939829b048e158c17d832d23c21be420c827709820d041ec898303a218540fc82831e1e244c4a089cb017e28741f690d9165626d47508b26943b460c4c949cb963a26bc24a8b189283251c46c84951281244e4a58eab0f3a1cdc3c289cb15220514170806b1225272e4a585ff11b5252e5769235133d236e46d91f7139624b246dc94b092e236a141c7ff031201ac14185ff23c63d64391868d0e6e2bb486c81448bff1bb41c3834d0f3a06cc8a84189a31e234c0c4894a86832874406409d8de615d4123824905fa46e425690130da619dc1ec83cf083206ec0df834104a202742ff8276967f2d1413b468d933e1a3459f520784ee0cb41438982a2af3ae414950518aa20ddc7ba90371d730de4173880c982737546098e40944b08244c149d994d62904512836b13b138565388a4723ee299259fc99b132a265c8ab897a93972354494892720a2248a202c9cb166a2cfc0528404832f0dc470a40b5832e02d2029c0531d71466e7ab8b45240d4416882877323460fb48cd4aed8926125c57652459ad63bfc1fe8f08a46b12444cc520b8de63ec48dc4f25879e420a130c261041524967928d329237482c23c48dd88d22374492835112350c9e1bc83269b1b365c4198d8ca45b0b6c2348a56a4570ddc148522785fa2fcc9264b638d4e2d8a912c101039940f621d903ca41711ac4c64e61a31e234c7308952a03726442498ac2823b04749054ea980d63aa266cc06b19b1056e0ad901aa42b295452d88ff07da28ea70ac1270e9935a637c8fa8946f04a451b48c9897620342bd48679c2a390226ac4d51f7a23222ffc57920de219c19685ff05c60b4c8ed8d68a42302bc059c0b3004917fe35186a70bfe288208bc1f9015a045a080c03b1f021cc408083449d0f441c32b8e8681ff3e048d280ff02023322516ca2d14720d444b5486783f202b4433832e896712cc0d1520b838a06fc0cd4b2388ce2c8a4b8c6e52409240e4b880a51205447e25790d703450a5e17282e7052e21fc0e74e878bc2432a640cc811d0d3e6e49d8b070be22c4a23cc4791f36447c198835908f148265628b1306be26a2743c2bf198f34ec10b8e8699030afc43dc2250432331a42ece451c8218f47244759843232020e6c85d039a21ec3ac4e139c263a341128ccaa40f4564105851300ae105a901cba30649217643d885d039914e60358538a03726e41ab898695670ecc841415b86c20d5455940cf82b6406a065c0cb019d48061918276a3f728ec4c98355153126161a78984a2d3320c197515d91b226c44da9169136d4476083929ea21705f46ce4e27a07e10a2510cff12355274e4e98a4f11fa1c3451043818b0a0e026fdce271bf6087c64f500998de11446394bcd86f215e45e64eb3813a3d7273fcd17042e39fa28dc5e321a50d0617e85790a350a5e0e78341052d0be67ad82f88a371ac436a851a8a5f13bc64182fd048e1bcc3588eb3108240fc7d8832d1a4a14bc2144fd1868e0d1436581bb09813ace64182fd048e15e437986b1207e3ec47e882769c0f) (ReplayFast.packedGroup 6 0x32922f6c63d0bd9185e69d8c95058632ba2fcc3c3079234340078c6e8bc338cc1e483c51df9165689981cc8b0f16743444581a3d2470229cc1d906e511f666084dd080233121dfd22b18110d067018ca882bb3dcc1738e90821b057408642b5868a44cc5ba428d841a144c7ea90ce823304640cb41c7991237641128d9282cf01ac0984021838e3a040b381c704e613dc1c582fd00420a342ba83d91f510a360b381c704e60084190832309ee0e2c13383750492091c883895b235e15ec8289157077e0abc32b820d0ac6180c51a8c8321e6106424784a109ba0a340528538851b239448288f922f224020e3c5bd051a059c30f8249051a059c22591e10056111c0d1827706f6110c1cb84f50bd20bec123856305fa256c9338657235e2fa4743855124b617841638845065a071c7ca82eb0dbe1b8420c82b50b0244141a08f0f12960d3403580bb017233fc66b86a119f90ad64c691a9026246c4035836b18f2347464a85871a690a360b385bd01390a266d482171919059e7e785bd056a059c1248247004209dc27a860f22960e5c225844708860b3413c928f17d2158c17e8603079e1064146847d050a0a2442181f920961c1c808828b0d761a341fe81db117201ac676447da0960c3c4c687ff0262465c8d88cd8856b059c1ec8bba8533129c69a82231959071e1328cb91305059e0b38299056a3f3c0e342b58b7615dc2d785b92182162a0e3c29902ce091c17e847d20e609dc35384c1037e071c87f826485330bf42b98fcf02ce181413b837b02ce13d41239267235e154414c85950df22e8c1829037181643cc0e6429982ce13d48d7827706f6499c2a88f89220e195c12482470ac60bf42ca85f903461be48bf841909820c1481b81bb039a0ad414c8ecc8bf3111c0b345958896059e2de816707b2198a146c28d08b916060d18f091ad63c0c77f89b31ba9071e2fe86a30d4e28820c8c1c7032115fe3459226823b0bf408e433d812e0cf22afc2752275098602b82608137157c04d45538df2230a285c0b1203112ce2ee850a891b19ec24641f583ea38720c8c1bb032111d60ea874c86d711a486e42b983ae11d215ac4f524b10a8e37785f8851f15fc2c08754851b070c0e48eb2851709440c181811a810a26145828884a33714766817f1ab90906081913d0a360a420d4c6f32371033e37984a3035102562a98095252900861248241080a00840b3809d03c20c7406784b3220d09061208167023e0082120c2d502cf00840b3885f0139065e0fc80ad0d6d059e7e78249048e0a3c710825102ce441c01082fd0482078c14682a3095e29cc0f1928f05b63d2c0d0855309ee15ec3188595032e468430b83fd245a0c3a151d1070e560ad2146cdb902be434c89e86d30daa0a32120c249048e0a3c710825102ce00841518a7303c60b6c2b182fd095e0dac4ec81a10aa6065c1ec86310b2a12441fe82411db10a8e0b3910704a20a8c395824900420ad62578f4d05ea1b3477142a3849200840f18fa6851f00840b3910704a23a4c395865705fa091c86984f71ae10a3651381c914d9094601082490505074652f8a3b06a628ba0d2c1a502c607446ab8d9283a30ad41598da0834b36c46e68e3b058236420b3c2030041058e15b82b105723772010c1a50cae00841ba86ff1f9e10147cf824909ee15ec406816306563ae41758633055e0b6c3018cbb09ba48b4234890282c71bfc1ba8fcf09ee15ec4068551048e099c20291070cae0bf418e82d30c6a083430183cf086e0e5c5e884ce804309440d2928f0042027412381d1034a00841288277049a091c0b18e21013a13dc939857b235e0a3c0e69023038a059c132839705190a3e7158dc51d123b4c42c8ec682c709440d2928f00420274123816303a307448f24163848e058a128c021013a0b520e8cf75039a18fc16d82a32311058e88382950526058c81191e4806f0a541478292804306949478449004200dc01f8730806f0274749824705b63f440e84021813a069414d8247049209dc167824d0206094414280210ef200dc7ff878f0db2260a010d28f021e0bf493981970042412a128c09d059e040c13b8247089206948838b9b04a200dc7ff89830d9e1b546f784c084a3091c0d29107013a2e6c0bb84490492094494a928f021e0bf40cb904b10861c1459691b120221c1c0c1894b11c217fc4e44705908618c418790111dc2060c1fe86bba21e4572128cf4f02ee13040df841904a2216a30bcee11db116567788ee50c7a3bb20e8c1cd0c7d069684b81a5013a15e437982fd048e0b54167810304ee482c30b91b90242289480a41a5813a15e437982fd048e0924710827706f607447499013241612b40df859504ca08240d241d18de60bf416d9013241646e40e881bd037e10642ca8679075e0994420863f0c62461c35d86e90a4a23ec46e920d070d1aee35d80a51d511aee4b4897523ea25ba315c319148514be6098ab90d76366201cc039001e349c65482191979101604e83bf8892320a1bbce8b0505027604e8249223d0a0e25781a28263463c469891d06a2238a04ec09d09ee0e6c745824705061be409891af0af6195c8838ba306ee0c921b5ca23147627541b58a5a86ef0044169818904ee45047d69022826313dc1cd80151d160bf42ba84ad026214bc8374283865e13dc04e8e8b048e)) (q (ReplayFast.packedGroup 6 0x1ac74c91e1157a14fc32fc46b1a5d05ee51091c70cbe2ac43bd8577155e05ec3a5802112422af4036852323be14fc03d8cf482f728848e3877b0aee2abc32f8ab106f60d4437885230632234c32f8ab106f60d44378866102f607e48958aac91a7197c55886e906f6074c53b890306a240cc378879d107245aa3bdca21238e462c51646f19546197c55886f112322a6418c86eb06f6074c03583870f421c9c3bd8aaf04d61e944f5477b8be2106455546f184ea09a432f8e99155e2ac454c83190dd60dec0e989eb070e1e743cc878510723ed453e921914ee4a1c556465f9442471c516860723e606a21bdc37b11b215065108a6f238d0dee5168a21238e462c4c98541155e0dec5588a3503ba158c18b8e0a86f703545168a21238e0bf41bd85790aea155490f8d5a86f7035432f8a21238e28b41bd8e0e8cbf28848e38a2d0c0e0bf43bd86ef0c0e15e42ba85550cbd15065168a21238e15dc37889b70c0e15043bdc9bd22891bc64c986eb04d61dec4af454185fa181c378437b9326077428e82fb11a62abc2a48541135e16144af89930dda28d420c837b136d234e4c982fb1442471c7fc8ab10dd601ac13d8a2e8cc301c40ed86ed0a4e21b21bdc0d506f628848e38a2d134242bc53b831f0c52356a1bdca21238e28b430389a10dde0dec23389b12316234c3304a358b0628be4d78419123a2682516d1fb145a261c1a7896c945b0d441ad8a2e944b28848e3857713262a641aa918b1475240e53b899315320d5451d8a21238e462c4818ab10e9624840108e7115791d2e512890323be28848e385771d32264c0e98ab1155e1ba42b18a9902a609a44f784210b0a2b2c2d184b90186207c40d882710723ed43a59219204229dc56681f922552896481899315320d5451d8a21238e0bf41968bcd0a29240e51091c713262a641aa8a3b0c0e289455e8425120600848ee4a259442471c4c98a9906aa28ec30383c11a9a28848e3899315320d5451d860705fa15e42ba8d691442471c2bb86ef13262a641aa8a3b0c0e28945668661063e22f40c49228944b28848e3899315320d5451d86071206289455e4903884a00844814a2587822a6451091c713260d5451d860708ce404c6a681a923e6021c0f288d2944328848cc899294430d7c93f4a1d9a22088476b49d99d1611324e5cf7d19920b8c7b6903b04be09b47e0832c87a314341e8853a915722ac7398e29042e086467391231d8522ae93d8ec31c5208948f08ce6832b22ac0278011032206547d043678eda1e441b3496792ce008a4e2c0f91f19223e17e888f21c522b612288ac937b1b3466f490385fa240a4d9c4f31161265e25b84b5163d244e2c189128393339466b869519cd01760e4805c855b39f46ff82ad1cdd26361978985a2ea0c9214bc297201d1e061c98780930317c456c497fa45e3f5a4bdc8a10851256e1f0904492af076c23486190632303a426c0bd0b0a21320a6c12908ce05324a5c6e50ad643924a0c321250d225e2c18896923b0764036846b0dd60c6490e90ee881b02fc7ac840d0e3d244e05f81d90632473c488ce0b0f421c9c3e4906101b9243630591de92130dd41bc88429207484c6fc48f99b76417a471c60f10e1237e180830d14452376233903491b7129481c488b894210d444584c10da645c22aac5bd11b60dd42aa809c91b70084469c8d30b6e45943f382d90de6005430784ad013a0c748db82d291a7180c1b1c55506c5233623389c48aab13d422384430c1e16f42aa48c3935a219c4d0455599060084214857b17d215546928277099f145c0608b4486c709241b14405929628721b1c5bd0042101414d809d09ee0df418e81e719061bfc9149013087e004400a82d3048e47944648c57099e150c1988cbb1cf6220426e8fe100721db47b387910eae0d8c0be86dd0e9b089428546dd9b3a49546fb42eb85d60832326c03f245110162de84048a6b075405281868a17087c32642e59212315a0efc8c307860f2468a40c58c3e1d3465740b18d26130c7b18f78812f025c0ef80b104d2068c28590ed21c609c419682d305ce092c36e84bb0dc1025e0758535079e039407888cd05a6476412582e505ce073c04b8397018914d614d826901d6092c138832d1e8e45cc29a827501aa353473d91a912361c4a461cf29078a34ea45cc527168121fe8ac903c90cf125c24889a6908321046a28d7a908337546b5817f1e111f9e279839a8f1b1e3472b82c11b2d1e3615f82bd1bc91e26657813f1b391e1e171900e8e273cfc3898d7c8e9b0f147264685935611a44d245ad8bbe1a1436f415b82b63962268c53f226a134427785ad2292487c53a473194a6293c2b58a488d831b0432247138e2639720c6c18d0f12089410f914d09551456379903e8a2314441de43b7876e463428a86e08e270f747964707945a1b3e367835b1309120e275868c8133105c04c848310fd1b8604b887f0aba2f02324d11b135614944d444d78a461922268c4d709a214ea062c0c50dc10a6614c90108907120c1fc470584be3aba370d18120591b3e8cf899085530aa415282bf19cd1aee90f90f68d6f03dc402447f88fe418a350cebf1bf117b60e68e7a89cb13942f6468d8d12399c2748e688d13139c27284e31cd519ee6c18e631e860f7479746358a464832318d14723a5187e72583c90786) (ReplayFast.packedGroup 6 0x2b40e586db0892111c21f839b010e117c008911112ba2d1c5b78b95170a2dfc4f5850692bb242427991170736004436d81cb087e117c8888087088e11240568a21144a28b45cb8bdd178e2efc283c5cd0a0e0f144ae4a2da22e2424223843f09e60e6c51082170159289609f8baa9443003c5af49eb81ee03e45bc9115170926362e680f912bb11444ae490987b20f6c056898d2226242460d821f16a926361ec880892bb25748924665a0ae19924c4cd371e860f2479e48bd917a376c6a481831be5240e03588d08bb701c42ed40ed87fe03b204bc2750a7e025a469c3ff1f4503b62a2808501da42a494048bd917a06040be8d84917b35bc0bf8f10916f26fc1a989888f7b1ef46b548919a0234cc34a8d3090af3d8c26140b189d202c23decd810d2a35fa36bc1d7180d1b0634a84e90f791aee03588d68d7313a483b85f48d430ba47b8463b8c0a1a822f7cfb50f0629f21c6c6e9071916ce35c86c08ab714fc17e857509de1aec2ba855b0bde1f9c00a84ef1d1614fc32986ef0b6614ec45e84d10dbe113433b843d1f7606f426045ef8dae06a22adc55b0a7d172674582d489f718dc261445995fe2bf47fe8bf487cb206442a43a185c62d321c8c00308020e441d084471e4d0e86051804e8723000c027840107ca0e841c880a308923c9a1d0c3a10802013c0518f27087e3c7a1f2c0a31e510e867fa804f01463bf21c8c0a31bbd000e6aa804f0722351c2258d8900060afc6b64003814635cc6be83a1089636242758449088a360c6bc86930b9a474441488310f9a1d84218800303ed0e8622884451af10e4602784eb0722362416187fd0eae1d743ad87a7103220441d08d79087e360c6be869310ae130c26384c50b96172431d856d014635cc5c78b911ede160c1f291e118f10f9602383c5074d0e86275812b1af90e4627c83351afa04fc63c404f88b20ffc02788910bde13ac1c884491a8d0e466be8391088e36221c8c7fd025610fc6bc404f91220e4402784470892105422383a1027e34ea1d0c44718be221a027c391112217bc1d083e507b610fc1de80e7188e013a1f2c891087e0e841c885ef077a04fc69343bd89d61a421d0c5ef112211245da843f1bce221c64a83a11f9237621d0c5cd0eba206442a8dd8872322441c884491bd90e4644884471e820e4421f8f34872317bc22c886507ca173407c82c3006607a41c887fd1b6a1d5c27d87cd0e0210c4020844f07423c8c1e783bc912311641fd8f3b08b20fec2f783ff1b0613ac45b844b1e8a065469a88911f920afc34a875d103247442228f36916f11641fd8df107fe360c09f8d3507b6039c03d45ef8bde11641fd8e628bdf11641ff8d550bde32bc5eb888781ce0f6c02745ef889217bc6ce47798f123972359c0eb0d1517be09f8e5c88b317bc6ba84011e5e11246f185ef1aea10047978e5509d611642238f2d1e661a4609587fc8bdf17bc6f18e55088a3cac2248f2f08963ccc3598d1d032b039c1ed90c30d22047c0ca46b3805a3c047ce86b324bd17be72a87790bde3cbc0b788871e6613e47968335027e3472443c0330d260b0c3fe87570ebe1d743d3872f1032045442b84c31e5a001c09f84c508d611a468e83a901ce426478d45ef82de111c21f8f331e563c0434a85ef1ca91de64438d1d01ce1de48d94887827e3cb2432d24f1f21116621f8f2a82571d7440c875f0586173409585f2864f219422c4195864e0652439c1db20650b9636d82e4832307140c841ab8de621c202bc0570355017636c805c867b042419e48639c0e39ea411c2fd17a11dee1b08862896713c4259454f8a9e4142230c1f108c10dde7c3837681ff0c9c07f44a7894e38d22c0c425004107462c081d08d87079429ac4a123f9102e018872c851702fc0aa83e10a6a1cfc3e087e908161b0c4114251851609446b1817d1b9119be0bd8e7a86eb09cc1ba8fce8a83099c4fa437584e20dd427b85551492320c1cd80151d16111c25682af235e150446441718b2e420a07ac0f517ee05c2238c4710dda1b9c595447195a21b9456a44158cde0f6420a43f188720fc220acda10cde13cc8918c99082a22c410b8dac800b11c41fd80048e972c2457b856b16151bc607390988cdf19bc64c83db01de19bc64c8da11bee08640298dac8cdf19bc6fb45e787fe42da20ac4150bce3264337c2251b41179e1ed88b6882b170c6fb419385360cba03ad01303ce0272028cf1d1a460f1c79a404f80ea1a4402780510325016e0fc80ad0d16015c02d819286f3179c20b43459d963a3c6748e751d9221cc762432781d62f842e1844b06ea0d141bc832704390de636886db0cba0de41ba832d059d0d16432821c84ff458c7698ecd0d263b420abc66f04fe055a120c15f04820d1212dc5c323f2221c20a825b23911aa62bc857504e20bf4354898d1f522f3419645df8c4e294493542978bbe0a5a303c1a505b50bae36986cd1fe20baa2a0c6cd05ce0efa1d6c3e1208a3ecc81743178dd60c5c7c7417b9442471c516817b075a0cb4303877b0aee3a8c04e43ad945a0eb451091c70a8200848c54541884a0eb65168a21238e0eb42bb918a875b0dec1d68351145a05ec18f8ab1154614a4038846b23c214fc69743ad8a8228945578a2d02f60c7c5588921188217c45668acb0c6604dc1d68a2d02f60c7c5588a251242))))) (q (q (q (ReplayFast.packedGroup 6 0x154029849908b6028c0d581b5a1b61b3444541ab819e06ac3f180a300aa014c25c84b5035a06d40db84b708ba2c5c5998b01080215ac2508b31188a30c45ea827510ca25242e18a8f0936316222ec4b7083e10843a5845d098224fc4a9856b129d130636381ad036e1afc25b84c1215a2c82260c0a5138e15ac4e1445d894a078c80686cb0981116e25c84b5096e116c4cb8b2f083e108459b894d0ad6029459c82031381116e3a280a308b630042748703102a2aba22dc5cd24a6117422d81bd0d9a18bc26084490ade2e645d38e7700962e948a18b9c8adf494c3eb8761097212d43fe80f917a62f241cc849b16a2448c5ec44e9a1be3114616844900962eb422d8c4317de04fc3178ff316c112663d787ab0ec23da43fa9253155e1fdc62287fd08922eb2237c745035610d459240ed80a6015425c83eb0f723da49298f6b101e1f943dd87610e3a0ffc2a284e90d8e06b40db86bf096e03b422486a90ffa02a480f8f650ade2ec42f590ad08d903b61ff84b907d61ee43fa84991ed2494c6228445176603b4613404b897212dc0254085810a12e425a846e80ab033c02a8c5488df0ff491e846e80ab033c0298055186a26ec5b5849b2246317224dc4b70786126a02ac0cf137601545b549bb8fc6033c55584f313763172555c0cf027e3a2c5dc47e38fc6033c1ec83db18ba2dac4ddc22517b51f8e1e08053096e0f3c1ec83db15561a44558863d08da1f7c3f187a70fe613f455789ba95632da422287fa955f100424c4691897212dc55787ab15621a446194ab1896e18f427e846d249230b2557c4b71ed21f94929846d0c7a3122555cc4f16ca2a461128bd2937710fc61847fb989e04fc5db47f797aa1aa621f8bce8d230e940238b68893718f461184fc88df12d41fe924087d312d45ae8b6707fa126a159c13f1885033e15980210492014c06784f713d20e6c745843f004e0fa42378b51173204fc5e9446f89da11bc2d98c250d223082237d2550eae1f3492983ef975a310c09f8b6087d3495c5be8b7117162e1c3fd812b89da04aa067c2470042092402980cf09ee0e6c745802707d22ddc92b8b7d08de2e0a1f4c3e9177a2f145ea8bcb07de3e2c95143e980a61aa402984b507d20ff460f87fb0d2e060c3c6c75f0e331fdc24e43e980a60fa460f8ba90ff61e340c18c6687d312e425a808507d21eec38e876125461ff42d940cf8042033a388c7610ff1033e27b839b00264a542de80cf24e51aa661d8c05184e11be23787fa85671094138824704ea13dc74580f101ca0acc21f84d10e221aa48f291070e3245dc25c84b5096e2a448488177038611ec2108b2e8e3309d4197832d05a60b9c464471184ea0b540d286632232388460e42b380a6092407884f71d1609c412380d5200e0acc16a871123fa3882159c2750ac61b1c25c84b705f60acc210871913762cc47418ad68e3313dc1cd801104ea29bc03c8657065a0eec841471197fa2f0c5bd8c0d1832020c27682bf0e3111be38883ee80a72f7c5558c6107b213cc029821708de2fea556c5c307a12aae112805396da03bc5b6912318c20f6c029821917f52a4616982d5063e17da547c06d0c5a42140a34a87860a210c17d8bba94fb111c0d14a7b862a2b221dccd171a5634a46478c7301da33fa02cc05907710c5e0ee83168eff1b94834435586aa1dfa53bc52500e529d6235868494e73d841df4a6d8b7a10a41238fcf19c1221e6aa910b1c89021e04388868d43021c3504097810e025a332c0870cc917de04385f684b7021c12d4363810e0d8a288c0870a210a5e043829689a3021c26845ad810e16b2534c08722d91c160438704812b021c04a428d810e0a32046c0870119294e0438b629193021c4644a51810e447251bc0871bd519460438650946b021c6b0416d810e05b2517c08722a9041e0438106945b021c8744557810e155a512c08720c9288604390748bb3021c2ec458b810e162a4f5c0871d81272e0438e789367021c7b8495d810e332202cc08700b12036043880c9223021c94f4909810e335246fc08720ad214604388509013021c7e047b3810e3f0a36fc0871f111b6e0438f7a8da3021c36f41cf810e073a353c02104951a7686684351f7d18b60ec905883d7076c0f544f583ba160c05f89110045137e46f92928167078c2578ffb215602cc0d141f189ea07c42ee8b4b09be1a8c3538ff088b328ec52d8a5522a623fa0e3c1c71bb21a7403181c71bb20f6482385c31365071e28e81c70a3a16cc6ed83db066a13e420a86d11b9e37541e1863d08b210fc6e9800d08a22bf49358af688b3105431685b31bb6375c35a869308b22c5420083fb1a863744878886a8da318b484c469da24632221e8c4f307a118b634e8dd901de32246c986d104d2350c13a82171b4e0884287862d1eda371431b82e31f5636cc157919308291b46043869d1bb203bc644802d04ea375410b8da70a1e18b40a186371b8a272c7d58db30f66105234ecd9301de1a722d9c5b31bb2364c301869d844a32222d9c3d9224632246ea81431b8a0ace04385b90ab6459214ec2b1053a0acc6c743178a520c5a284c5b30d39052624981488a0f021c01e808c868b0f64284421d849603ac13b41cb839a0d120e0c1e10649021e043821d010e2022056d067199d021e36881c10982407488b84f31212) (q (ReplayFast.packedGroup 6 0xaf41b487930f221cbc3ae81150ffa03e469d84431a4d041603580d5004201ec2cd86370a7e14941338105063633d2082ccbf0139013637b81050b8609cc0268985047f108c880404d874a106c2e18663009a18947ee85b5049209d417e803d0886111c1ca860907323f6411f8fb711890e962e191010cc504162e1860b020a198a1b9c69510ae48ca082c1050b861bdc305826b23c20c7c1b9865d225e091417582d3074a00f441143a59a1e1bdc13a82fd1222006c0598bf2820b170c37b860b242e0924135832323c20c7c14d837304ea0bf42cd803b023e0b1408d868b1d7641c41058139011e44cc04691dd0cba44bc21184bd0c463a7c0828cbb1cf63314625888102ce11e42a38eb50d72077a1ccc04d048a19f21b9c5c3079e440420f8fda85e71b4c313851085b319046b983c518f104d609a8c9a856711ac591425b9a7e367c1ff8d968427425472f41ff88d6119c4a841b78eba131c60b41b5892e34b20d6c6f3213506ae1fe84011a3d065646f853a803b093400e8fe2829f189c3d9404b809614e207ec04b0b0d03ce025837281db012c7cb40e780961c52070c04b0e9d033e025870e8153012c36440878096200a042c225190d014e14b82ae8097014c27c80a9010a012c0438c2e8153033c0428053015213e419a813f16b502a602580a900a5033e042804b00a6039c5d380a989f2021e1e78f86810b021402984f91f0e012a042c3db00a60214225844307dd021602580530856021427c844b1f0e2ec419a83c103562d92042c0850f9e1ea4025805309f240747c383350782033a042c4b9096a12dc91f8087085e10b400380f3098a171c1d587ab0fca02141e180e7009640745db40858096014c25b846d01ce2e8427c901d176e0cd43218b4f174a0b1c89b821f1739015644586cd0329012e025805309f203f41e0844b00aa12d422189e9088e02140548bb717b231240708c288153014c22583c907862d3c5ad80a307d1021602984f90782111c4f4844b17622d946268c4f010a0f1c61c80a3185d012e02984f901fa0f0402584430fce111c00980170152182c32c86550c9e17ec3028a2f0aae43e40a788b109660bcc0298e8121e20c140e68c0c815322fc07e404b80a6112c02a91230096111c0548bb9187e021462d40a980a6111c2258055096a00ac221824701da02a45d48c1f1796038461b40ed896a2f545d98c2701c23112054c085173e16cc1098bac809703f402a805309f20f0422584470152170c4588053175230ec60f8beb005e060420080ed0fe21fe43d3871d009644b46158bff0a1a096c29b40a987fe02a45cc808517a90656365869c82ff13c42df86df11be14f2054c4b907d63dac40787bb0e3a1b1c0d681b70d7e13ac05490ad1f4503f60738053088e068c02984f900aa0cd40ca83cf07b205fc223844301fa2d3c5ad8b61248e033a07ec0fd035604fc61741ab87ce04fc3d5924b188503f602984f9096a12dc5d88ba7176e2ecc5d683e7086603f43d585c717421f943fa814308da12745d286370d0e0b1c309417f80a6111c02984f9066a05fc02a419580a613e419a84470736110c00b819502ff05fc5d98183038d03f625c84b501fa07fc1cc87d1174e1edc0518ba907fa490a0bfc17f189a04fc5b3419580a6111c27c84b9096a12dc4d189a5134e06d41d980a3196903b625a81830d32127a073c44b00a5033e27e83e716d10156029805508962dc2043c5d701fa2fc202ac053171613e419a813f1691014e02a808701ce2dc40678b9300a606545c3843f17162e340768b8301462e0424d813f1722448c5a4419580aa021c0738b7100a649445b940e780aa033c0438b9300a611145c385cd0892494c5c58b8d0f9a1a4c41484e505b22e42043c195019e014c25a8087087e0e940d58bb118aa3134076869318722a445b280e70afe0acc5e941ab810e10fc1d2845d00a6116c3ef8f6b019e089423780a317962f6c0d58bd488df014c112849b179111760298087087e0e9424d863d032a11bc22e8ba688df021c21f80cf00a6028c3788b6716ba03b45b5445d819e014c25a8b5b186230d4073869301da2f2461582c30afe130c0b78719105d0e960ca901d019e014c25a8c5d176e313c62c869301da30f409f8b6901ce15fc5ec82b382de1e343fe4087832a407404387fb15220654029845b0fbe1f3492982b31759021e0ca844d074a021c5b043a580a6494c3e68829010e014c0ca80cf16d62d3c5f68b58832b065480e80cf00a60e9422e846f18ba2f6492987d70ec23f24614446fa03a06541d2845d00a6173425a84b708de12642198c2e893310ac1e4869088df033c02980a30892494c3e787e108b630e462680ed18a9116e25b845a88bb014c2e680cf16d22d945b5863d24a61f3441484490ea22d9a1f3c4b9096e48da1d2c195203a11145b08c49044a2f3a0d5c3fb07cd03b61fd923a80ab06ac02a8053087e11140768b9917662abc3fc876124aa071a076c05300aa03b40d5843f088a1174215846f0fee1ff43ab87a7189a028c61884b9096e126c62c912316ce011c1e283a488df01540678053096e1a4c2008aaf0ff21fd43b088130ffa1c0c2378bbc88bb2f2c61d8ba9155e1c443fe445b8c7a0f2423641ab81da015402981ab186e494c3eb87d10ec21fcc5578c3b08922ea43fe8bca8357) (ReplayFast.packedGroup 6 0x2bec8ea838113e909be27b85810736005c06383630df23ea42a1801105e643cc0558f870c063a2c015826f19760b642fc817d168636ba1b1c58109ee0ddc1b184810b7a091c1cd8011018e180c237832f23ca195c2aa8269075e083c873866e86c712042de824709ee16041cd8011018e180c13883890716320c1b18377202623242bd854f18ae056c73d448189ee16042de8e8b1f0e031c70b83771f9e02ac8ef80851aca05f4767446f895a14546418363065d0bce179865c88db15ac3bf4095812a11963a2824a88c715642ae880888bb477c6de8dc6868f073411a824a847b08f41a344318b9a1144218445ba3c200aa219c1dd06fe1e843938f590f4a275a217c4ff23dd10360ee86e724c21a7a065cf5d004a032c1da8463082d0fe640691e487d3100405543d185aa18fc33186068543071c8d682b70542386a1d7c32b065a09c42aa421b84360bec93d904a8757068c80080aa868b16947c290be86871a9435581a8866b1b3436986d921a62422021c34319e2010c19a43438fa6031c77343299f6e078c9368fb903350bde2858c7e832b404c0de83af05fa16040ca860d1f6206b20e5cf53065202120cac2fd095a1bcc2c083aa80ab128402a40c78b86031c1ec84f306861be40e58e8123e606520e5c0c707b213cc4f483430df243cc1cd8017002a0f4489a88b1243e43d487b84470886182c8fe903f1c4e06f413b82f701a208d48ca830503950d0e1ec853e829f1bac3738b4081e329d44668684818f0f640928aad0cb6194c32c8637029e10341ec84f30736004c4f48e8b203a170c4588345226a14ec404824b085e3f541fc85ad046a0b4c15790f308b603c40728271064a031c1a184d508660fa222dc2af05a618dc13b83211906274c21f843380e20ee40078c6318fa31a44418c64885f3a44121826904ce10bc250848113b110be59f8428829f0f64279839b002e0044217850d1bc244440a7853c885f0f64457840d07b213cc1cd8017002610cc09286ef101210bc438867507f110ce2069130885f28847519013227e10a2206c3d90b6e45241ec85b70ab50fae13588e887d3342c52543e7809e3d0a071c2910a360a5205ac0e3011602d2029c29b00a606921e3cf211e720f1c69443cb8796230c24a849315fd0f2e57c8867161d0ece15e82bf08290e9676a832e82db05b4108437b817a037c81490a0862f08e413b43138626478467c43139dd60c2609f80858626364404285c3061102166e591e101090c26279830886270f6c6438d9107b208946e543099162369410b9025190d0b860f090bc84df178485241eb83f6211c36282e082c707ac0b1900283d732847d28c7e82ff09a4435415786262b7209bc8a1015502e609481d900da1032055c157026e09d446c80ab017226c430c8423134214a40378317132609bc4af817f135e0e7c1e5417f883e04da0abc137017226c40558465074904de05c89b1015611a405589b5017226c409b8c4111b104de4da8137015602e44d886190c6e443c325883f0f46055c7128137863602aa05cc0ab03d6264c0bf89a1017209d448e88d8817302ac0bf89a1136a148c0f58993063202e44be8633026e18dc29f80710cc207e44c591e106f634120f5c3e701560c6c06a817f134202ac235806d03d626d41d9883d0e761c9c136d0c90366298a0f5c17f134202ac235807b0a52170c69740b982fe02ac30d89a108d60c240f589b50a4639c432588d9107e1e8c712899301722684055830903d626d4235861b0a46192c2f7883483d702ac0f586eb085d07ae055827511b214a47c1417f884626d421288d9015618dc1f5415784e2264a05cc26d12bd02ae4db80ab04ea236421189a100da02e44dc841f135e02fc0ab89930dce0c548774157883e26bc13a88d90846268403681d91eb21c8c3d881570a3a23744d8871f1f6a09bc4af894102fd055e13a88d90846268420f89af00da07647ac871f1f6a02fc05c89b902ae264c137876912be05fe911897c82af1b9c87782fb086502e613a88d90846268403681d90df221dc2568c83083e26bc7ac87230e6e02e42dc852d0a6247b42d8817f0d5902e64d080b908ce1f0c4d840b9932609d446c89a100da07ac4be86290b6a01ec024837b1a0102ae4db89b507d2264c18a845b11b201ac05589a1083223644da86ed04f626ba055c8d900d626d44c986ed10e61e7c41087990f161e743b2831503b621d443c852710de1984463822b12be0d342d485a50bfe259c0fc89af01a202e405d84eb006602ac38b8235051e1c044c3837b02ad116e1f489930dda21cc3cf8821084a26848188421135d10ce180917f12f910be1398992885b11ac31a43ef8dca0fbc41c85090c8a212c36290fa87df1b9440f884924dd0fae06a89b70b36443c2f8806b135e10644d0853f00f6197a1f4c2711f9e2364190826712fa1c344af43e784e223621d9c46b0a461ba48b584d712fa425c4dc85eb24ca25b21d5c3950d590e9621189a0820b149431b810500d60c6c06a802100f6166c29f8cf507331554197410580d6041406a802100f6166c31b853f0a4a03542cd824918f2091c66980831a0a32bc0108fcf0aaa13dc1c591e506563a2c2a18eb9192a1df4671410581aa008403d859b0c6e14fc29286870af20414035827704920df46578c791a0a00c47459005192a))) (q (q (ReplayFast.packedGroup 6 0x31c04b86f903ca47f421284470cba0bac13891770536016421086c3003e43cc7518637004203ac07780d50156331486384dd0186031403881df07ba22a42e68d16818727d457a8abd15ee2bfc57c80c30571016604b86f9004209a407581e5084a108402c83b70495007e0b2847f07ea104420981cf0032007c24c42b3960626a458689fb112a2c4a0c1c27513ea2af457d858500e5025e138832f05360cb4010826901d6109421080ef091a092c24e8f77012e202c162887f0a9a29bc2228449207e1b2c24281830566135a0c1c0f104ea14fc1e580c507ee17840ef803103060f9c2948cd0879703c413a853f07960f9c787863106be482429284de812f1084075827104d20084197824b1eee1274246829b065a025c163854d14de134226bc0f104ea1dcc8d18e1723aa47fc23944d1884a03c413a853f01d603bc06a84470886116c80088bd0d961214268804f0cf60acc1e544d187920f2c1128d9a893b12340778271084a03ac197829b04ea14fc010842101aa092c7bb87130c62385c3248a6f093a1114224903f248a1b2c1af8e5b090a137c29483ca893b03ac2108271084a0084197824b04ea14fc14d80d51eee1c4c2468649012e111c420448d84e203ac8a5832e88f7076c44b445b888e40fa04bc42504e203bc0108097065d10f62b58380883b06647e743f9a286111423d43bb89d607da1d7c2e307120e2c4c7415782ae459a1ccce531cca0ffc6a941c9a242072426142e783323e0216ec2dd05ce105415f8c7e85cf0af41608cb285bb071c7a482c3194506460c881cc83db13ac20e41c587b222ba0c6c5830dd216a2007c00f087e33ba072c31d075d029e2998fdc813b223441290e480eb10ac7f54051a2f6403201cc0a509ad008601c85bd004201d401085bd0de619447408cbe8043029c37c86370072008403d85bd09ee1f548a491e507f246bc745839b0ca215445d1862708b6004400a809d0a2227ac6418323087e0efc1338051031a274a028c01500f60b741fb805106c6003c69340a7814e111c01c8c830731029e01c8555014e0cbc37f832b0b7a008401c82fd09ee1f541fc922924e6441c32b91af08521b4c37a82e7002200542888417038a123421e82af0a7e01ec88c83631a4e003c63c40a780421932041c2e3131d008601080398b0213dc13a839b00223a2c01c827123c21f54210826903ca47f428a853f065a195c0d1820f077632ec841886301e100e613a84f7095a232413a85810d9a12b48f2854309ee0e6c008827123c21f541348657041e111c26891770abe112421f81e5048e035407282d31d722944198803880a3077c24e861f03da014201cc02b1cf6220426e8cbb01063f8401c876f1ece1d3438d8757014e05f436e451d846a03420a3c467028d0b867da878303d50a5e1c4829683c3078417081991fcd146e0638bba8a1b004400c82070f1d13be13389fe81db054c33680ec86ef13ac6fe425189ee16041bb84f701de1604063839b00220bf413482510b0209d464d8135061e083c8eb80f1146e195a128c24909ee03bc2c08e8b018e0e6c008826904ea094432b8343841e326a128c2fd068615d4736906f1c4209421f8c4ef07e1142e24b88928a13183c0d444ff998e12aa236c1d5014a11b227ecfcf033f07840b086710332067a279c11f24d913c6087926c89d3031c03c41a7a0be069c82a42a390a219e4024858d05451386314860b063e43d226fc8b91629135e24b883b06be291226ac843065a010a266cc530e89130616d91b505b62aec57941998332320c86b446f9cae089469043cd84ce2752176c06d0c5a0bb41e642e5862a11ba131c2e504c512e63408cb6896f0d8429540b988ce02e225ac6e916a5070e0e186a089671894332449f862a198211ec2fd0c750646340823c829f1bb40a740f580760642040c08101e9127601e85f8893705bc3bd449992fe1b4204cc1c50131120614d859481fb167c07e446f83b617fa131c263146911767bf8a508517124c14543f785b2359a0efc1df12490ad617e82b483e707cc53443af8bee0b4a001c0031b0d0e06846904886eb125c2b5908d20d90d8e038923083a317a4372851d03a203f2142c2fb08b902ee0af828510a5019e03380bb21dd074630a865c831301ac13d402784ea009c211807a804f031c211841f1936009c1cd84cb09c2133427c827304d6083c00c83f703a209d42cd8189002e176c8ef8ced19ea328467b8ceb19f23e8c28081e91182205c6778761088a1ff40424027818e108c64d841f04ea166c0c480170022004c013803f04e609ac10784d307ee176c8ef8ced010a328467b85450e5a0af482541d183124a0c13a91f12132326a0c4c0c704de0f6c0c48663088e01340758bbb1fba0c0c8258c8304ee3adc8e281d08313031c5dd80c722fe198c225844721e2320c0c442f3803a475a16ec29b077e3652137c0c70cc6111c22591010c1643cc8bf8e8103130624055401789ee031c2c08f871d160d8c87980ab002e198c8bf8bbb088e3a040c4c4df04a1005e1b186f909ee16041cd80111f0e031c301801704e20dd47408c830bb61974179843f05ba315c01c82d8802f0bec1b186f909ee1604879839b002e005400880c70ac616f4123865122ea485c7d4865d013a0c9426c857518ae035413486c3031210f4198826f157a) (ReplayFast.packedGroup 6 0x46c460387a10e4e010c0b8826b01e206cc0c18077014a176a041c19d00b2020c0d389388107020c20f820321e606b61be900b0359020e0ee819d06fa075c80589ab083e020c0d685b50e4a01243cf8aa706a20dfa0ebc19d034f1bdc934419d86fa18a480586330d9a016420f81a7035a010c77191b1180e1e8439381b308d206720d9c469126506b602c8939162a3fdc8758b04834f1b4c2de81ac833b2c0457b80e71349020e4d58afd01ce2c1203bc22101b901d6063855280972bec0258083158a01dc58680751352124c588819d1626402c36b87a10e4e1d1c0aa8059126e440c05283512026427c55281bb14ba27ea0cec083158a09a403ac26f00962c440418ac503b6402c60387a10f2e1c9c3ce873704062c4c2578077161a069c5848ee30d9a01ac4ee80db036206cc04f8145021e2bec0ce849100ea117a0d3c1db180e1e7439b806b0f89020e02580770105012e03b8b0d21e626a413a848f095a2bec58980fb158a09c402580a5126d03ee0eb8201034e0d7c1ff80fa84eb43cc6418ac5015a09a458940ad8c0a02b40108d4c815b031c181407785fa128403b8b130cee1bcc0568e0123fa181401081bb0cc6389c25983f0815b46ec56280771626080c4d4867700aa2c24588876b0a12293a03bc0551612128403b90f3015a13f456240ad962211a43718129063213c4056407780ee09a456240778942079c8fe807684df016449b407780ee26a2134c9a903b61b9c343837d24120e143d08059126e142c57d425180b210a20d1c02100b2160453640c1824e187404385d505bd00368f08ca31c8200347238021028638aa006ce4123c2328c00683c9018e0012006c0c1088e0034060844b09f23e1c0d18d4e8183031c72482511c861a4c1348e41001a11342b186b51c7e17348f08ca3000a21742728b151052198c3d39279043e38f46ff851907f20302128c44904a109a672091e119461114048400d87b20f041e78e3d04d2390c00285631c824784128844b088a392435a8e3f0d2600342288e7b0a2e2c92134c0050a0239048f08ca3088e3924224843f038e263471f42519c8247840488ca28347027c72181a3067e0fa2002c25123c20014722425184a2071a131c1991d7509468f08d05027e3c2a0bfc5810c9903a622481c6812304fc0e34005a096008478a84eb1a0a00b473d844b088a11247858f171e0e145c78786b50d2602440028d6d080203a41e780c081d33bf42288b2481233c5c0108f150d263c1c2e684eb053617d44188761077500160cc803f00423c5417e82451d1a0014780809102fe21ac07a80e8839f05f44e641838dd6191c13d80bd13ed05ce0ee8ea481e73e740c1875d098e0f92073c0a512ed01de04180f300ed020e0f3808320262c4a041cb0d0dfe020c77189a881072c44138893703aa020c3a48a4f24ca099c54189fb06e2049c0fd90e1017a039a079c271126e029457d40d983861b840e7408383ce1bfc0a8815302aa2a94586868300ee3f3c0b982630a7e409c73d407783ce1bfc04180d902a2054c552868302ee3f3c1228263018e01da041c1e70dfe3f3c1338021106e2c4c1b08359149e2a941918177204e498c29f82450106137206cc271126e075402a8b09025203cc13389fa80973f3c17d8155092e09c449b804b149e0d8403580d8809709c449b926504ce2a0c4fd81270095091e49d891711f2235a111d02104d627b2110c0bd017e27da0f6c1910b02031c010822105a207b427b8da30aea0c3c18182db202606f40f38fd31ea60214189863d027e33d20c8c5bd0042088c8f2822105a2031c25e84bb095e3ebc0c842238b021f540108221018e479464182d1034606460c883d08443160411082fd00420b342d785bb0aee15cc2c54221844217f4351844300b20bf422384f7245210a400990130b1e06ec0df8489252a294c20b422180b213dc0109273048e479421484d91d020b3430981651ca107b60f68021042907b622581ec842b0a8414e8085057a0a9c70c41ed80423a4a0f2c8ff086628ea0efc4ed06ed039e3c280e683071a540f640e981d225747ad89b2826b0bec3318e2081df42e451c40eba3222bca06ac29b1a7231e468e83dd195d031601082d4812f0ffc68d405f822602aa02cc05904e2017c04b8dc723be45fc02c842504e2371c13a80c4812f031c04b40c582ca14fa04bc05901de0c3c02f80d500b209a407581e5084a09c421080ef04ea025c4218597210644e412880c51d36088c45182150442404c69c8a1d07be15ac1cf82551425025e02c86f9012d017e09a80ef00b2035406384250842060c1e483c500be3b5a0c1ccf5078633ac02fc05f193504d602c804281ab0164134842504e209d406a818304de385a06ac275084a035429f80d500b209a40f2842504e2108407782752016010c09a901303be2b1c5888b0508f62c520efc469160227e45608b090b1229da0b2c0c722fd035637c8059018e025e22d866280b3079404b91fd00b2030e063844700f101660f2809723fa10fc0f2809723fa123c37c8637004209a4075842504e2108407782751d4643cc36180c7003e016422391770cba0a6c17580c301aa0acc0ef856b218e2b240ed81651359077e0778cc482cb1d2c2b58b0713fe114c58740d583be0fdc65d80c5115217341e3804f07fe0f0c78c40c384d2)) (q (ReplayFast.packedGroup 6 0xe1602c890286f30bf41bc437f80b248021bbc05911590be617e82f886ab01644bd416780b2059a0b4c2fd02d1023602c808c86a301647cd433f85fa35a2194c0591d750c4e02c9078861b01642ed430380b23fda098c05902610bae02c849a85bf0bf48d542d180b221aa161c059234d0ae602c915e85670bf42c742ab85fa3d6a13bc05904ed0a9e02c890a8547016447d42a180b223f2012c2fd00490a7602c891485170164478428180b2233a13ac05911cd09c602c88f684df0164475426980b223b2131c0591245098602c891e84ab016449d424f80b224ba123c05911d108fe02c895084470164494422180b224f210ec059121d086e02c894484330164480420d80b2241a100c059127d07a602c88ee83af016447a41c980b223fa0e0c05911a106ce02c8958835b016446a41a780b223820cfc05912a9067602c88f2830701644a1417380b224aa0aec0591231055e02c892082830164496412d80b2251a08ac059120903ee02c892681ef12a40cf40f5913615c2077cc7d027e3602074cd51027e3192051c05b000a0894006409ba2ce0c340ab40999c76089477a40899abe100476d405b8082341c01084f70b0233a474581408083016c63680411a061004063800509c60eac2258d011a1218f4349844519fe17343a888851056332c4088f791cf633f412b84cc8083111c684804101d1021e12b82ea8083328c06382c30081016e04380c7194639ec020829b00f6071c161805b1a1101ee02c807a810f086c674407b8332469202dc03d05360164223844b038e02d41558cd70bba0e84171878703822fca020c00500b2328c8258e7b09ce0084683804100f6016c12682571996340404380330002071c3b682c505962064684863d0391021e0108d071f8e31b42a3800509ce07dc3ab875f1ece1cbc1188833001601fc67e927104c605bc08a81c680b7008468380051946139c02c82eb00b631b480f875b1022234c67e80770b8a16d436880210136092a03bc02101b2092a02dd15905d6008402c808704ee48041c4838b063a070c106820b0a2626cc26584d308c2141c680877300b602640cc8076810f4564051842300920f8a03dc0412096008468380051946086473d9053010e456403d89db0112012c051c5e11a01022602c89070832296c3ba8a6080f739ec651800520a6412c0108041010e0bac02c827300f62744472841f086501ee65182730b6a171436880210432139c829808900f6341c6518c6d049600c42f38cfd0137026c8944089817a02240ec80de811302f438f84db1f6a093c810822d147a092c20d804d147214a416d40879a0e093412b8ccb1f8e09ac02c890704ce036c0b98a428083412c0108d07000a328c10c84e71cf6414c02c859b0a4e16742cf851f0a4a03bc665857d0082093412f808905b603ec04380f51d0a03dc67e838f014633ea043c0211a0e167c2ce84e716ae021c33489cb1a1237e42e580fd114a03da07dc0590e3e1e6406d84b104ce23ea07ac5d30ba2335c4658cfe8113412c00290531cf6328c27382190b36149c0108d070b3a167c28f85250082093402c80ef0afa31b46658089063e3d5c67d838f01ea03de2a381e90eaa1d4c3ab877100020eea07ac0f701ea335a07bc31f19960b1416381c71a1221642e68cfd19fe21ac7c9912f21a503d62e7860b1a11022612680590042341c2cd80ef0afa31b46658b5704ce0cb416b82e319ae022407a85d50ba6021a07ace8519fa098c0e3803301ee2002044c0590e3e1e6406d84b11255010602c80211a0e328c077857d18da332c2a381e922b2087467d8389075e0e2c0e18cd70112480418e820b2086010433480f50eae0eec01981c70332141a07ac38f0f4e1d541d483a70ba604b43bb89e481130e3c0f482db0642082c4d99043008203d433481c7006603dc0fb87570f4e1c041d483a7011204b412a89ce81df095c06c82eb04ee0b6c1c486fb064226cc28986e081b3095c1758277063a0e241c582610a260362041c4ad0b7a08fc35a407b809a0cba03bcd071a060ca41fd8cfc809309cc02c8049083e2afc48f806b017e076406f871f1f6a01ec39087410fd21f0455e86fd0b6a01dc564826b13da428c2e08ac3045a057454b844111b6264203bc203132201dc07783a5051619dc561407b80b2012448f841f157e02fc0ec806b01be1c7c7da807b0b86326c0fc822280ef1bf42de860f11c63814561901b20fe2a5a024c37d00b222848d8807705f6107c0248083030603ec392879f06fe301c685831f035903ee02c80fb0d763d644d140fb80d642fa041c049083e0df402c88a1236201dc17d80fb0c520c7c0ce81a706fe1e84393806b217e020a0d3c5bd05461c1a0cec37d00b246c42de86bb134625ac7ac87250f3e0dfc15186ce81f716f403b837d23160cba024c41f06fa016445091b100ee0bec2de88d7125e24c407d80491272301c3d087c9106e24d485183ea80930bec1be8629063e23f41ad837f0f421d1c2da83a5009219dc48b893509260d5207dc92f11ae1bf416b893b20be125c3d080fb0e8e24d40ce8629063e23f41aa89170b6a3a420cec93511ae24ec82f879d0fb60df419789390536222c250893308aa10ac14090f9048d060e02c85db02e32bd48758afe80ef228403b40839eb22bd203bc41f01060df431b900b00b2) (ReplayFast.packedGroup 6 0x33dc2c092290492005c635801b016233b41fe800f19e502c60bf8e6d036d00262e685010786114421887cf1ed21ea400484c88063328408d80c719ea33e408880850ffa1d7440c8163016231ac018805b0d2a03cc29284c2822333e40588c6b0ac6112467991eb080204440d140b1a03a010c67a886100b6046c67c86630c7a0afc16d82d5022e0ca46768449016233ca08dc05b088e112c67980850886060401982bd19de27141dd400f888e003a088c2bf00b503b6042813f0085036e225830881af112418440c99fca09ba060cd1918ea0ffc6984097812e31dc63883fb18f5025e0d580971311000e027800307ce0ff479840b9817203040f68157017203245668ad31882036a060c0c9159a055c06090f315a631044508ad08183062c055815701ae2b2c03581d91eb202e456a815701ae2b2c05f80c9159a04a403581d9116a1c8c38f87270e6e1e143e088251ebe1f140c7811115a601d421184e115a211c41048a790b064114872851f0a420dc431080c1217615140768c1081af106405cc15701922b3455e80b915a2149c233902500d6031c69740cb8a3a05ec02d40b9957a055c0648acd0172061a064c14515a2032456991df0195032608d902502ae2af403780d7019202b402d817b0f6a3ada0a2c11b204a055c55e806f01ae03240a29083015a107c2cb831f1d6e016a0a2c15702362af45698145030f107c56541458a5211ac05f82ec823703247ca842b21060e7420c8acb01ae02ac0ab8055032a2b3c56a84770fda1f1c66680db88462b4206bd0f301ad032e065815681af2b4c0ab88a115a2477c065c5f1047a2af420c8aca819329e40ab80550352371c0ec81270196032408d80df13de036c38f82830f162b5456780ab01ae08b411a83391531036e0ab8a790352371c0ec812701be27bc0a280db0e86055c53c8055159e06a40ec80cb15aa3d645658419157a39c456990f3015612dc03a81598c1613a206dca790352371c08d80cb0192036c14180aa81b7371c0ab8a79024e1cdc7af81a903b2036c0be8f5915961064812805a828b09ac56840df817a037c090c7230e3e1e147da81ea8237027c0658ad50352015456780db0e461c8439388390e82209408d821100e9046e02a81a902ae076404f80db0e3e29e46e380cb0192049c567837102362b2c05f80cf02aa05640558a9903c612bc85e411b82ae29e40d4809f01b61c8c39b8419157a213c569860b203a01e206dc0db02ad035e0aa8a7906e2055c3f480cf20aa02fc1ef91bf1595032656a812702ae076402a8371021e051439987350e723ed43c187410e4a07ac4f780c904da027c03a80d7023e06c40558405030d032e0ca8abd015a2b4c23584d48193055c0ec810f028a1ccc3f48055159e2b541368075023e048408d80ab080a03240aa888908ee41540678a9908560f7c05f885b01962b2a136c73b107a1ce441087350e8201545678211896e02ac45090f315a20e34569413b843e211a017c13b022600bc067420982ae2b442f8820915a602b423842098412055c0d4920f15a1082675e81890305062e8ad890d050901d6151818b12d20754136840900ea290c51d8211014a08241058a46831743cc136840900ea0b6c108829104da01d452182a31dc61b2c82e900d07be062c3ee9044852309b4204807509520842136ca3d04da106451c80751486149c1518a3900da28ec03a8a43054602b4523856b068a43cc4b4426d9c4228f420c82db00ea290c1518a39047b148c374846b047a209c41f922120d508f6394873d04d9062e215843508aa28fa03ac2a303b2108c51c806d083e16d42e18a3d147602e47ac8a3f0e3e1c843f48741047a02b403c8075148e272c4508969014a421c24b818b0d0628aa11ec2a3084628e403681d9083e28f47ac871f0fd21c8c39b80b9147e28ec2da86fd05b6213c50f86330da222843348969047a0154520423d892641f2108ca3b0546290c5208a3d12b61f0440d82111296291a108c2a31482290c51d8a3d12b61f2c394820301ce25a20a4c0bf0291082e05f8be68413082405682da84130a8c02a8a3f1882290a073c1d501cd07d62b18482838706f40e141ed8b0208f20e9d1e11a79073614d801a836f13dc2de8be881030764547402f805e02020c7c1d3031d06a60358156834713ac80f81b7209d04d600d82492379042615a81cc8037160400d864d03d9006e09a801b052a46542f185bd0352441a00dc1a30212006c09a85bd052208441058a5d0cad07c60f383e4826b16042de83ab026a079c0f8820909ee46bc25f81f483e30f8c1d5802122fe07c416f867303510b7e1d5813503ce16f410482de83e3177486581f109a60b7a09ac02107c645fc09a85dd2026432a1f2c0210dfe3eba09ac64d004240941f1917f0b7a04d40d28363223233d21d5c02107550f8e010816511650826104827685270f6c8b0429185220a4c00d914e87bb01ac12a438d862214941c686c521150f4638289ea85fb08946494077809e3cfa02cc05900ed036602c80d883cb01640f2410d85fa04321e5c05924e10d8e02c8362814f0bf405343c785fa10ba065c2fd0195034e02c80d2862f016418b41ff80b207fa1e2c2fd24210ede02c86a68757016453643a785fa29ca059c2fd01650e9602c91b08743016422c439f80b2141a1c7c2fd1f95)))) (q (q (q (ReplayFast.packedGroup 6 0x26cc064410b85f6042c0c581271ebe099c39982e101fd042e01082fb0216051c2938d3904ce149c0ec8151151a25c44f04151824e1c347af8a0913aa1ce434a87671a7608ac7a882a519c5051e0188a8114920d5c093836115463d7c055824104ce1ccc116909d13e9042e64a852715021c342a040ed8642059206dc1c71bd243446e0408198c632341ff8c968087020430786051c42020430290970c1e0cbc0218063001e036c040408381da005a040cd4d0af2160401085c9003501f60b981a900fa2a7c5698083133a11b457986770a12020c4ce807d1d6201d454f817315a602940ea808106de01545728129022606143a1873f0e6e033c05f8add08322b1c0368146810701f40d4820301d613cc00d84c102c2129421c81e3034249b485582e7007602bc0cb872b1da2020c7a9408180fa2a7c0a9899d035e06c40b9805515ca042c56e8419158e119c936810f0101042e0d4807d153e054c4ce820315e61b9407584a502a205cc2c18ee30d96122c1ef90b3208901f60d4807d15e62b4c0b5868302e6405c4f98585017a226440d8fb504a608b41a5407d82d61a0c03e86f3094645bc8538fed1fd215d42bc85e502163ddc35882b30c1e0e9a0e9c6990d2e074a128c46304a108e6018852905bd08a611c87d881a309341114031806229ec6a5803184aa012c0188ac900461e643c587a10e4e1e743b282ed03b20f747ac8b0705d62c541968c4104522c2c0fc909304461474068843b161e2aa4116827906750bae0188ac907ba1be412a804b12ce2bfc0528ee3135900c6176825500960bac17683dd204a008412a804b162a00c40928c410a4a2c2c69c8aff04ce013c4ff840f0e1a420c54242eda04a0f7400742eb86422a1438684ee85070c64234812912ae11542a58ea680630a0c58a4013802600c202cc01300b1036600980d88097004c02542df8026137a0a7c013029d0b6600987308557004c18b42a980260e82151c01306fd0a5600983768523004c3244289802618c2142c0130c550a0e009835084ef004c8d4427380264462136c013230909ae009913884a3004c945424380261ffa113c0130b31088e00982768443004c4ba4213802628ca108c013156d083600989f08413004c530420180262b6a0ffc013141507ce0098a1083db004c11141eb802608320f2c013133506ae0098a668353004c57741a380262a720cfc01315d106760098a16832b004c0cf418f802606720c1c0130305062e0098a8a830f004c538417180262cea0b4c01312c5052e00989e2827f004c549413780262b8a095c01313910446009825081ff004c50240f18026296a077c01315e103a60098b2a81af004c50c40d580262d02060c01314d5025e0098a14806b0cc47c94015849212b40568d4d2316429c0608015006a00ec33380968183353425690a72316080c0568be517c603fc33383a3012f45a406384ad2316080c05682151c42003c0428385094e0604825408385560bc203bc2a51155013600c8207048501266628695004f12ac43d84fe8027004c024860b0092170c009826b004e478404b912f01060302024c013004e01342de827304d60cb437e80490c661534849824b231616d42d6404980ee1bf4771802704e60cb48f0826b012e170c02680d522b2108c078804903fe029416c40d5a3c2025c060c0770b86061c02685bd0316331426e843f0892111c02783ff08de356473f83bd051102c68de844705a5025e07480130b86009c17d85bd083e108c04b8323017209ac8ee80b102e2093a058c013004e0c8c05c831f00ee170c233860b07a6280c5448b1705fe080204bc4230026409407480d5083e009c17d85bd04e602e4088827b23164a5a009c27304d6009c192832f0dee004c2e19175030e110c33f8423004e0c9403b832f0dee170c8ba860508863e542f491e1088e012404b80b908ce305452b8b25163e02ac37382ea812f111c03b85c3030e01342de80970161004e0138325065e1bdc2e191750c0a061c02685bd049628b4121801300320304221844703e60f1c0b48fd48183009c19786f70b860c947ef917480ef035c2e185bd030e01dc077812b204a0302095c0d70b8616f40c3807701de0f6c060c225018103be02685bd0425035e09b80e901de0a6c8f0818701ad03be074827302de03bc09580ad1d6d04ae13582730172009c17d8eab0f3a107c39b814b03c903562e18187009a16f406a821b0a52093a088caf50442247458d40ef84e6009c0c391e1065e0a6c06b80e988460c3206bc04d0b7a166c6988c751a3232ac2a2840a811304fc07480ef18e604ac3fe4027804e47840c3818f0112010c06b800e811316f4026811101123bba0c7c18f044e16f40c380c7009e01dc0268003031e112409f8df4831f01340c391e10b7a031c451804d0b7a046c65840c1809a16f4060406380c6005a0c3c41f030d062e02685bd08f9061e0268f771d59058e154805a809b478402640e58bb20392026c5c30099055e1e8826481071bdc18f9042809b2284211815704d609cc1e586b3007a020c1cd804d09960cb4197820f233a028c48d8cba800b016c112800482af170c135841f08463e1c26583550d660d0a0a2c06b054d025e1e48096823731941ff8ca68223123c0448d5f07fa3b7a058c4472202000a018d01704ed005e8f0800f8062) (ReplayFast.packedGroup 6 0x4034878807d00860154279809b01de05046208ae68137388419780170b02026c2b5806b03d9026e01185eb1c420cbc2218ef6812b19ac0a44047808e252a044c8bb044502061c5829680eb182c011406d859e3a4c0114069856e071a032c2c70f0d017e16682150045014e02e838b0712014c072802280bb069416a802280a312bc0f04047911a209201cc88f03c612bc05990fd07620ed4088402f819a0f1408e402981ce3e148174023805e006c014802300ea002416d808903b200e41048419009611ac03691e1008e111c44840478046320c03a4039805e03c4014802300ea1bfc0448ee31906088425080a5018221f43f6872512ed00be01780390112008c03a841914aa00242f882da807300e4017802300ea10640148089084e011c13389d6808f022401c80a5005207541054039805e008c03a8c8309421bfc77184190b02002416d80290dc60224055896f12e615ac2c1869b0cd6256c2d0863d0f8e18e462880a8805f008c03a91bb0086006c014802300ea002416d80890a4a049401782d9149229342488f43095e25ac1339040805f022401180750012049416d8525003600a4037902500ba34e42b583cc8053008c03a86ff1dc6010c4bc808903aa008c03a800905b6010c0c3826713be02f425a88250e4e03740528a5e8047008c6898038804700e4014808900a20b6c01180ab1226011a011c7a10e4e017c040805122fa0b6c3cf88210f921e743ed8799011200e4014802303ba0db41be81b9113a227c04a8a55055202fc1f6929d199a063403480650ad21594050839d0a0200bc1418a571e4a0e5c21b81230395025620c802280bf010c014808912f2017c52f408180a20b6c3d0872706fa010c014808900723adc489804706be017e0a290be808f00a4023802280a31e84393837d008600a401c86ed0112008c0288eb7069a01ac05f90bf008d01463d08727011200a4011804300be25e452f80e700a1017e011879f104200e4014805f0156252c023405f8df218dc3cd882d0f421e5c3cc80390dda02241b681b9113a227c02f8a590cd6125420690c508ee3ba40e885cd0be611cc147882880bf00e404481b9004607741b680550832295c52a8129017e4a740408175019d014620c8a64808f10644b7403980520224021818704420d7c82f87a10a1603c2014c0230832010c01480d314c900a604a8029041229542b5809a8053025416d86e700be05bc01183c1011207741b680bf00720fb494e91cd0ad61e843cc879f0e4e1f244108f5920b633340c68029008e09f428087170f4e0ea430c80fd12ad00e6078805f0dce02240ee837d012a0b6c14283830f421e5c3ce87db0072084c22b80c1094a3b8c02a86cb00a206aa04ac6e700be0224878848f014e0252040c08903ba0df41c080810ad6456a04ac08903ba082421e8a5480bf078c011837d0112010c065820914ca1bb41a98a3114aa057c2b5809b0df2017c04a89d7238a08d442986d5064a289c05b834c8137022410481dd06fa0b6c04d85250b55032e02180cb01a7297c02181870112244c27a82db05f60c040b28a2881971b9c04480a7817e0d3204ac15f2122029c8e2910d21a612cc113922f077e034c22e408181121b9c0c4403983c63b8c25786cb0129008e04481dd0086008c0c3804b01e21b9c0408315069a06c401c90f304410206044891d05b5008e044804303ba008c16d827322fa16ac48e82d88047022402180db00461e7c410836312ce020405290f301be25e2040d02506c6022406d80230f421c9c3cc8fb50f3e208404086f906fa27541548a49093e07e477180ca81bf02240dc856b216a25aa06dc2fb06fa059418240898112002403a81db03d6010c15390f303820c4c1ba81c8812b3a747f3408981123f3c01082db03d6010c1538525012a0a8406381c90ad611ac79f4095811207240f58043054e15ac2d288251906128408a8419111a0862044c2b900ea0b6c0f58e25085a0a840ed8043054e07ac20c8219112e0722043c61b060e149432540818b0a1e9409d87ea80bf0934004822280bb010c00d824d05b60174111902706c604941398d3880bb213416c400980123f3a01bcf511a1e0c9a004c1e70a6a47f437f805d0832007c879800906420c8c0108043018e0f6c22383951a1e1fbc19f84b902b605b473d40098012031c02e832103ce1bfc1e785df21e60322004c05d1906106419083230042079c37f80c721e614d42238449087e0e5400f87ef228a343c897833f0c46150c2b0808707b6028c1e783db0086017c004803714fd0026021808105260ee41c980f9011232946598689001242546584089997633141de802681030e140a2817d01121ef202fc02b04b6105404083b303be0e140a283590d2a00dc06d405d83ce0444063853523fa43cc076844701864514064805d012a079c07691fd088e1124063811100be0c8c01080432336042c06f804f06c614bc1e480310ad6012a085d0251989037e0f38111204a017c8fe80c700b614d4879802101da1124223843f018645140fa80c900ba02541dc8081023603e4402808918e90176010846500b903263598be502720e7a02fc30d204a0c8c17d80ed03ce010c063805b019243cc055805f02f2099c0e48a2313aa049c06f40c9821604b40e4821d0306093c1ab83610a4e0574055815f04ce)) (q (ReplayFast.packedGroup 6 0x18dc01b804a812b00bc02086370a4a025c81281250036025469c4097805e010411186ff1dc614940118311012e0a042f8841912c1025e01185eb06c20fbc04ac56b00f9010602180d704e218dc2f88a0f083200dc4ff402f8086088c7e7831d005e035c13889e70be239c45078419006100be1118fcf063a028c04a80210c6e025c0529025024a34e40178040814b088c641807d091e15ac2d288250f7e100c20383df013e031c1494097808602740c7816902961a3c1b88f83024e07cc025841900aa07fc04b847501fd025611180430c6e14a404a8525031e035c0b4814b06e2049c64180ff0942106404b847503fd028e42f8222813b1ba437180d6813736746d58217192902564fe85250095023e035818e80fb088c0048a0701fe09bc2f8831b1402106411e89f480f32ad445b4075806215ac186407382860c22024c0491cf501be292830280cf09141e280e3066a1432028c44b00d9011e136819f03ca1254077403984ae326a01bc071008e3f3c0238267078240940238051024a008469c80370072019c021806f036615ac10d406f878240940238051024a008401b831d0072019c0218d3900de286c2b58a0680df0764902870d0dca2a52033c19503b2099c7e79265033a0bec09f812703f60484661908f013e0162028c047007200dc29382671f9e06740ca926505f602f409f8127024218b2023c039006e0f0481280430446000c18a800f065a011c293823900b60d7c1a9812b01760842023c3c1204a00e40018315001e0cb416b80370042076c021814f0446093414d812510da34e465781f900ce014406a80470365019e18a81db070e1e7439b814d047e011c0b84051804234e421d82c700b61a5469d404783b60c54436807300ce259c282901f0ec6081201cc52907824094092865e806f0f04812812500e200dc294865e806f01c41e090251c42003c197805b0086006c0118125006e035411c81b304ce286c05e8a630e461c7c3b28fb504563f3415f82bd054a08b469d8c9519c6092c384841d020100de1e0902500b60cbc011836106ae00dc293829100a2084201bc3c1003640940928d39005f1a5434c8d3b088e34d2014c3b31c45007e11a82428033000c1858023023e0bec42180190446007c434802f045201743088bf8803f088c08f80190b02007c177805e803f081c17a8287078a22ea00cc12f02660f1487140038032000c038806b04c100660018029024a007c1448019008602e401b8449088e185c0118039006215ac0628d388073000c0148125003e0a2401b8449088e185c0118d2f0032010c0628038806f000c00c801f0052049414480b91a6a00dc6978043008e1014235807c808f010c09a80399a7211ac0754037808609840188ac70ad6041469c40298006006400f8029006e078c0de86f9008602e425e80c7090e00e40108bbb003500e601c8031132215ac24b86bd1a6100e62938d2f1a7215ac2338ae6806f00a437c801f0032000c02191fd018e111c05c80c30cc645d4010843f1dc6032401b85271a5e325469c8d3b195e0ef4693403784c200c44c8856b1f3100a6063802903c606ec37c801f0032000c02184bd007219342258663225e01e401b80a3069211e42938d2f1a6a119c0e98ae680731be42259174805311248fe401f8006409200cc019003e067c02a8137094202e40f68003009601bc02180ef21e640940f284670369007e0f68003009601bc02180ef204a076400c90f303ca12540aa801f08ce04dc87981e502aa010c077849503da02e40528fef06c20564011401fa1e6079402180ef03da02e40528c751fde09241b08075112100660f68003204a012c03781a9024a0a2432f40038172106400c80030136010c00f81ed0402067c0ec826b00d6005c196832f07c203bc0f68f5906f61c7c10687e90176115c0d1401f8006026c021801f014e010c04d8003003e15ac70688250052098c44680fa8053010c04d8003003e2604021809b0006007c374852500320eb474d806b0d1e005c56b90d70071007e57980eb15d62b74372809c8033000c04d8043080a106400f801900522bcc5758173012a2b72014c0290ad6383441287970f7e011c0528406808f098c43e80fa803f07b40f280ef0402067c43e87ed0e4a039a001d0f300062f94021809b080a007c1e58447018e182c2fd83db0146008c14c8cc1226e120200fd0f300061acc37c83cb0116023c11183d9225e198c68781568007160437c809b00060e542238223083212f41ec801f016500660f2899f132a011c4cc40038b02088c8fe81bf083243cc37c809b07b60f641ca859100061d141fa83f304ca006451240038446010c2028003016617a4305844b0152008c1cc811305f902ce2c8833f225e41ea054c1e5133e265434d89988137015404d40a781de05042f88ade805300a40a04003818e000a014c02915bd026e04d80a703ca010c07781ed0942106410080e70e421d0422081a3209a3ddc0bb40a781360e9402180a70282267c573806b025242fc38f87250f821284054841915bd02a60a080bf208a0f7c8268aa106de054c07040a781360e9411180a70152106413140a9835a125c2b586e50b06169c40e882d175e405c14e40a78ad61b9403580a7165210644ca40a7814a11b41058419202e2a6a050cdc305a9026e25288db0d96) (ReplayFast.packedGroup 6 0xb1c73d80070c22438c1c7832c8023000401180d91976007406c802700920b4c12284dd1cf6099c1c4838b06460c7419e819b0022159c89886af00a6024c8154011800a006c0088c7f0c7a073a00ec0050046000406c8049048a137473d8cc5044608d400e82030d6a05ec1ff82bb1ab100761118259046e08d401180d9004e0b4c12284dd1cf632ec00e90e3004a0c7c7c9801b000a31fc7fa8ca8804b0b4c01b832d00620a1c1cb804d004900760028003000e059c00f831f195e3fd47c983408017059c09889670485001e002816704ee32ba000c0011d0200140008023088e00341638223049a001c6588c9f18fe327465683330a8e08bc34c818106cd001e002822309f2092c223803d001a0b1c307860b016a110c300801d052a011419682b505d2059c057810c80030014011800d000e001401182d3196232bc6558c7f1966327431e86950a8e0dcc261851f105220bc4188f670f021cbc3ca8ca900020934111837d063a00d41b240018a8e00bc118822f0002099c00588070005001e1698007049a088c1d78cbb00371d34008c0050f11001e002802f04ce092c01e800d0086001c00890f301421d3465d4011800a1de2003cbe302ce45cc11d912f06590016002802100590016008844b000a001c02f4011800a001c03640058022008c17d8007018e00140158323063e0a8c05680030036091401e860b05a6343c0cc8be500663d5c4c14033807a1acc1e582b51f8a090c098816722a601e200dc011003500ae011800723c2006c122803d005600cc0cc80af25420b4c22180b517123f7c086804d879e0182019c0c723c22204662803d000a001c35982d1056a00cc2248015190605ec13b804e80670f2c03f82d123c2031c662854709d60014011800705a6021c22380330efa312c66080f507f6013c1128cda8057006c01e8245006e031c0028023000e0134359802b056a3e1c2658015041e099c23c404d807a09140038199040602bc6dc92a105a6110c5c4810d008a099c1c5831d01ee0a32022d1db044500ae01e80c7000a008c00386b307960b4415a808b00560b4c2248015072a11141e783791906059c03e402b87961acc17d84f90c1e111c30082f3079e3f146418003048609dc098854900f1006e125802301b2006c08f80070161006e8f080c7198a137480f875b10221d7440c8023000e006c1658049004e00ac4538044805747840138cc50d82001200dc4eb018e0014003808702fa02ac35b80448023001c8f0829b005601ec1258059038a094400d8163042e0ab412b85030a1e3df404480571eda0044026838921aa1b6a02cc02b000a112c00d402b800e337401581c5044a36fa028c9bd05f1007e00f82e5026100b6021800700a20642015c00723c2016c15e82a51909006e00382bf00ed001e0168fcf005a001c01180c70712006c2ee844b00b9006e00d800700f600aa016c007004600b42258065018e001c011802d08960cdc02c406580d2020a016c01b000e008c063808f00f647841d980910a5d006e0038023018e00b422580690036021415e80048037001c00d802d0bba112c01180c70712017602c83af04ba0192016c01b1f9e006c0038023018e00ac02e91e1005901761c582e3075e097c193402b818e001c01183b30009006e0038023018e00ac225801b044622ec02cc005057a021a015c0070046031c8f0802b0042088c45d802d99020012015c007018e023a003c02b000e0b1c7e74007818e00ac0168005058a001c12481df06fa0a6c8f0824504ce0ebc0138087198a012465d88810ffa00cc07a875d10321e4426183690c7a05bc168804e805b3f3c015c02b058e0b1400382450446093400182490536031c002802d1b8643cc16380c7225e088c12e825f048a1be43598156805b47840138087198a220401987fd0a8e1d5c3af8f670e5e4224117800b100d00ae00380c723c20c3c01682c9005644045dd801900b100ae003802d0c1e001c06391e1005a0b241878005000600ac70f8a8700b301cc00b402da3c2031c64d80050006092414d805d0206065c22482d105321ad40158c03150e005c13f802d044a3bcc14f8edc8057059c04a40078536031c8f0800706fa07c404b82c5058e016401581df03ee0014043804909ba1d740be8964812f3f3c003d1e1012e0b14015829b058e031c01081df03ee1d6c408875d10321d5c3d38089000a009c0438cc50092137404c803719761b0440284c310aa03cc003852508d213141d483908133031c8f082c7004e0a6c27d40978446025c06391e1193605fc45d409784460b5402180c723c2326c01c88bb076e06dc22184cf02210246048805a812b0c540074005a3c20012043d1e1010d023e011800323c20c2c007904b057e0262043c09b044a1d62034c2b100d101f60018131048601e413b921a80ab146c011402f8446002402a802f033a01ac0ec804314361b9403e856b1652283420c803713f9015601782230012075a020cbbb004500be03e802f00d6088c0f8802f011e1ba42928071048e0c6c02182710ad601042d1881f1072015490c808703d209d484183d51e7d0156021827108d207a420c805504d2168414540418b061064134402f8c6e088c02186ff013a00bc0118311008217ac04a818f03b20dac0f98097002e0cac84183d700b60d847718168812f))) (q (q (ReplayFast.packedGroup 4 0x1124006400b801a002c0008447000a39ec01482dd004e087c1608d8a801b320c00580010536088c006832f015a17b473d823502020d1a006c00b00020a6c19780ad000a088c001800105360bec2f68cbb1982312c73d80130a3a011c1ad82c30dda26fc3c4874d04f5002e00584490016000400a829b001a004200ac00b00020a6c19b8011888e0aba006c3af04ba097c040400b9906004412280010536088c00580ad064a0b8c1038005007a0424006401199060222005c19300034784002802300020b14165868d0016091406c8cc509ba37ec02480270b9e0044133802b008600140178dfb03de03a400a870b00490056002851f03fa3822008c0d91cf6043c1118235002202b408f801f0005004611180d9046e08d408f803f1cf60b2c162832d00a2001a005c0050046000416582c50016331473d88811bf608cc013400b8002092c01d81990016099c1c481c30119002e00280010046092c0cc809f05960b1417d8223002202b48978845001a002c00140118002008c125803b03320b1402282b5002200540034011800a0032000c0230002091406c8cc509ba0044163801b04ce00ac1228a7d003900ae00283ff004b44a46ac401d9976001426e8e7b0156221c0be82f6803700440118001048a036411182ab046a182c011860f0046) (ReplayFast.packedGroup 3 0x42001c581000e00040068581000e000400180d10016412c015834f001e005400e835b06ba004c2718547045e3d9c407856d0a4a01ac0d34007800e008a015c039005d00a614d8067005d009e45d802e804b0a6c912401f85363882002c005027900760028e36803709740174015800a38e2009c0051c21001e8f080050002088c01c8c9b076e097c00381170279001e0018315061e000c0028e371c22003c1db904b049a0b4471788330ede1eb41e78e2d008649e48938007006638c422790171f790046000822300c600e41db400d80c6002e185800280034784005800107163b8a000c00b00020a6c2c9400b8016)) (q (ReplayFast.packedGroup 2 0x12c092801700de0072002c0550003008406380008007031c0018fcf0b020002001c0050b020004031800b0b0200040208002800b000c2c080ad0002034464d802b2096009c0028119004a0102002c58100020012001c003003216040008063000e000c0f1800d01a2326c00d8119042a041c014400d8b02) (ReplayFast.packedGroup 1 0x2000c0028009006e007c00340098012000c00080050016005c038804b039a00540218074800b000c0008005006e001c7e7900a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26449 : (runProg 6 (evenMask 217) (s26449,get4 s26449 0) p26449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26449 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5473 u102 102),Z935,Z935⟩,⟨Z1944,Z6327,Z1944,Z1944⟩,⟨(R u106 Z3001 106),(R Z7180 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z199 1),Z4314,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1259,(R Z5608 u102 102),Z1259,Z1259⟩,⟨Z2338,Z6732,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z7389 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1400 12),Z5762,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2597 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7709 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z690,Z5124,Z690,Z690⟩,⟨(R Z1628 u24 24),Z6067,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2811 63),(R Z7030 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),Z5511,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6511 u94 94),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3037 63),(R Z7221 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,Z4414,Z249,Z249⟩,⟨Z1291,Z5662,Z1291,Z1291⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6752 u82 82),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3201,Z7601,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z505 106),(R Z4850 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1427,(R Z5804 u102 102),Z1427,Z1427⟩,⟨(R u20 Z2660 20),Z6862,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3393,Z7785,Z3393,Z3393⟩⟩,⟨⟨(R Z721 u94 94),(R Z5148 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1785,Z6119,Z1785,Z1785⟩,⟨(R Z2880 u40 40),(R Z7052 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1064,Z5537,Z1064,Z1064⟩,⟨(R u106 Z2168 106),(R Z6654 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z317 15),(R Z4602 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1307,Z5711,Z1307,Z1307⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6775,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3237 63),Z7629,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4871 u102 102),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1492,Z5872,Z1492,Z1492⟩,⟨(R Z2699 u84 84),Z6889,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3452,(R Z7847 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z5178,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z6186 u82 82),Z1818,Z1818⟩,⟨(R u88 Z2903 88),Z7105,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3680⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1167,Z5563,Z1167,Z1167⟩,⟨(R (R Z2240 u108 108) u111 111),Z6707,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3120 u108 108),(R (R Z7286 u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4766,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z5738,Z1366,Z1366⟩,⟨Z2541,Z6814,Z2541,Z2541⟩,⟨Z3264,Z7666,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),Z5094,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,Z6007,Z1519,Z1519⟩,⟨Z2750,(R Z6977 u108 108),Z2750,Z2750⟩,Z3496⟩,⟨⟨(R u79 Z787 79),(R Z5434 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,Z6234,Z1873,Z1873⟩,⟨(R u113 Z2955 113),Z7144,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3774,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,(R Z5480 u102 102),Z961,Z961⟩,⟨Z1977,(R Z6430 u108 108),Z1977,Z1977⟩,⟨(R u106 Z3005 106),(R Z7185 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4330,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z5619 u102 102),Z1267,Z1267⟩,⟨(R Z2344 u111 111),(R Z6737 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3182,(R Z7423 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),Z4824,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1404 12),Z5776,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 Z2621 113),(R Z6838 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R (R Z7723 u94 94) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z694,Z5130,Z694,Z694⟩,⟨(R u88 Z1649 88),(R Z6082 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2826 63),Z7035,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z5520,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6523 u94 94),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7226 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4434 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1295,Z5671,Z1295,Z1295⟩,⟨(R u106 Z2381 106),(R Z6758 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3217,(R Z7607 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4856,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1443 u76 76),(R Z5814 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u20 Z2667 20),Z6872,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3399,Z7795,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z5154,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,Z6139,Z1789,Z1789⟩,⟨(R (R Z2884 u24 24) u40 40),Z7060,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5542 u102 102),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6663,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3095,(R (R Z7247 u82 82) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z340 79),Z4638,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1324,Z5716,Z1324,Z1324⟩,⟨(R u49 Z2524 49),Z6780,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R Z7637 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 Z588 12),Z4877,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1496 u94 94),Z5955,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2712 49),Z6899,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3458⟩,⟨⟨(R u79 Z751 79),Z5190,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1838,(R Z6199 u82 82),Z1838,Z1838⟩,⟨(R u49 Z2914 49),Z7114,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4038,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5576,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u12 Z2252 12),Z6718,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3124,(R Z7291 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z393 88),Z4803,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,Z5744,Z1375,Z1375⟩,⟨(R u49 Z2546 49),(R Z6818 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),(R Z7680 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5104,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u22 22),Z6019,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2764,Z6981,Z2764,Z2764⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5443,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1893,Z6262,Z1893,Z1893⟩,⟨Z2965,Z7161,Z2965,Z2965⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5496,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2006 104),Z6470,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3011 106),(R Z7190 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,Z5640,Z1282,Z1282⟩,⟨Z2356,(R Z6743 u108 108),Z2356,Z2356⟩,⟨Z3192,(R Z7573 u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u12 Z460 12),Z4830,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u20 Z1409 20),Z5786,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2632 113),Z6853,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3331,(R Z7728 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z702,Z5138,Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6091,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7041 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),Z5524,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),Z6587,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7232 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4502,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1299,(R Z5678 u102 102),Z1299,Z1299⟩,⟨(R u112 Z2390 112),(R Z6762 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3226 u94 94),(R Z7618 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4860,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5825,Z1447,Z1447⟩,⟨Z2684,(R Z6876 u108 108),Z2684,Z2684⟩,⟨Z3420,Z7815,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z5159 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,(R Z6151 u108 108),Z1800,Z1800⟩,⟨(R u104 Z2891 104),Z7095,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),Z5549,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2191,(R Z6681 u108 108),Z2191,Z2191⟩,⟨Z3101,(R (R Z7267 u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),Z4754,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1338 u82 82),(R Z5722 u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2529 113),Z6789,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z7641 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4892,Z618,Z618⟩,⟨Z1503,(R Z5963 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2731 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3464⟩,⟨⟨Z758,Z5420,Z758,Z758⟩,⟨(R u98 Z1847 98),(R (R Z6214 u82 82) u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2926 49),(R Z7120 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4146,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5585,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2300,Z6723,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7327 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4808,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,Z5751,Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R Z6824 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),Z7684,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z5109,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2778 u22 22),(R Z7004 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5461,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z6274 u108 108),Z1911,Z1911⟩,⟨(R Z2988 u42 42),Z7167,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z5507,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6479,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u63 Z3024 63),(R Z7215 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4374,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5654 u102 102),Z1287,Z1287⟩,⟨(R (R Z2369 u42 42) u48 48),Z6747,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3197,(R Z7585 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z492 106),(R Z4840 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u12 Z1413 12),(R Z5791 u102 102),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2636 113),(R Z6858 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨Z715,Z5143,Z715,Z715⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6103 u82 82),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2855,(R (R Z7048 u82 82) u108 108),Z2855,Z2855⟩,Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3860,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u86 Z1053 86),Z5532,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2115 106),(R Z6611 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3073,(R Z7236 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z302 15),Z4542,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1303,Z5706,Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6767,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7623 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4866,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,Z5856,Z1471,Z1471⟩,⟨(R Z2695 u84 84),Z6881,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3436,Z7840,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),(R Z5164 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u97 97),Z6163,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u88 Z2898 88),Z7101,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z5554 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,Z6691,Z2235,Z2235⟩,⟨Z3112,(R (R Z7278 u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z375 u40 40),(R Z4759 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1345,Z5727,Z1345,Z1345⟩,⟨(R u113 Z2534 113),Z6809,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R Z7662 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4903,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5987 u94 94),Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z6921 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3489⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5426,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 (R u98 Z1856 98) 104),(R Z6223 u82 82),(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u113 Z2940 113),(R Z7125 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4155 u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R Z5599 u102 102),Z1235,Z1235⟩,⟨Z2319,Z6728,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7340,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5756 u102 102),Z1393,Z1393⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6828,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7700 u94 94) u108 108),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z683,Z5114,Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6050,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),Z7024,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3553⟩,⟨⟨Z917,Z5467,Z917,Z917⟩,⟨(R (R Z1922 u97 97) u102 102),Z6290,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2992,(R Z7173 u82 82),Z2992,Z2992⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z5475 u102 102),Z936,Z936⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z6330 u108 108),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨Z3002,(R Z7182 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z4318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,Z5614,Z1260,Z1260⟩,⟨Z2341,Z6733,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z7392,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5765,Z1401,Z1401⟩,⟨(R u49 Z2598 49),(R Z6835 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R (R Z7718 u94 94) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z691,Z5127,Z691,Z691⟩,⟨Z1629,Z6071,Z1629,Z1629⟩,⟨(R u63 Z2814 63),Z7031,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R Z5512 u102 102),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z6514 u94 94) u108 108),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3045 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z256,Z4418,Z256,Z256⟩,⟨Z1292,(R Z5663 u102 102),Z1292,Z1292⟩,⟨(R u112 Z2377 112),(R (R Z6753 u82 82) u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3208,Z7602,Z3208,Z3208⟩⟩,⟨⟨(R Z506 u76 76),Z4851,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1433,(R Z5805 u102 102),Z1433,Z1433⟩,⟨Z2664,(R Z6869 u108 108),Z2664,Z2664⟩,⟨Z3394,(R Z7788 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z722 u94 94),Z5149,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1786,Z6122,Z1786,Z1786⟩,⟨(R Z2881 u24 24),Z7055,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1075,Z5539,Z1075,Z1075⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6655 u108 108),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3091,(R (R Z7244 u82 82) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z320 15),(R Z4610 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z5712,Z1308,Z1308⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z7631,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4873 u102 102),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1493,Z5891,Z1493,Z1493⟩,⟨Z2700,(R Z6890 u94 94),Z2700,Z2700⟩,⟨Z3454,Z7849,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),Z5180,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,(R Z6187 u82 82),Z1826,Z1826⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7106,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3682⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨Z1174,Z5564,Z1174,Z1174⟩,⟨(R Z2241 u111 111),Z6713,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3121 u108 108),(R Z7287 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u88 Z382 88),Z4767,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,Z5740,Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6815,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),(R Z7673 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5099,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1521 u22 22),(R Z6009 u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2753,Z6978,Z2753,Z2753⟩,Z3500⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5440,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1879,Z6242,Z1879,Z1879⟩,⟨(R u113 Z2956 113),Z7149,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z5485,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),(R Z6450 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3007 106),(R Z7186 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4334 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R Z5622 u102 102),Z1268,Z1268⟩,⟨(R Z2345 u111 111),Z6739,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3186,(R Z7429 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),Z4825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1405 20),Z5778,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2622 113),Z6848,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R (R Z7724 u94 94) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z695,Z5135,Z695,Z695⟩,⟨(R u88 Z1650 88),(R Z6083 u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2834 127),(R Z7037 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z5521,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2083,Z6571,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4458,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1296,(R Z5672 u102 102),Z1296,Z1296⟩,⟨Z2384,(R (R Z6759 u82 82) u108 108),Z2384,Z2384⟩,⟨Z3220,Z7608,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z530 15),Z4857,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5815 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2668,Z6873,Z2668,Z2668⟩,⟨Z3412,Z7805,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),Z5155,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z6146,Z1791,Z1791⟩,⟨(R (R Z2885 u24 24) u40 40),Z7065,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5543,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6674 u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3096,(R (R Z7260 u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4646,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1330,(R Z5717 u102 102),Z1330,Z1330⟩,⟨(R u113 Z2525 113),(R Z6782 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z589 12),Z4882,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1497 u94 94),Z5957,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2717 49),(R Z6901 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),Z5191,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1843 u40 40),(R Z6203 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2917 49),Z7115,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4046,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5578,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u12 Z2262 12),Z6719,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3127 63),(R Z7292 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4804 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,Z5745,Z1376,Z1376⟩,⟨(R u49 Z2548 49),Z6820,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),(R Z7681 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5105,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,Z6023,Z1553,Z1553⟩,⟨Z2767,(R (R Z6987 u94 94) u108 108),Z2767,Z2767⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5445 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,Z6263,Z1894,Z1894⟩,⟨Z2978,(R Z7163 u108 108),Z2978,Z2978⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5498,Z969,Z969⟩,⟨(R u104 Z2007 104),(R Z6473 u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3013,(R (R Z7191 u82 82) u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,Z5650,Z1283,Z1283⟩,⟨Z2357,Z6744,Z2357,Z2357⟩,⟨Z3194,Z7577,Z3194,Z3194⟩⟩,⟨⟨(R u12 Z471 12),Z4835,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1410 12),Z5787,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2633 113),Z6854,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3341,(R Z7729 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z706,(R Z5139 u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6095,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),Z5529,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),Z6591,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4518 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1300,(R Z5679 u102 102),Z1300,Z1300⟩,⟨(R u106 Z2393 106),(R Z6763 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3227 u94 94),Z7619,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4862,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5827,Z1452,Z1452⟩,⟨Z2687,(R Z6877 u108 108),Z2687,Z2687⟩,⟨Z3432,Z7816,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),(R Z5160 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z6155,Z1808,Z1808⟩,⟨(R u88 Z2892 88),(R Z7096 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z5550,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,(R Z6682 u108 108),Z2193,Z2193⟩,⟨Z3106,(R Z7268 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z349,Z4756,Z349,Z349⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5723 u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2530 113),Z6790,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R Z7642 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4893,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5966,Z1504,Z1504⟩,⟨(R u113 Z2732 113),(R Z6913 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3465⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5421,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u98 Z1848 98),(R (R Z6215 u82 82) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2927 49),(R Z7122 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4147,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5586,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2313,Z6725,Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z7331,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4810,Z406,Z406⟩,⟨Z1389,Z5752,Z1389,Z1389⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6825,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7685,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z679,Z5110,Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2783 86),Z7006,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5462,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6278,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2989 u42 42),Z7168,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),Z5508,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2062 104),Z6482,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4378,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,Z5655,Z1288,Z1288⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6748 u82 82),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3198,(R Z7587 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z495 106),Z4843,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5794 u102 102),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2645,Z6859,Z2645,Z2645⟩,⟨Z3378,Z7773,Z3378,Z3378⟩⟩,⟨⟨(R Z718 u94 94),Z5145,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6106,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2859,(R Z7049 u82 82),Z2859,Z2859⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1057 86),(R Z5533 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2116 106),Z6615,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3083,(R Z7237 u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z305 15),Z4550,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1304,Z5707,Z1304,Z1304⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6768 u94 94),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u63 Z3233 63),(R Z7624 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4867,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1473,Z5860,Z1473,Z1473⟩,⟨(R Z2696 u84 84),Z6882,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3437,(R Z7843 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),Z5166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u97 97),(R Z6170 u82 82),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u88 Z2900 88),(R Z7102 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z5556 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6695,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3115,(R (R Z7283 u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4760,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,Z5729,Z1350,Z1350⟩,⟨(R u113 Z2536 113),Z6810,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z7663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5088,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z5995,Z1512,Z1512⟩,⟨(R u113 Z2743 113),Z6929,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3491⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5428,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u104 (R u98 Z1857 98) 104),(R Z6227 u82 82),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u113 Z2943 113),(R Z7126 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4158,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,Z5602,Z1236,Z1236⟩,⟨Z2326,Z6729,Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z7350 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4815,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,(R Z5758 u102 102),Z1394,Z1394⟩,⟨Z2594,(R Z6830 u94 94),Z2594,Z2594⟩,⟨(R u127 Z3297 127),(R Z7701 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z685,Z5116,Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6055,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R Z7027 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3557⟩,⟨⟨(R u20 Z922 20),Z5470,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1932,Z6291,Z1932,Z1932⟩,⟨(R u106 Z2994 106),(R Z7175 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5478 u102 102),Z943,Z943⟩,⟨(R (R Z1946 u34 34) u40 40),Z6335,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u106 Z3003 106),(R (R Z7183 u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z201 1),Z4322,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,Z5616,Z1262,Z1262⟩,⟨(R Z2342 u111 111),Z6735,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3175,Z7395,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5766,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u49 Z2607 49),(R Z6836 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,(R Z7719 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z692,Z5128,Z692,Z692⟩,⟨(R Z1630 u24 24),Z6078,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2815 63),Z7032,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3831,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u20 Z986 20),Z5516,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z6515 u94 94) u108 108),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 Z3049 127),(R Z7223 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z262,Z4419,Z262,Z262⟩,⟨Z1293,Z5669,Z1293,Z1293⟩,⟨(R u112 Z2378 112),(R Z6755 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,Z7604,Z3211,Z3211⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4853,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5806 u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u20 Z2665 20),Z6870,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3395,(R Z7790 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z723 u94 94),Z5151,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1787,Z6123,Z1787,Z1787⟩,⟨(R (R Z2882 u24 24) u40 40),Z7056,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5540,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6659,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3093,(R (R Z7245 u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z331 79),(R Z4614 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨(R u49 Z2515 49),Z6777,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7634 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u12 Z586 12),(R Z4874 u102 102),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1494 u94 94),(R Z5935 u108 108),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2706 49),(R Z6896 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,Z7850,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),Z5181,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,(R (R Z6191 u82 82) u94 94),Z1827,Z1827⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7107 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3683⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4014 u102 102),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1181,Z5565,Z1181,Z1181⟩,⟨Z2250,(R Z6714 u82 82),Z2250,Z2250⟩,⟨(R Z3122 u108 108),(R Z7288 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4799,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,Z5741,Z1370,Z1370⟩,⟨(R u49 Z2543 49),Z6816,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),(R Z7678 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5102,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1522 u22 22),(R Z6011 u108 108),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2755,Z6979,Z2755,Z2755⟩,Z3510⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5441,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1880,Z6246,Z1880,Z1880⟩,⟨(R u113 Z2958 113),Z7151,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z965 u84 84),Z5486,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),(R Z6451 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3008 106),(R Z7187 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4338,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R Z5624 u102 102),Z1273,Z1273⟩,⟨(R Z2347 u111 111),Z6740,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3187,(R Z7441 u94 94),Z3187,Z3187⟩⟩,⟨⟨Z455,Z4827,Z455,Z455⟩,⟨(R u12 Z1406 12),Z5780,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u113 Z2623 113),Z6850,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R (R Z7726 u94 94) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z696,Z5136,Z696,Z696⟩,⟨(R Z1655 u94 94),Z6087,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2837 127),(R Z7038 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5522,Z1023,Z1023⟩,⟨(R Z2104 u42 42),Z6579,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7229 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4478 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1297,(R Z5674 u102 102),Z1297,Z1297⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6760 u82 82),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3224,Z7609,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z531 15),Z4858,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5816 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2678,(R Z6874 u108 108),Z2678,Z2678⟩,⟨Z3417,(R Z7809 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),Z5156,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z6147,Z1796,Z1796⟩,⟨Z2886,Z7067,Z2886,Z2886⟩,Z3649⟩⟩,⟨⟨⟨Z113,Z3878,Z113,Z113⟩,⟨Z1129,Z5546,Z1129,Z1129⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6675 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3097,(R Z7262 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z343 79),Z4726,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5719 u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),Z6784,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z7639 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z590 12),Z4889,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1499,Z5958,Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6905 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3462⟩,⟨⟨(R u79 Z754 79),Z5192,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z6210 u82 82),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u49 Z2920 49),Z7117,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4130,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 Z1216 88),Z5579,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6720 u94 94),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u63 Z3128 63),Z7304,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4805,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,Z5746,Z1381,Z1381⟩,⟨(R u49 Z2550 49),Z6821,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),Z7682,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R Z5106 u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6027,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),(R Z6989 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5454,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,Z6270,Z1896,Z1896⟩,⟨(R Z2986 u42 42),(R Z7164 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z972 20),Z5500,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z2009 104),(R Z6474 u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,(R (R Z7197 u82 82) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),Z4362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,Z5652,Z1285,Z1285⟩,⟨Z2358,Z6745,Z2358,Z2358⟩,⟨Z3195,(R (R Z7583 u94 94) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z484 u42 42),Z4838,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5788,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u113 Z2634 113),Z6855,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3345,(R Z7730 u94 94),Z3345,Z3345⟩⟩,⟨⟨Z708,Z5140,Z708,Z708⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6098,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u127 Z2850 127),(R Z7044 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),Z5530,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2110 106),Z6595,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,(R Z7234 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z295 u102 102),(R Z4519 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1301,Z5686,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6764,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u94 94),Z7620,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4863,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1454,Z5836,Z1454,Z1454⟩,⟨Z2690,Z6878,Z2690,Z2690⟩,⟨Z3433,(R Z7834 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z737 15),(R Z5162 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z6158,Z1809,Z1809⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7098,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z5551 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,(R Z6683 u108 108),Z2212,Z2212⟩,⟨Z3108,(R Z7269 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5724 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2531 113),Z6791,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),(R Z7655 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4901,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z5982,Z1506,Z1506⟩,⟨(R u113 Z2733 113),(R Z6914 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3467⟩,⟨⟨(R u15 Z760 15),(R Z5422 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1850 104),(R Z6219 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2930 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3704⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4153 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5587,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2317,(R Z6726 u108 108),Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R Z7332 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,(R Z5753 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2572 113),Z6826,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),Z7686,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z680,Z5112,Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6038,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2788 86),Z7013,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5464 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6282,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2990 u42 42),Z7170,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),Z5509,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2063 104),Z6483,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3031 63),(R Z7218 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,(R Z4385 u102 102),Z244,Z244⟩,⟨Z1289,Z5660,Z1289,Z1289⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z6749 u82 82),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3199,Z7599,Z3199,Z3199⟩⟩,⟨⟨Z502,Z4848,Z502,Z502⟩,⟨Z1421,(R Z5795 u102 102),Z1421,Z1421⟩,⟨Z2647,Z6860,Z2647,Z2647⟩,⟨Z3380,(R Z7782 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z719,Z5146,Z719,Z719⟩,⟨Z1765,Z6107,Z1765,Z1765⟩,⟨Z2860,(R Z7050 u82 82),Z2860,Z2860⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3863,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u86 Z1058 86),Z5534,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2135 u97 97),Z6619,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3085,(R (R Z7239 u82 82) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),(R Z4590 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R Z5708 u102 102),Z1305,Z1305⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6773,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u63 Z3234 63),(R Z7626 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4868 u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1490,Z5861,Z1490,Z1490⟩,⟨(R Z2697 u84 84),Z6883,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3439,(R Z7844 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z743 79),Z5169,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u97 97),(R Z6175 u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7103,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z5557 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6703,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3118 u108 108),(R (R Z7284 u82 82) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4762,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1362,Z5730,Z1362,Z1362⟩,⟨(R u113 Z2538 113),Z6812,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),Z7664,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5091,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z5999,Z1513,Z1513⟩,⟨(R u113 Z2744 113),(R Z6971 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3493⟩,⟨⟨(R u15 Z766 15),Z5429,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u98 Z1860 98),(R Z6230 u82 82),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2947 113),(R Z7127 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4178,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1248,Z5606,Z1248,Z1248⟩,⟨Z2329,Z6730,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7352 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4816,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1397 12),(R Z5759 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2595 49),(R Z6831 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7702 u94 94),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z688,(R Z5118 u102 102),Z688,Z688⟩,⟨Z1606,(R Z6059 u94 94),Z1606,Z1606⟩,⟨Z2806,(R Z7028 u108 108),Z2806,Z2806⟩,Z3559⟩,⟨⟨(R u20 Z924 20),Z5471,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1933,Z6303,Z1933,Z1933⟩,⟨(R u106 Z2997 106),(R Z7176 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R Z5479 u102 102),Z960,Z960⟩,⟨(R (R Z1950 u34 34) u40 40),Z6402,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z3004,(R Z7184 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z207 1),Z4326,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1264,(R Z5617 u102 102),Z1264,Z1264⟩,⟨(R Z2343 u111 111),Z6736,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3177,Z7396,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1403 20),Z5767,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2610 49),(R Z6837 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,(R Z7720 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z693,(R Z5129 u102 102),Z693,Z693⟩,⟨(R Z1631 u24 24),Z6079,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2824 63),Z7034,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R u20 Z990 20),Z5519,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6519 u94 94),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3050 127),(R Z7224 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4422,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1294,Z5670,Z1294,Z1294⟩,⟨(R u106 Z2380 106),(R Z6756 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3214,Z7606,Z3214,Z3214⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4854,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1442 u84 84),(R Z5808 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u20 Z2666 20),Z6871,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3397,Z7791,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z5152,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,Z6135,Z1788,Z1788⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7057 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5541,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6662,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3094,(R (R Z7246 u82 82) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),(R Z4618 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1318,Z5715,Z1318,Z1318⟩,⟨(R u49 Z2518 49),Z6778,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),(R Z7635 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 Z587 12),(R Z4875 u102 102),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R Z1495 u94 94),Z5954,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2707 49),Z6898,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,Z7852,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z5182,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,(R Z6198 u82 82),Z1828,Z1828⟩,⟨Z2912,(R Z7113 u108 108),Z2912,Z2912⟩,Z3684⟩⟩,⟨⟨⟨Z148,Z4018,Z148,Z148⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5574,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u12 Z2251 12),Z6715,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3123 u108 108),(R Z7290 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u104 Z392 104),Z4800,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1371,Z5742,Z1371,Z1371⟩,⟨(R u49 Z2545 49),Z6817,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),(R Z7679 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5103,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u22 22),Z6015,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2761,Z6980,Z2761,Z2761⟩,Z3512⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5442,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1892,(R Z6250 u94 94),Z1892,Z1892⟩,⟨Z2961,Z7160,Z2961,Z2961⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z5487,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2004 104),Z6458,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3010 106),(R Z7189 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4346,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z5626,Z1280,Z1280⟩,⟨Z2348,Z6742,Z2348,Z2348⟩,⟨Z3190,(R Z7567 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z459,(R Z4829 u102 102),Z459,Z459⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5782,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u113 Z2624 113),(R Z6851 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7727 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z697,Z5137,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6089,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7040 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R Z5523 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2105 u42 42),(R Z6583 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7230 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4482,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1298,(R Z5677 u102 102),Z1298,Z1298⟩,⟨(R u112 (R u106 Z2387 106) 112),(R Z6761 u82 82),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨(R Z3225 u94 94),Z7611,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4859 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5823,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2681,(R Z6875 u108 108),Z2681,Z2681⟩,⟨Z3418,Z7812,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R Z5157 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R Z6150 u108 108),Z1799,Z1799⟩,⟨(R u88 Z2889 88),Z7079,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),Z5548,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2189,(R Z6679 u108 108),Z2189,Z2189⟩,⟨Z3099,(R Z7264 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z344 79),Z4753,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5720 u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6788 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7640 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u12 Z591 12),Z4891,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1501,Z5959,Z1501,Z1501⟩,⟨(R u113 Z2727 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3463⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5418,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z6211 u82 82),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u49 Z2921 49),(R Z7119 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4138,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1217 88),Z5584,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R Z7321 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4807,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,Z5750,Z1382,Z1382⟩,⟨(R u113 Z2568 113),Z6823,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),Z7683,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z5107,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2776 u22 22),(R Z6990 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z6271,Z1897,Z1897⟩,⟨Z2987,(R Z7166 u108 108),Z2987,Z2987⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z5506,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2029 u111 111),(R Z6475 u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3023 63),(R Z7199 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4366,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,Z5653,Z1286,Z1286⟩,⟨Z2368,Z6746,Z2368,Z2368⟩,⟨Z3196,(R Z7584 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z491,Z4839,Z491,Z491⟩,⟨(R u20 Z1412 20),(R Z5790 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2635 113),Z6857,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R Z7731 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z712,Z5142,Z712,Z712⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6102 u82 82),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u127 Z2852 127),(R Z7045 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1052 86),Z5531,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2113 106),Z6607,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z7235 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z300,Z4522,Z300,Z300⟩,⟨Z1302,Z5705,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6766,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u94 94),Z7622,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4865,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5854,Z1470,Z1470⟩,⟨Z2694,Z6879,Z2694,Z2694⟩,⟨Z3434,Z7837,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),(R Z5163 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1812 u97 97),Z6159,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u104 Z2897 104),Z7099,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R Z5553 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2214,(R Z6686 u108 108),Z2214,Z2214⟩,⟨Z3110,(R Z7271 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z374 u24 24),Z4758,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,Z5726,Z1341,Z1341⟩,⟨(R u113 Z2533 113),(R Z6807 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z7657,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4902,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z5985 u94 94),Z1507,Z1507⟩,⟨(R u113 Z2738 113),Z6920,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3488⟩,⟨⟨(R u15 Z761 15),Z5423,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1851 104),(R Z6222 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2932 49),(R Z7124 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3706⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4154 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5589 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,Z6727,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z7338 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4812,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5755 u102 102),Z1392,Z1392⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6827,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3295 127),Z7687,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,Z5113,Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6043,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2794 86),(R Z7022 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3543⟩,⟨⟨(R Z889 u22 22),Z5465,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6286,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2991 u42 42),Z7171,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z5510,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6503 u94 94),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 Z3035 63),(R Z7219 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z247,(R Z4387 u102 102),Z247,Z247⟩,⟨Z1290,Z5661,Z1290,Z1290⟩,⟨(R Z2372 u48 48),(R Z6751 u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3200,(R Z7600 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z504 106),Z4849,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1424,(R Z5802 u102 102),Z1424,Z1424⟩,⟨(R u20 Z2654 20),Z6861,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3392,Z7784,Z3392,Z3392⟩⟩,⟨⟨(R Z720 u94 94),Z5147,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1770,Z6111,Z1770,Z1770⟩,⟨Z2870,(R Z7051 u82 82),Z2870,Z2870⟩,Z3617⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3864,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u86 Z1059 86),Z5536,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6623,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3086,(R (R Z7242 u82 82) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),(R Z4598 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,Z5709,Z1306,Z1306⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6774 u108 108),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u63 Z3235 63),Z7627,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4870 u102 102),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1491,Z5867,Z1491,Z1491⟩,⟨(R Z2698 u84 84),(R Z6884 u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3451,(R Z7846 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z5171,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u97 97),(R Z6182 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u104 Z2902 104),Z7104,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),(R Z5558 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6706,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3119,(R (R Z7285 u82 82) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4765,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z5731,Z1364,Z1364⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6813 u108 108),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7665,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5093 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z6974,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3495⟩,⟨⟨(R u79 Z786 79),Z5430,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z6231 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2953 113),Z7142,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3725⟩⟩,⟨⟨⟨Z194,Z4182,Z194,Z194⟩,⟨Z1254,Z5607,Z1254,Z1254⟩,⟨Z2330,(R Z6731 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z7371,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4817 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1399 20),(R Z5760 u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2596 49),(R Z6833 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7707 u94 94) u108 108),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z689,Z5119,Z689,Z689⟩,⟨(R Z1627 u24 24),Z6066,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2808 63),(R Z7029 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3560⟩,⟨⟨Z934,Z5472,Z934,Z934⟩,⟨Z1934,Z6319,Z1934,Z1934⟩,⟨Z2998,(R (R Z7177 u82 82) u94 94),Z2998,Z2998⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26449 ok26449)
