import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s25414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 756690506821730332) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135043605) (lf 1098999263142862940) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 8117459198623085019178) (lf 16980549875) (lf 16980549875))) (node (node (lf 92368641532038) (lf 116561319460888) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583686701) (lf 1116988373152940076) (lf 7583686701) (lf 7583686701)) (node (lf 53332555817045) (lf 8560172030501967134728) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 118761349333048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82814444134824463330082835) (lf 954870335869190202) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 846779546229620890) (lf 9298140900131284402234) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 972892981521170502) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025429) (lf 6862972500923845558288) (lf 33537051025429) (lf 33537051025429)) (node (lf 14698537163) (lf 846758098034458644) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 8117477200926966628372) (lf 15772246187) (lf 15772246187)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 819740901605031964) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002018649834406084) (lf 8707493781512778776584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 9003056036550084984874) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 107212853608476) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1008919572671741996) (lf 12550856883) (lf 12550856883)) (node (lf 14832853205) (lf 9003001974662858768392) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 7748515319844572790844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182981044251920580612) (lf 116561319690324) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548445) (lf 1117005965339525198) (lf 1548445) (lf 1548445)) (node (lf 2007269) (lf 8707908114877520871436) (lf 2007269) (lf 2007269)) (node (lf 3326221) (lf 9003002010946742485066) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 85764859985944) (lf 103914654638221) (lf 103914654638221)) (node (lf 14832672909) (lf 990883183862710310) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 8560054953404329705510) (lf 7584211023) (lf 7584211023)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 1008892085954936860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804250415255) (lf 6936741458422261956616) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 9002956961756329164850) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 117660831105068) (lf 3154255887) (lf 3154255887)) (node (lf 2007189) (lf 136347495825452) (lf 2007189) (lf 2007189)) (node (lf 778319) (lf 972868788372684812) (lf 778319) (lf 778319)) (node (lf 9445872510601273245884) (lf 8560235109484052758588) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159251) (lf 138551552344176) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 9298276025712291807322) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 7748434233061047418900) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1099008065946943596) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 117653515894808) (lf 1319067) (lf 1319067)) (node (lf 1843345) (lf 990895278490615868) (lf 1843345) (lf 1843345)) (node (lf 8657969261) (lf 1062968270456193062) (lf 8657969261) (lf 8657969261)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 927848735286345744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 1134999473395957800) (lf 7315234829) (lf 7315234829)) (node (lf 136354476007636) (lf 118756383064072) (lf 136354476007636) (lf 136354476007636)) (node (lf 8389615731) (lf 1098981670956531768) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140957193) (lf 981891932828155950) (lf 1140957193) (lf 1140957193)) (node (lf 66524279021593) (lf 8043618185729653817398) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 909804095509299212) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002902928456405270596) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 6862945479326081286160) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177349128326) (lf 1098953083654496264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 7748479269057321205780) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326251)) (node (node (lf 1319069) (lf 1008908577555300376) (lf 1319069) (lf 1319069)) (node (lf 120410953375891) (lf 118760812568650) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 118758664765482) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 927827290380140572) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311307530389) (lf 1099008059235991647) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641205973) (lf 972888581595545642) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5033271307) (lf 13087146008) (lf 5033271307) (lf 5033271307)) (node (lf 3020234769) (lf 954863182198259756) (lf 3020234769) (lf 3020234769)) (node (lf 51133398294557) (lf 8707754990291166740488) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 1098993765584617528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161191059) (lf 107214866874426) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1116994970223247418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 9002893890470824935436) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044953874094161990) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 9150368766067990708240) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 909808494965243924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 990910675210174484) (lf 68727060930661) (lf 68727060930661)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 9297996768450533867548) (lf 7046766601) (lf 7046766601)) (node (lf 9003002017000365523092) (lf 6936642379230459625480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1098976173398360114) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 927848736896958504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308986035) (lf 116555749425196) (lf 16308986035) (lf 16308986035)) (node (lf 15101305045) (lf 666609714423037964) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719069) (lf 8707746011679214305340) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117108525670547) (lf 1008923977362178134) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 1008922872280514644) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9002758786880050085908) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1044953874899468370) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 1008892084880637976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 61028197556295) (lf 882798991828877354) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 990883183661088806) (lf 7449731119) (lf 7449731119)) (lf 3539273))) (node (node (node (lf 4764803079) (lf 13086515224) (lf 4764803079) (lf 4764803079)) (node (lf 102266259726474) (lf 1134992876326748188) (lf 102266259726474) (lf 102266259726474)) (node (lf 9076798002144061571222) (lf 8117333079141820743688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 1098997068280528946) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 7516553251) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 8264961095818015064110) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827023) (lf 7231889365801174908940) (lf 1827023) (lf 1827023)) (node (lf 1056831) (lf 1062968271932588092) (lf 1056831) (lf 1056831))) (node (node (lf 14429905047) (lf 79167790186512) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 1135043453861691504) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 882786895388934164) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 9003074085033454960744) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 136347495268376) (lf 1269911) (lf 1269911)) (node (lf 63228026200147) (lf 945863680263340100) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 9003056034351061729318) (lf 7852679219) (lf 7852679219)) (lf 3342675))) (node (node (node (lf 1677795335) (lf 1008913528579162128) (lf 1677795335) (lf 1677795335)) (node (lf 3154468903) (lf 837761897184313384) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 7231970428395444469768) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332443) (lf 990899676335603768) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956873) (lf 107214061568046) (lf 9731956873) (lf 9731956873)) (node (lf 67624059232307) (lf 8043735279319965663286) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 1044912086343680012) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8707809066472044118084) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 9297915697060171284496) (lf 10537361555) (lf 10537361555)) (node (lf 7047012361) (lf 801717705861644300) (lf 7047012361) (lf 7047012361)) (node (lf 136355080077480) (lf 8707709960891962720276) (lf 136355080077480) (lf 136355080077480)) (lf 3211569)) (node (node (lf 1843361) (lf 1008919572671741976) (lf 1843361) (lf 1843361)) (node (lf 8929206032956583854226) (lf 1098989367538212938) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 7231970447087142141994) (lf 68727597867109) (lf 68727597867109)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 85769423519772) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510599237829) (lf 630578718380752904) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298276040563618513108) (lf 972892979642122282) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403029131) (lf 878297595318222876) (lf 10403029131) (lf 10403029131)) (node (lf 1369119578441187344) (lf 1135007169977434156) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 68725987057693) (lf 8117513223126915891208) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 134154915053624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 981897981551394894) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 9298113889528636407886) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 9002902897670079692812) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9003002008747719229510) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 8265069165716397735952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663117) (lf 990873288258060308) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314407980) (lf 8560280123490093989908) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8265096193911231774748) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834326425623) (lf 8559955857719852957704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 972885283597484082) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 107214061027372) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12685041813) (lf 117655261069356) (lf 12685041813) (lf 12685041813)) (node (lf 139103322218653) (lf 972858892767887372) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 8117459208518689669180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 954848892909928580) (lf 1008926176385433690) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1540256) (lf 8265123247394833252438) (lf 1540256) (lf 1540256)) (node (lf 6912794663) (lf 7305676346494193844244) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 9003002015344788996178) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 92361929850904) (lf 778273) (lf 778273)) (node (lf 13893198023) (lf 14967046200) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 8560136018197622521894) (lf 16040911023) (lf 16040911023)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422538) (lf 837761893560320040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 136903762043093) (lf 7748434226463977652232) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641238745) (lf 9003056040948131495986) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745222795) (lf 136347495456812) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 9150422825756193669166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 8707628891700623392780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 8707908141265799938108) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 1116971880478343184) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276495052932) (lf 882780300131205128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 118757188370452) (lf 8121098345) (lf 8121098345)) (lf 3260711)) (node (node (lf 1318945) (lf 927837185984806936) (lf 1318945) (lf 1318945)) (node (lf 102158438002440724053245970) (lf 1062957271447494724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 7748434245155675324458) (lf 7718199347) (lf 7718199347)) (lf 3473751))) (node (node (node (lf 2751668233) (lf 85764256006168) (lf 2751668233) (lf 2751668233)) (node (lf 131403384971431) (lf 1134999473396514856) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 972880882732335112) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 118760543928376) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 954870335600754742) (lf 10805715081) (lf 10805715081)) (node (lf 94902964506261946789871642) (lf 9298140897932261146678) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 7305757406889440149516) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 1098997069488488516) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 954842291477250064) (lf 12550627475) (lf 12550627475)) (node (lf 180326886834184) (lf 909804096918732812) (lf 180326886834184) (lf 180326886834184)) (node (lf 7181262891) (lf 8117450179329202356244) (lf 7181262891) (lf 7181262891)) (lf 3227955)) (node (node (lf 1384581) (lf 1135026961187029016) (lf 1384581) (lf 1384581)) (node (lf 64327672045651) (lf 120960775348316) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 7305793452179133595690) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3228021) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 783712104586002460) (lf 3825541159) (lf 3825541159)) (node (lf 119311307415701) (lf 7748263089678137262088) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 1044953872215113770) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 954870333855924252) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 102262098051116) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 1044953869933412360) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672121417788) (lf 1062977062656868408) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496403) (lf 1135020368882270286) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091067) (lf 9298140911126400680014) (lf 16980091067) (lf 16980091067)) (node (lf 1908965) (lf 1098997065730392076) (lf 1908965) (lf 1908965)) (node (lf 3195149) (lf 8117513259410799607882) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 9150593946049359642640) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613965) (lf 1098959680724262932) (lf 1613965) (lf 1613965)) (node (lf 16980484325) (lf 9003074038853966594068) (lf 16980484325) (lf 16980484325)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 8265123215508996046876) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415315) (lf 6936723444023752441864) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393785) (lf 972886383109128242) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537246853) (lf 102259078152236) (lf 10537246853) (lf 10537246853)) (node (lf 16443138197) (lf 1135026961187029036) (lf 16443138197) (lf 16443138197)) (node (lf 9298167940976811344028) (lf 9002677717688710758412) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131196) (lf 8560199080687033729084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3691192343) (lf 123158389456992) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 1008926170815397978) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 8560054943508725055508) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 1062970472834891868) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 100059182366744) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 891816086688284732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 8560172046994641551398) (lf 7584211053) (lf 7584211053)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 107212047745040) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 981877083783659560) (lf 59927477723179) (lf 59927477723179)) (node (lf 123159866687700) (lf 9002812823478508863496) (lf 123159866687700) (lf 123159866687700)) (node (lf 1121531563521933528) (lf 118759872757816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13892968591) (lf 878304193596047406) (lf 13892968591) (lf 13892968591)) (node (lf 135252212498582) (lf 9150593962542034059310) (lf 135252212498582) (lf 135252212498582)) (node (lf 17248821465) (lf 9002812825677532119052) (lf 17248821465) (lf 17248821465)) (node (lf 2105583) (lf 972886384317087812) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598984) (lf 702640714223419408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6912925767) (lf 118756383383560) (lf 6912925767) (lf 6912925767)) (node (lf 108807751488355205487820840) (lf 1098959680723943444) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195179)) (node (node (lf 2214797329) (lf 1008901980485435416) (lf 2214797329) (lf 2214797329)) (node (lf 118211795902611) (lf 990900776048754758) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 846770192461004842) (lf 16443662515) (lf 16443662515)) (lf 3490139))) (node (node (node (lf 756683911430455428) (lf 107214061027352) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130853629116558) (lf 954858784151683116) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029675162) (lf 9002857859474782650376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 990902974870536248) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 107214598438966) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 1135007169977909302) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 8117414146134136815628) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 9003056050843736145988) (lf 2105593) (lf 2105593))) (node (node (lf 14698373275) (lf 79172353753104) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 1044912086343999500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 7748524305053594992660) (lf 15906726059) (lf 15906726059)) (lf 3359031)) (node (node (lf 56628540137479) (lf 138546787516440) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158293) (lf 134154915053663) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 8707746001783609655338) (lf 139104933028083) (lf 139104933028083)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 783712100156801052) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510599237843) (lf 1062977062656868447) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443662549) (lf 8560181056392919564330) (lf 16443662549) (lf 16443662549))) (node (node (lf 92368641532036) (lf 117660831105048) (lf 92368641532036) (lf 92368641532036)) (node (lf 3154452497) (lf 1135002771930857516) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057755) (lf 8707745983091911983112) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 990907372917112888) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 963877535123947578) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 1008908578629353530) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1089999768121016514) (lf 972885281047347212) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227907) (lf 8117513257211776352326) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 8043564121643404345360) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772278987) (lf 846758100181942292) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 9002920916466635718676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359035))) (node (node (node (lf 873778601320824964) (lf 3375481) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241161) (lf 9297978754052024352796) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117540287063797563540) (lf 9002641686692668473352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 118759201636402) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 1116999920441557020) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282388627) (lf 1135020364117164076) (lf 12282388627) (lf 12282388627)) (node (lf 121510733455517) (lf 8707908112678497615880) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 972885284268572732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981046450943836164) (lf 1117009268907638868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2072765) (lf 8265105231896812109908) (lf 2072765) (lf 2072765)) (node (lf 1876165) (lf 9003056020057410568204) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 9003056054142271029322) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 783712100156669976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906611341) (lf 1044926379995160614) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 801731996895559718) (lf 7584210991) (lf 7584210991)) (lf 3375433))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 9150593952646429409308) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 7231889363602151653384) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 990910677223440434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 119859854393388) (lf 5301739535) (lf 5301739535)) (node (lf 134153036513428) (lf 138546787516460) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843423) (lf 6567806579146423091212) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 8707809062073997606972) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 1117015860944175200) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 8117369114535909539860) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 8707908158857985982556) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 119852807585816) (lf 1319063) (lf 1319063)) (node (lf 15034073232) (lf 1098981670956818492) (lf 15034073232) (lf 15034073232)) (node (lf 13577380161132323242088) (lf 1098997067475222566) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 7822203205952626606120) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 1044909887320424456) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 891820483057057848) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 1008913530592428078) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058262908968) (lf 8264979114614571089974) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 942181) (lf 945832893065134092) (lf 942181) (lf 942181)) (node (lf 1153058960071049438) (lf 8117477227315245695044) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3959644171) (lf 8264898028930557345808) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575395639430) (lf 666609717040283660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 972880883537641492) (lf 128108541542568) (lf 128108541542568)) (lf 3391789)) (node (node (lf 15100813469) (lf 102262098051096) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056162730178) (lf 990902975072010314) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 990885382684344362) (lf 2007157) (lf 2007157)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 963856087935975452) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785941) (lf 5460866824533992112136) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 8560199070791429079082) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885804043) (lf 136352529055768) (lf 2885804043) (lf 2885804043)) (node (lf 7583670313) (lf 1008906378532012076) (lf 7583670313) (lf 7583670313)) (node (lf 68725718605853) (lf 9002902895471056437256) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 120960775323704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 1135014320964337722) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 9298276008120105762874) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 972886380558991372) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1062968272603676742) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 9297942718657935556624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663173) (lf 945837291984273428) (lf 1663173) (lf 1663173)) (node (lf 68727060930605) (lf 1044953870738718740) (lf 68727060930605) (lf 68727060930605)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 8043708243428550230044) (lf 57728185999369) (lf 57728185999369)) (node (lf 9003002018649834291348) (lf 7231790284410349322248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 972880885550907442) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 963877533915988008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308920467) (lf 1117009263874179116) (lf 16308920467) (lf 16308920467)) (node (lf 139103322218709) (lf 6936642381429482881036) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 9002893916859104002108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537312389) (lf 117660831318102) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 9150593983432754987092) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 765693304271880212) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 1062968273408983122) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615890572) (lf 85769423388696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435743043599) (lf 909820589593149482) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1044926379994841126) (lf 16040943823) (lf 16040943823)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 107212852977692) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124075) (lf 9298275991627431346204) (lf 128655344124075) (lf 128655344124075)) (node (lf 9076798002144061472918) (lf 8560054936911655288840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 8560280139982768406578) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731956871) (lf 7516741676) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 819750797209681966) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843297) (lf 7305676342096147333132) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 1098997068951617596) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 783705503086870544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 630578720997998600) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 891794094777892884) (lf 7584161895) (lf 7584161895)) (lf 3162407)) (node (node (lf 1269903) (lf 138546786959384) (lf 1269903) (lf 1269903)) (node (lf 50033483997203) (lf 118760409915460) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986896979) (lf 7231925411090868355114) (lf 7986896979) (lf 7986896979)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 107212048302096) (lf 13745036271621) (lf 13745036271621)) (node (lf 3154468879) (lf 1008898683024703528) (lf 3154468879) (lf 3154468879)) (node (lf 104576584825608357357961242) (lf 7305757404690416893960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266907) (lf 1044942872669356088) (lf 8255266907) (lf 8255266907))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 88520417976457) (lf 88520417976457)) (node (lf 67624059232299) (lf 9298113876334496874550) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 1062926485121597452) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 990910678431400004) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 783705503087034384) (lf 10537361547) (lf 10537361547)) (node (lf 7046995977) (lf 846753702135431180) (lf 7046995977) (lf 7046995977)) (node (lf 1925227) (lf 9002857866071852417044) (lf 1925227) (lf 1925227)) (lf 3244337)) (node (node (lf 319523) (lf 116555749425176) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 990907373118521426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 7305757423382114566186) (lf 68727597867093) (lf 68727597867093)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 1116978477548273692) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134705007239381) (lf 6936606350433440595976) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 8560235099588448108586) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862459154472) (lf 927843783054671916) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 68725718556701) (lf 8560235080896750436360) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 1044956066809086008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 1008919579315667022) (lf 14161436819) (lf 14161436819)) (node (lf 68723570745373) (lf 8265105228598277226574) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906709733) (lf 990910674673303564) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 8265096187314162008080) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713357) (lf 1044916484390510612) (lf 13624713357) (lf 13624713357)) (node (lf 13429788191944845590572) (lf 9003001981259928535060) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 9150539909450900865052) (lf 15637749897) (lf 15637749897)) (node (lf 12618104422856248672278) (lf 8707529810309797806088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 8560172053591711318066) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 100059182366755) (lf 9731940491) (lf 9731940491)) (node (lf 16443220147) (lf 1135024762163740716) (lf 16443220147) (lf 16443220147)) (node (lf 16980353237) (lf 8117234002149041668108) (lf 16980353237) (lf 16980353237)) (node (lf 139104664395965) (lf 8560181066288524214332) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 119859854573658) (lf 1237015) (lf 1237015)) (node (lf 2097340) (lf 1008923971792142422) (lf 2097340) (lf 2097340)) (node (lf 16040927463) (lf 7453250299084138692628) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 8707908153360427843666) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 783718697226534936) (lf 221207) (lf 221207)) (node (lf 16040714443) (lf 127550328660024) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 8707709970787567370278) (lf 16040714415) (lf 16040714415)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 878294295977984016) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 927833887449907240) (lf 4094009387) (lf 4094009387)) (node (lf 136904298930391) (lf 972875385174114312) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 9003074055346641010738) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892706443) (lf 136352529055788) (lf 13892706443) (lf 13892706443)) (node (lf 100617260679318) (lf 8265096203806836424750) (lf 100617260679318) (lf 100617260679318)) (node (lf 12987084341976450695200) (lf 7231925394598193938444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 9003056046445689634876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338296188937) (lf 6198808649475800924176) (lf 31338296188937) (lf 31338296188937)) (node (lf 1630279) (lf 891787499385962504) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 990873288056438804) (lf 66528037642281) (lf 66528037642281)) (lf 3309863)) (node (node (lf 2214830105) (lf 954858784151683096) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020455122562727954) (lf 1098986069003329604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 972875387455815722) (lf 16577896691) (lf 16577896691)) (lf 3490135))) (node (node (node (lf 79790579942186610048679940) (lf 85766403489816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218677297294) (lf 819750793317302316) (lf 96218677297294) (lf 96218677297294)) (node (lf 120410684874907) (lf 8117414143935113560072) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1044943972181000248) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 963877534855512118) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550665770) (lf 1008906379606097974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 7453331359479384997900) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 8560280149878373056580) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 963849490866208784) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 945832893937762316) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8560172037099036901396) (lf 16040960235) (lf 16040960235)) (lf 3277107)) (node (node (lf 1876137) (lf 123152819290136) (lf 1876137) (lf 1876137)) (node (lf 51132995624981) (lf 127557845188703) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 7453367404769078444074) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 9150368772665060474908) (lf 2751782921) (lf 2751782921)) (node (lf 134704738771093) (lf 972854494452875272) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 1062968270724628522) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 1116994970222805036) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101305051) (lf 1062968268442927112) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 1099005860212703288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15944596496389) (lf 963886881576763476) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107357) (lf 1008919573745631310) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 8560280119092047478796) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 1044953874362597450) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 1116971880479064080) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941725) (lf 882796792805621798) (lf 1941725) (lf 1941725)) (node (lf 138554371817700) (lf 7231889380094826070054) (lf 138554371817700) (lf 138554371817700)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 58827026571307) (lf 981870488190664732) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311441748119) (lf 972868788104249352) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 9002902918560800620594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 107214866432044) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548437) (lf 123152819290156) (lf 1548437) (lf 1548437)) (node (lf 794719) (lf 6272640659568023879692) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 8707773033276978577468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838675991) (lf 1117015865977405536) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 9150593986731289870426) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 9002776801278559600660) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 1098999269853921372) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 102258474057752) (lf 778263) (lf 778263)) (node (lf 1843407) (lf 909830485197799484) (lf 1843407) (lf 1843407)) (node (lf 7584211049) (lf 972886382303821862) (lf 7584211049) (lf 7584211049)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 1008898681950535720) (lf 59926403964941) (lf 59926403964941)) (node (lf 1117015867454570708) (lf 846751500763332616) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315186392) (lf 990895278289027128) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 1116988373153480750) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272225) (lf 846753699786588172) (lf 15101272225) (lf 15101272225)) (node (lf 2105567) (lf 8117459212916736180292) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345582600) (lf 9150287701274697891856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 98531217821735768159698950) (lf 990866691188293640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 7231970434992514236436) (lf 136904835915945) (lf 136904835915945)) (lf 3244331)) (node (node (lf 6509830169) (lf 95665028186136) (lf 6509830169) (lf 6509830169)) (node (lf 133605361361107) (lf 1062958370959122502) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 882798990016839722) (lf 16577880275) (lf 16577880275)) (lf 3178845))) (node (node (node (lf 79174032212100) (lf 107214597963800) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071952929991475342) (lf 963865983540641836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9224371956933029609626) (lf 7748515291257270468616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1044946171204288568) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 1116999922186387510) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 8265096210403906191418) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 8560136003903971360780) (lf 1892547) (lf 1892547)) (node (lf 2105569) (lf 9003074065242245660740) (lf 2105569) (lf 2105569))) (node (node (lf 8043618171440365453450) (lf 1116971880478507024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 1062926485121916940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 972886381095862292) (lf 16040943787) (lf 16040943787)) (lf 3424567)) (node (node (lf 88859811120685952419553314) (lf 1135043453861691416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045637) (lf 1044956066809110620) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 9002893906963499352106) (lf 136905641320661) (lf 136905641320661)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 819740897712635932) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311307530437) (lf 1099005860212703295) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 8707755008982864412714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 119859854393368) (lf 1138699) (lf 1138699)) (node (lf 7583686697) (lf 837769590141796396) (lf 7583686697) (lf 7583686697)) (node (lf 53332555816989) (lf 9002893888271801679880) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 1044950569250865208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 981891933633462330) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 9150593969139103825978) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 8560172032700990390284) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8560235114981610897478) (lf 3252619) (lf 3252619))) (node (node (lf 51129237020685) (lf 8264925050528321617936) (lf 51129237020685) (lf 51129237020685)) (node (lf 15772377291) (lf 882786897200971796) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 972892978165727252) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 3825541129) (lf 8264979100320919928860) (lf 3825541129) (lf 3825541129)) (node (lf 9003002018649834406036) (lf 6124985639985762959368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 990889780730855474) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 1135014318951071772) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308953267) (lf 981901273039798316) (lf 16308953267) (lf 16308953267)) (node (lf 16980353243) (lf 9003056017858387312648) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 8117450201319434911804) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981046451145187332) (lf 1135023667417153620) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091037) (lf 8265123246295321624660) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 747678905762365460) (lf 1892455) (lf 1892455)) (node (lf 3391763) (lf 9003074068540780544074) (lf 3391763) (lf 3391763))) (node (node (lf 8117414157133615939732) (lf 954848888546885656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1062970471896088716) (lf 1062940778773078054) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960495) (lf 9002812839971183280166) (lf 7449960495) (lf 7449960495)) (lf 3424585))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 129204361715851) (lf 9298167905236374257692) (lf 129204361715851) (lf 129204361715851)) (node (lf 118211661586583) (lf 7305676339897124077576) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125199416) (lf 1044953872751984690) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239499) (lf 123151745122339) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 1135043453861691436) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 765688906225369100) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 990910677894529084) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 702640708586242064) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1135030259722092640) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 9002812830075578630164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 9003056064037875679324) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 123151745122328) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 891820484734795844) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8560280133385698639910) (lf 1990771) (lf 1990771)) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 963877532305375248) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532865973856059404) (lf 783718701655769128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133398278219) (lf 1062924286098341896) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 945863679390810168) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 95665028186147) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 837769593765707830) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 118756651499532) (lf 827427) (lf 827427)) (node (lf 2105473) (lf 972892981386952772) (lf 2105473) (lf 2105473))) (node (node (lf 6107127819) (lf 756683909751963664) (lf 6107127819) (lf 6107127819)) (node (lf 7047012421) (lf 747674510333100044) (lf 7047012421) (lf 7047012421)) (node (lf 1117020816129425576) (lf 8117414150532183326740) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457325)) (node (node (lf 1319057) (lf 1135009369000722456) (lf 1319057) (lf 1319057)) (node (lf 8043744303020015894674) (lf 1044946171204460618) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 1044928579018096682) (lf 68727597867123) (lf 68727597867123)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 981870486713892892) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134704470319301) (lf 6272523563778688778248) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114389) (lf 8707773023381373927466) (lf 16712114389) (lf 16712114389))) (node (node (lf 5033517067) (lf 138551552344088) (lf 5033517067) (lf 5033517067)) (node (lf 7583670289) (lf 100063074762796) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057749) (lf 972888579313844232) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 127557845188664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 954876383787122766) (lf 14161207443) (lf 14161207443)) (node (lf 33539064438813) (lf 8043735292514105196622) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 8560181039900245147660) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1098997069622706246) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 819734304535265296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1810635) (lf 118757188689940) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 1062968269248233492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 8265069172313467502620) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 7748299118475156291592) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8560136024794692288562) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605194) (lf 95660598984739) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089973376620322962) (lf 1135023662652096556) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16980386013) (lf 7231790286609372577804) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 7453376421863937851452) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117108525670533) (lf 1117010368419266646) (lf 117108525670533) (lf 117108525670533)) (node (lf 516143) (lf 9298167936022699835476) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 6936741465019331723284) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 1098997070428012626) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 1116978477548142616) (lf 270363) (lf 270363)) (node (lf 12322920488879339945998) (lf 1062942977796333610) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 972880884745601062) (lf 16040943791) (lf 16040943791)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 107214597963811) (lf 4765048839) (lf 4765048839)) (node (lf 128654538793098) (lf 783718697226567720) (lf 128654538793098) (lf 128654538793098)) (node (lf 9076798001593970114710) (lf 8707628889501600137224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 9003001997752602951730) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745239183) (lf 13087146028) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 9297978763947629002798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337444088922204) (lf 972870987395973132) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007711) (lf 8560280145480326545468) (lf 1007711) (lf 1007711))) (node (node (lf 13745439023113) (lf 954842291477086224) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940565910645915652) (lf 666607518017028104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 909808493555810324) (lf 66528037642341) (lf 66528037642341)) (lf 3211559)) (node (node (lf 1237135) (lf 819750793317302296) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222141603906) (lf 990899676537126980) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 7305712387385840779306) (lf 8255332435) (lf 8255332435)) (lf 3408215))) (node (node (node (lf 1677860873) (lf 1116999919636250640) (lf 1677860873) (lf 1677860873)) (node (lf 61026049777679) (lf 9150593959243499175976) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357895706) (lf 7453331357280361742344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 1062957271447273528) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 1135014320159031342) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 9298122883533751631926) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1098955282677432332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 1044953873959944260) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 819734300642869264) (lf 12550643867) (lf 12550643867)) (node (lf 180324605132808) (lf 882782499154460684) (lf 180324605132808) (lf 180324605132808)) (node (lf 7315742795) (lf 7748515297854340235284) (lf 7315742795) (lf 7315742795)) (lf 3162419)) (node (node (lf 352291) (lf 1008926169741606936) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 1062964968028889170) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 8560136020396645777450) (lf 66528306045013) (lf 66528306045013)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1134992876326191132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237781) (lf 7231754255613330292744) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147507) (lf 9002956957358282653738) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 13624254603) (lf 13624254603)) (node (lf 11216124825265393434640) (lf 963872580610506796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12839492374438441861204) (lf 9002956938666584981512) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 1062970465587003448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 113262784806990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548475) (lf 9298122896727891165262) (lf 1548475) (lf 1548475)) (node (lf 16443580645) (lf 1044953870201847820) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9003056051943247773766) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 8265123208911926280208) (lf 103914386186389) (lf 103914386186389)) (node (lf 1810629) (lf 1062930883168428052) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314358828) (lf 8707908119275567382548) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3260741))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 127554691580040) (lf 9298113862040845713436) (lf 127554691580040) (lf 127554691580040)) (node (lf 12618104422856248573974) (lf 9002677715489687502856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 8707746006181656166450) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940485) (lf 100060054863916) (lf 9731940485) (lf 9731940485)) (node (lf 1466517) (lf 1008926169741606956) (lf 1466517) (lf 1466517)) (node (lf 14832803997) (lf 8559955859918876213260) (lf 14832803997) (lf 14832803997)) (node (lf 139104127525053) (lf 8707755018878469062716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677910035) (lf 1117012567442522202) (lf 1677910035) (lf 1677910035)) (node (lf 17181409440) (lf 9298167937122211463254) (lf 17181409440) (lf 17181409440)) (node (lf 16577798375) (lf 972870987932844052) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 9003056058540317540434) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 92366493253656) (lf 221199) (lf 221199)) (node (lf 16040714439) (lf 127550328922168) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 972885282792177702) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 79167790276624) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 954855485616783400) (lf 3020251149) (lf 3020251149)) (node (lf 136904298930389) (lf 8560090965708674318344) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315284712) (lf 882808885621522488) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745222791) (lf 138551552344108) (lf 11745222791) (lf 11745222791)) (node (lf 135252212596902) (lf 981880383795314734) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585337444088922144) (lf 7305712370893166362636) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 9003074060844199149628) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 702640709660016656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 5839118407) (lf 909801897895477256) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 1044916484390191124) (lf 7584161833) (lf 7584161833)) (lf 3326247)) (node (node (lf 2214830097) (lf 963865983540641816) (lf 2214830097) (lf 2214830097)) (node (lf 120410953392339) (lf 909835982755938374) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 8560090984400371990570) (lf 16846332147) (lf 16846332147)) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 107212852920344) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853629149350) (lf 837765192095219756) (lf 130853629149350) (lf 130853629149350)) (node (lf 9224371956933029675210) (lf 8560136001704948105224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 945866977925742648) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 981891933365026870) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 9298167919530025418806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 7748479264659274694668) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 9003002007648207601732) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 981863889644126224) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 118756651819020) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 8707745989688981749780) (lf 16846266603) (lf 16846266603)) (lf 3309875)) (node (node (lf 15302197380) (lf 1135030259721961496) (lf 15302197380) (lf 15302197380)) (node (lf 64327135158341) (lf 129756868477023) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 8117450191423830261802) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3228003)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 8043600157037493141532) (lf 7046766631) (lf 7046766631)) (node (lf 121510330671253) (lf 8117197971152999383048) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 9003001993354556440618) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 981891931620196380) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 1135009369000722476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 1098997065461956616) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 1099008059235991608) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 981901280086278228) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 9150593980134220103758) (lf 16980091067) (lf 16980091067)) (node (lf 1941733) (lf 8707854071681992327180) (lf 1941733) (lf 1941733)) (node (lf 3260685) (lf 1098997069891141706) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 1134986279256981520) (lf 103914654638229) (lf 103914654638229)) (node (lf 1810573) (lf 909818390569893926) (lf 1810573) (lf 1810573)) (node (lf 1957999) (lf 7453250308979743342630) (lf 1957999) (lf 1957999)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488267) (lf 9150566931048665137180) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415303) (lf 8117315064743311228936) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515496) (lf 9002920932959310135346) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 113262784528428) (lf 1171471) (lf 1171471)) (node (lf 2007229) (lf 1117015860944044076) (lf 2007229) (lf 2007229)) (node (lf 778331) (lf 6936723446222775697420) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 972892980850081852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691175955) (lf 1135030264486920288) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 9298167939321234718810) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 801722101290909716) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1062977069904658536) (lf 3490077) (lf 3490077))) (node (node (lf 516111) (lf 113254932512792) (lf 516111) (lf 516111)) (node (lf 1695889) (lf 945859282216828988) (lf 1695889) (lf 1695889)) (node (lf 70926084186217) (lf 990910676418134054) (lf 70926084186217) (lf 70926084186217)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 13355901063) (lf 13355901063)) (node (lf 4094009357) (lf 92366493286440) (lf 4094009357) (lf 4094009357)) (node (lf 136354006221012) (lf 882780298319167496) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410180968664) (lf 1044938474622779448) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1140973581) (lf 954870335063883822) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136297) (lf 1135002771931398190) (lf 66524279136297) (lf 66524279136297)) (node (lf 9445746397716005191840) (lf 882782497342423052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056439) (lf 8560181070686570725444) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 756683905188560912) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442498) (lf 1044909887320743944) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 7305757411287486660628) (lf 136904835899561) (lf 136904835899561)) (lf 3260715)) (node (node (lf 6509830161) (lf 1135002771930857496) (lf 6509830161) (lf 6509830161)) (node (lf 120410819158163) (lf 1098987168514957382) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 891806189405798442) (lf 16846315731) (lf 16846315731)) (lf 3244381))) (node (node (node (lf 756683911430455428) (lf 107214866432024) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154485289) (lf 1008901980485435436) (lf 3154485289) (lf 3154485289)) (node (lf 9224371956382669815962) (lf 972885280778911752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1062960569982206008) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 8265123232001670463546) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 8707709956493916209164) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 972888583474593862) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1134986279256424464) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 1098955282677751820) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 8117459186528457113620) (lf 16846250187) (lf 16846250187)) (lf 3506487)) (node (node (lf 88859811084653856798556166) (lf 756690502258327580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 1062970465587028060) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114419) (lf 7453376411968333201450) (lf 16712114419) (lf 16712114419)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 837755296490553372) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704738771155) (lf 1099005860212703327) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980582645) (lf 9002902914162754109482) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885787659) (lf 123158389325848) (lf 2885787659) (lf 2885787659)) (node (lf 7583686673) (lf 927841584031383596) (lf 7583686673) (lf 7583686673)) (node (lf 68725718605909) (lf 972886380290555912) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 1062964968028782648) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013707411) (lf 1008913531397734458) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486385306) (lf 9298167921729048674362) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 990910678565617734) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 783705507516235792) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698504331) (lf 891794096455729172) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930667) (lf 8117513229723985657876) (lf 68727060930667) (lf 68727060930667)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 7046897705) (lf 9150422815860589019164) (lf 7046897705) (lf 7046897705)) (node (lf 9002984002601856041108) (lf 666607515399782408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1044932977064607794) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 92363473387560) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550824083) (lf 1008922871206674476) (lf 12550824083) (lf 12550824083)) (node (lf 14832853149) (lf 9003074032256896827400) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 8560172059089269456956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312403) (lf 981902379597906006) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 9298140914424935563348) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 6936723450620822208532) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 990910679370924114) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939724) (lf 981870486713761816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 1098969576328912934) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 118758396330022) (lf 7449927727) (lf 7449927727)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 1116978477548830748) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798002144061571270) (lf 7453250292487068925960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 1062968271261499442) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 123158389325868) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 6863008546213539004462) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 6936741460621285212172) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1044953873423073340) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 756683904919994384) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 9298276029010826690656) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 846758097833099284) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 9003074078436385194076) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 7516553240) (lf 1826977) (lf 1826977)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 8707854085975643488294) (lf 7852679251) (lf 7852679251)) (lf 3293523))) (node (node (node (lf 1140924423) (lf 981891930814890000) (lf 1140924423) (lf 1140924423)) (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 1098953083654176776) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 118760409694264) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 95665028358190) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 9297996782744185028662) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 990868890009927692) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8560235113882099269700) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 9150341744470226436112) (lf 6107389979) (lf 6107389979)) (node (lf 4765294601) (lf 765688908842614796) (lf 4765294601) (lf 4765294601)) (node (lf 136355080093864) (lf 8560136008302017871892) (lf 136355080093864) (lf 136355080093864)) (lf 3178801)) (node (node (lf 15100813457) (lf 981897974504865816) (lf 15100813457) (lf 15100813457)) (node (lf 8929188018558074372242) (lf 1062960569982378058) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 1062942977796014122) (lf 66528306159701) (lf 66528306159701)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 1008892084880769052) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117112149942421) (lf 6567671468958578475016) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 9002920928561263624234) (lf 16980549845) (lf 16980549845))) (node (node (lf 9597722763) (lf 107212853051420) (lf 9597722763) (lf 9597722763)) (node (lf 7583637521) (lf 1116992771199516716) (lf 7583637521) (lf 7583637521)) (node (lf 53332555767837) (lf 972892977360420872) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 129756868476984) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 963883583041880142) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 8265096221399022469198) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 8560280150977884684358) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 837748703044780048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1941707) (lf 990873288056496148) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 1098997066267262996) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 8043735265026314502172) (lf 15637749927) (lf 15637749927)) (node (lf 65426781003847) (lf 8117233999950018412552) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 9002857882564526833714) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 95662008287276) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1548467) (lf 1008923970718318636) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 7305577262904345001996) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 972886383780216892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295474325) (lf 1135024766928781398) (lf 14295474325) (lf 14295474325)) (node (lf 17248526497) (lf 9298276022413756923988) (lf 17248526497) (lf 17248526497)) (node (lf 7986798663) (lf 7231889370199221420052) (lf 7986798663) (lf 7986798663)) (node (lf 3408153) (lf 8560280157574954451026) (lf 3408153) (lf 3408153))) (node (node (lf 270359) (lf 1134992876326060056) (lf 270359) (lf 270359)) (node (lf 12322920488879339913230) (lf 1098971775352168490) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 8117414160427787976742) (lf 16040911055) (lf 16040911055)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 107212047581200) (lf 9597689991) (lf 9597689991)) (node (lf 128655344099466) (lf 819747494782402600) (lf 128655344099466) (lf 128655344099466)) (node (lf 123709622509781) (lf 6936777487219280986120) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956283609) (lf 8707908135768241799218) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 136347495268387) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 837765195719196718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348640) (lf 8560054939110678544396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974943) (lf 8707854098070271393852) (lf 974943) (lf 974943))) (node (node (lf 31337759301653) (lf 79172353589264) (lf 31337759301653) (lf 31337759301653)) (node (lf 15369674949) (lf 747672311309844488) (lf 15369674949) (lf 15369674949)) (node (lf 8121032805) (lf 945837291111645204) (lf 8121032805) (lf 8121032805)) (lf 3227943)) (node (node (lf 999887088542466190) (lf 837765192095219736) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 102157552558725185994768402) (lf 1044942872669577284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 7453286339975785627690) (lf 8255332403) (lf 8255332403)) (lf 3424599))) (node (node (node (lf 2751602697) (lf 1135014318145765392) (lf 2751602697) (lf 2751602697)) (node (lf 96218744414351) (lf 1116985074618597416) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 7748479262460251439112) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1098986069003108408) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 927848737836482614) (lf 10805715085) (lf 10805715085)) (node (lf 67623924949019) (lf 8265123229802647207990) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892581) (lf 7231970430594467725324) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 1062968272469459012) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 837748699420786704) (lf 14698127515) (lf 14698127515)) (node (lf 180326886850568) (lf 891789698409218060) (lf 180326886850568) (lf 180326886850568)) (node (lf 7315742763) (lf 972885281584218132) (lf 7315742763) (lf 7315742763)) (lf 3195187)) (node (node (lf 417827) (lf 119854284357656) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 1098993765584724050) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 8707709972986590625834) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6715398554930970476572) (lf 1384489) (lf 1384489)) (node (lf 134704738771141) (lf 7305541231908302716936) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 990910676686569514) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862324903952) (lf 1008908577555300396) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 12839366271999406669852) (lf 990910674404868104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 1098999263142838328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 1117005970372755534) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 8265123242996786741326) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 1062968268711362572) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 9003074066341757288518) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1008885488885170192) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941701) (lf 1098959680724000788) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 9003056024455457079316) (lf 16980484331) (lf 16980484331)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 747672308692598792) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9002893911361545863218) (lf 2039929) (lf 2039929))) (node (node (lf 10537279629) (lf 107214597963820) (lf 10537279629) (lf 10537279629)) (node (lf 2007219) (lf 1117012562409111596) (lf 2007219) (lf 2007219)) (node (lf 16980353181) (lf 8707529812508821061644) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 8117477222917199183932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910023) (lf 1135026965952036954) (lf 1677910023) (lf 1677910023)) (node (lf 2097312) (lf 1117010363386036310) (lf 2097312) (lf 2097312)) (node (lf 15638257863) (lf 8117333085738890510356) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 1044956074325377116) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 95660598984728) (lf 778267) (lf 778267)) (node (lf 13893165199) (lf 882808887433527356) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 8117450189224807006246) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 79169333854224) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 963862685005742120) (lf 7315234859) (lf 7315234859)) (node (lf 1117015867454570708) (lf 8707664918298619166728) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315284696) (lf 909830483788398648) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 13892706439) (lf 13892706439)) (node (lf 135252212596886) (lf 1008901981559586862) (lf 135252212596886) (lf 135252212596886)) (node (lf 15101305049) (lf 8560090967907697573900) (lf 15101305049) (lf 15101305049)) (node (lf 2105591) (lf 7748524331441874059332) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 6420169578360718196752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 6912860231) (lf 945830694914506760) (lf 6912860231) (lf 6912860231)) (node (lf 8121032745) (lf 1062930883168108564) (lf 8121032745) (lf 8121032745)) (lf 3162411)) (node (node (lf 6509830173) (lf 981880382318559256) (lf 6509830173) (lf 6509830173)) (node (lf 133605092925651) (lf 945864779774967878) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 9002812842170206535722) (lf 16443662547) (lf 16443662547)) (lf 3391835))) (node (node (node (lf 92918464454789) (lf 13086588952) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853629149326) (lf 927837185984806956) (lf 130853629149326) (lf 130853629149326)) (node (lf 8191345281055680184474) (lf 8707709954294892953608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 118760812396600) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 1116992771199991862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 972880883000770572) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 8707908145663846449220) (lf 2105597) (lf 2105597))) (node (node (lf 14698111115) (lf 1008885487811002384) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 990868890211549196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726091) (lf 9002893894868871446548) (lf 15906726091) (lf 15906726091)) (lf 3326259)) (node (node (lf 1368103) (lf 136347495825432) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 134154915053631) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 8560172049193664806954) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3260771)))) (node (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 8264961085922410414108) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470204565) (lf 8559919828922833928200) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 8707908131370195288106) (lf 7986798647) (lf 7986798647))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 981897974504865836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890977949) (lf 8560280116893024223240) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 7305793462074738245692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981046451145187346) (lf 1008922877850550356) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 139100906021021) (lf 9298167932724164952142) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 9003001976861882023948) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 8560280153176907939914) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 9298275985030361579536) (lf 121506840682645) (lf 121506840682645)) (node (lf 1941645) (lf 118758396649510) (lf 1941645) (lf 1941645)) (node (lf 7584211047) (lf 972870989140803622) (lf 7584211047) (lf 7584211047)) (lf 3227975))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 9298140883638609985564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441649815) (lf 8560036922513145774088) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515448) (lf 8560235103986494619698) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973575) (lf 116561319460908) (lf 1140973575) (lf 1140973575)) (node (lf 16443220117) (lf 1135030259721961516) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 7231871351402665394188) (lf 778327) (lf 778327)) (node (lf 9335178535360133824700) (lf 8117513251714218213436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838921751) (lf 136352529055856) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 1135026961187209306) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 6936777493816350752788) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1099005866923688040) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 116553870049304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101190289) (lf 118759873044540) (lf 15101190289) (lf 15101190289)) (node (lf 7584194665) (lf 1044953871946678310) (lf 7584194665) (lf 7584194665)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 878304191582781456) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 1116985074618040360) (lf 7315365933) (lf 7315365933)) (node (lf 136354476007638) (lf 891787497708126216) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056315) (lf 1062952873400696888) (lf 2056315) (lf 2056315))) (node (node (lf 1140973577) (lf 963877534318641198) (lf 1140973577) (lf 1140973577)) (node (lf 66524279136281) (lf 9298276001523035996206) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 891789696731381772) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 8707755023276515573828) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 6420223621556246741008) (lf 3959660571) (lf 3959660571)) (node (lf 963883583311200390) (lf 1062924286098661384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 7453331363877431509012) (lf 136355080093924) (lf 136355080093924)) (lf 3309867)) (node (node (lf 10805813393) (lf 981886979388424216) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 945866978798223434) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 909820588183715882) (lf 16309182643) (lf 16309182643)) (lf 3277149))) (node (node (node (lf 92368171745412) (lf 113262784528408) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154485265) (lf 95665028186156) (lf 3154485265) (lf 3154485265)) (node (lf 1810525) (lf 8117450172732132589576) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1098989367538040888) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 927848738104918074) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 9150566947541339553850) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 9002857861673805905932) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8117477228414757322822) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 6715398548333900709904) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 747678908379611156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 9002902902068126203924) (lf 16846250155) (lf 16846250155)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 6420223628153316507676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045589) (lf 1098999263142838335) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 972886382572257322) (lf 139104664576213) (lf 139104664576213)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p25414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca417a42f786520bda235c4bd08d510ce25f8432886b12fc21a43af89820eba1bcc33f06f10df619f837c86ef0cfc1bb43d386820f4a814c4bb09a1133625d84cc899f12ec2674ff3845a3fca80ac22f20290d461a183509ff708b47fd4fdd83d23f727fbc3491fed3f460ee84d29f7715c47e84fa58bbe3eea7c8c33b1f21137602a8fa4877313241dc4475898a11d21c4c34707110f8e1a483e287d70d241f543e586920f921b1c34506c51136263844c8897131c2254449898e11221b0c34506c10d761a2835c86bf0d141af43e986920fa2223c4c7088d130e26184dc88fb131423e4479898a11e223bc4c508ed11ee262847aa04f14747db4ff186923fc2192c1e106493e362638f8ca04b205c2f9502382ae40863f48731904e1cc280fc0cd00f11d0e3a181be8fa71fbc3e9477b904e1dea40ec72b1039407633a866f0559406e06a80d10045406600a84f503e9405e27d801b042136166c283f907ea35ba6c2cd8508023b927f9c0351fe613bc0fa50158a723ee40078212a027057c0c6501182ee03240e741af8dde12fc80583c70faa1f5c41e88350fca1f3426881af0865403e377848f200640360eb87f1031a1cfe3c7873ea017059c33683c708d5402633a830289ab12ec26a4351806e0d42803c7e9104b209c41250038976075c24784d0986331d460f8183186130768018c1d030e06246054c1d985e060c60e50058a721582801cc29182606146394fcb8a463f2a798cd931dea0fdc798500186920d0c2134fff8912123c59d4ffd868e16042814ffb806a014c03c4ff98ade021c276823f0ff61d863c687609fef04241f44ff58a823fce02982129fe3131426383e28a83150429e86e2853b07bc14e43e7869204241f34fef8cea0c127f6c34907cd1c563f187149fd70d1429b83609fd305b40d34fe78b0202741274cd183c20cc2663ccd1198e095c67e4cd184be094c6684def84ba37ba7f2c2751fc716c42d685029fc33f8477683691db11d5e12d87569fc30dac1b38f089fbf33940a88cb09fbb1bec19b4fdb85ae08527eccf6f0e2d3f5e36e86d50cb53f5637486969fa700b47e74fd183da02341204fcf8a1e0d323abc50f0ade0cec0f68087005a09043ab834c8f2f1f8c3cb472b8fc61caa7e6c2e10be51cb63c6872c9f97010c0fa4fc9822e0b0a7aec5431eb93f1e37b86bc9f8b1bec0f48334864b0c947e1c6f70669134e25d86f109a53f060f283348ffb14343fe4fbf9f661bcc3714fbd811a08fa3b6c82d0ed93eee08983ea859f0cac1674fb98a3207d27dbc03b03e93ed63f38739906a1ce27d9c6710cde140a7d8c6f9066d3ebe0b0846c8fdb1fbc3f64fad8072040c01141ab819a079407941a9835207040d54e2389da388c2c94fab880203ec0914fa1813213ec27b825102e2008a389c82f0e2511162228fa08cbb3e9c6304445888a31842918fa68cb3197436b86589f530e2c7334fa786d6399a37fc68b0b25111637f852308893e9627a84ef06c13e8e2768e23900620b43f94bb18b7e163a403c0db00f51c162b6858e8dff2ec427a80350046148c73385211d2214147d18ce5005a3e9c37f833b1f220d346a883f502123a0237fc51d1d1e13d401a802301ea3a4428284f10f221e4c37f87050eda201c7d282af1c4607bc2e4829f05ca093c6f0856f04b6163a7d2c51d1d1e3a4472c8fa50d1a16427d3c51d0b7e3a3a7d2ce590a3a097c7474fa3976200d47c94f9d86ca399a7ccc7931f2b208440341a1834203ac05d4bb180aa39c41b285231ccd1d5e7ce8756888b111473347098e12206c2fa47ab8c66052416b4445888a3e6473b44459f422ec422287910dfe1eac19d84ef010a007c00b83651ce20d841d3837b0ada14747474bb1805a00a45d84445888a14847484445867614141a683ed1f220fec1fa8d511d163a042228fa31ce12ec66308f9519c9111600f84f3003a0fa40bb83e709de005c0088bb106c2111406981cf033e04c27d1c3651f4314647464f9f8f563e7641687909f3703846304f9989de007c00b85191d1a0d9473883b106c13e5e00b801100f53e5600b80111f2703b403d4f918a2200bc200834c9f1f0fe407e81229f1b18cc0a484489f17075c0df84d10e8220f43f24729901e1ca27c4c7ab105a1c5a7c3c6470c9a1b8a7c2c18501613e0e3218f818e661fbc4154f7f838a070c13c86e105b13df619581390c360b443218f7b8ef220f44114083812602ea040c083001e02027bcc55f0b2b192c32986e28b23165427085909eef15b42c94f759a8e0af46ac4f73857a0abc6a241058cfa0c0a081c1050206073a3aac76d105a205a360c4c90b660ee235fc6bf0daa1b02388c7110ea93dc641687aa8f371bfc3cd4f6f905a1d5a3fec68d0b251f1638487c48e031c043fe47738e121dca3cec7010f393db63d788210f851d363a6882f0edd3dae386875e9ed3164c7b3c7ab105a200a7b2c82f0e991ece28c85230a3a3bda386c70d0f653d8e3a6882f0eb13d86376863e9ebf10643b8474b905a1d2a3b8c34306a11d6e3b888210eb51c8e40a8722828f050c0a38022828305140a080229ebb017c1094f5b83c20cd27acc783107a20c27abc07500ee008a6f7c26104aa37ba7aac6db0db20d141a383b89ea707140e581a69ea30d941b58c869e9f1b547a6c16d06093d2e02b805b039d) (q (ReplayFast.packedGroup 6 0x9942c58b3916522ccc8128a1f891612245964695948a287c5208a39144a28c42c5832b0c36059c2f584bd0cda0bdc3c1878510621fec34a85a1163d434654b8abf1576283c5458ab5065219b482d861b097a1e143fd85a1156f0ef455045699536284c2b48ab6a06b075c0b08485160b40d48144ae18922416c0c7816115c128765118a1d216a28824efc1d70922210c3f287e70f061ce482d818f02c2277a4f2c9f1135e27942b4c1d70ad12bd606681e50356434484c83370db23fcc13c4827968a27d44138af495c70b7c58249e1960627844138ae2a1b70b7c09c861b05a1209e2a88826a1b33c1c77583651e6d435e0c38189196143567578ea306ca3b1a868c1ab217e03348684a0d941a2ae42428a14941b120c2488a0ca1a73f9c23e809902e6093c27f8022a1a31b6413c90cf80a6433601a807e9f3b3a347ce8e70a197052422650c9890626ba863c1db02b1431630c863e960b04e458250c3822204340e750c194d229c482d8a00a17f079419b504f8022005c03f4b058dde29b60ed904e87bb03340f290b9217a2d1c18a8b050cce0c84521815f157a0c2c066893b046e024c7f3824f05ee41342bf878316860a2c418858b0dd229b434c820308fe122c24980b516762cac01183dd08e942f61918fc2a177079406690b984ee1b6419b50b7807602ea855c323066541c60369070817312d405c90ab004542d6378858b0cca120c34c50978af209327f4c4b103c63fa22b4c15f0cda121417b9097031d159e2b384ef0ad142762d9909ca16701b40ac50b18afe093a3bec6650d311cce399877ca15f00cc03d50ad8f7a1faa855c1690252068a854c48d03b63eba853c14908954296147828d14bd3ebe8148faf0d2d3ef63758fbca147406c13c50a186920d1c23b509f8dbe09e284ec0d904f1426e1c3817708f5414682887ba95ff199c3328afea1330cdc36b86d921191cfe39f818ea12f1cf43c450958e621c92849c73f0d2d424601c80baa11f0ca43c1870f05ea04cc14c82d6a113128436c86d501b20e0413c83b908ea08141019088a11b080413c81cd05b1422e2a1805f06c542261ea8362a023036480850878156421639087988e171c2c3af50838b660f0a840c7af0e0541fe03181f720fb151c11a507b9f5e40a283cc53f06c541de20f8770a0eb1f5c3f34707826e04d414e87730e0d41660af9058a0e705a40b58022a0b30c4482c5071827205627e1c1e51f85069e0b781a682b71354810815aa0df1c84406506d8c561b8a835c5a9075941a636c8278a0cf1c343a2506580aa01ea831c7e920c31e941b7505f83aa210c82ec3110b4d416e0af90598cce0bda82bc5790495415628f87708f4f1e9c3f5505384720bda828c7cf086940e605e81b52071413e26a902102b102e605c812d0345413613982790b5a093a825c14105b1412606383aea08f19fc23e483986aa188409f84348b4f199c0af832909221bac0eb84bb0fca1f9c3c1873910360bdc17a818d031e1a6434b883d010e15bc2e480fb0b1e200c7b7876d0e9208fc14e861f0b4e1fd22cfc76d0e920a7430f859f0fe91cfe39f8838a08b014c108504382de11ea820c5a1075940fe0b0848b0cca11b281ec1790cfe11ea81dc11d031940e617b823704ed40de0668276a06b3ed40c750338a2a1592818c15f031d40be2d08355075d40b61aa836ea04b058433283c708d540462d98276a0171f143ca4ff98f8240927e7c66508d53ef681486991f5f206c3f34fab8f2e1d123b0c7610e8d3e2e3fa87e49f0b078419b4f7d809e01440e74f738e161d122b0c5130ac1211e0df87f880f300c405d801700f1211633287e290871bac420c491205120fe04180bb01a209ca3c5c78b0fe120f634b850d0d3120d60f68ff8906712ec7c541af8c3206ba417cd851de1134637784d0905b00ac7c2482785be3df237fc50d0dfd13162629010904312f4805481586763f3a3f7c5711f791f8e25e8fae834300c40d047d9805e3eaa3c7c2bb1ee509060f68240847f07b411f437f867e0dfa168c32b05a107fe0f581fe83f707ac0fd41fd83d607f21bdc33f06f50b3619582cc85e70ca4179429f83de0a7a1a6c33b06990f461a083d086b70cf41ad43cd86820f321e7c341079d11b625e846c875b13041d647418f1e1d023c5c78f0f151dfe3c7877e8e6b1e3c39a41bf8fde06fa39ec7ef0e791efe3f787be8f1b1fbc3ec47338fde1cca006c78d00191c863c687208eef1e343bb470b8fc61c2a38fc7e30e3d1f1e3f187c69027205440947bd902a1ef23d3c8150f4d1d9640a87648f9f209c3e747a5904e1e92080c8350201206e41a88328faf20d43eb4785906a1e123b1c8350ec51fd641e87f48e1f20f438747d5907a1f523e5c83d0f951ede41e87b68f0720f43c14779907a1de2407c80f10351f7e40787de8f03203c3c047dd90421f723d7c8210f5d1dae410876a8e37208438d4769905e1da23a4c82d0e911bf641686fc8f8320b43e046d390861b4a41dc8470da51fee41f86d28ff3211436947f790821b4a3fac83b0da513b63fb84ec8fe71fd427647498fe613b23a3c7fb09d91d163fc84ec837f1d1c0df47418e9206fa392c745037d1c3e3a081be82031c94080400d8e1e0032385c70b00191c1e383800c8e071c0c00646fd8dfa0032815c3b107110bc619482f085eb) (ReplayFast.packedGroup 6 0x462e411863ea28309c4125511992aa25bc188897c9fe30d048a0481d87f2207241acff122311d8619f876084b7096c41a50fd8a1243f236dc21d0db5440610f9100a1931b9c864477f83ae1dfa854c6eb215141c60ec9070a2db14cc8b6515f83ae457a8aac48522a944161f99104a31300b41a651878a1e3dda50fc485143d134625d84d0a307096c8c15181846246028b3c14522cd432e31990caa237147c88d49df8622277a59bc409166d210e0eb88429fa70cec7e947ef83da1fba8bcc03522f146162df8a5ca307021c2b7823ea14f18cc85351818a2a1944802517f8a6614d437142cf8c360b3a8bec093011e09da8bdd029215a0eba8bcc2331f7145de0b78478a2eb00dc03d517389f613d42af517180ba0d7a8b7c1c90386068a8b6c5730a26140a8b5c53b06c145a602c81cea2cf081c16c516583be032c0e7516387f610046c844c98a5607f2067c4c9019e073a8b0c3450a863eca865d0cb0292101c225515f890a40a2441c8830a0545763ee87c2a2b7123c6c445ab8b56140a37dc1e90df6130a8acc093049d455e3068658a2ab05848a8515383ae06328a8c1d7031d431637790c4a29f172414e510581fa44128a6c7c107a128be5178a30a2971bbc81a511788ca445c87c5149806a08b40fa514787da41aa7f8c4071fe14516029822d2199450e1fc85f2a27b024c12646db8a5609a416381fa838f1b6c0e38336967f16fc59f4a49a27a29228a0c0ff0ba2022a89fc189015d44f659f8485168944ee07f829ea10b0d3484280aea2731a0c25c51378a56011c11181fca26b15e412751338af2166a3fbc63d104a1fda40ec5c7103a3e3a898c1db0dde40a4897d0070c8544b67cf8814a25715b43e187c50f5e1e541be8003102944a602386fc8e131c243ca5127880a0d4287dc25b21f50fae27e83eaa21302742c08388886300bc8848f90885f10c421783ab0752211a4fac0170175207640e85f493e30b5c16c82a50412140a4d3c9a713ea27b424889f093eb121424589f4a21344243cc512581b60f0a891c26903f93fc62eb8ff0a24304241f24fa586923e9288fc05506bd28d6375869c935b1bd425889ac945f28d42418a2ea23b15b47ccc50f1f31173e2e78667053d432625d848d0bd61344803863e93530c747f749a7934e43244d4511b881a0d4288cd0c3080e3fb288bc4eb07a544562e685d105e92c1e58391138f8e1dd2888c67308e9443e04480aaa21b05bc23e510b88c2189c22c437b811215b41bd51098e5a0482873c63321953da6044856d1ed20dea7f4c31f1fd12c1e07f85d107a52c0687387f89453002c14f474796022c1c2428a288e53203c404408b853e1ddc3a3404b82461ca43ca834c801b07ac045804b0019441e0848130a20b11941e9458f8ade163a7ccc34d1f32163a881c5130abd4406023815100e50a4e1348292a1ff0fd42f950fd8c7617ca87dc56f0dfd43e6044846506f943de2eb8feca1eb1a2c7bb50f38ca2157a3b0c5710ec23eea878c00f03e9438e12590e304911f463de87d0a1df3e040ab50ed901e17ca875c087015543a62b8837aa1cf130406381bea1cb150c02f8214a1c713dc00b8214a1c310dc86fc05506c54376046857106f9434604480aea17310dc83bc4d708b13e4e02a8f928bbf175c30841138226177c156506b8086148c3b8505b82a225227e6c5c901f6416c14e87750eda1cac40b8fcd0241416e16d82dd024220742f94bb18a0e2ec2812c6ff20de02ba7d7c087015d2bc60208af09f5b145c3b84f318126092259bc43707cd2cce21b853706c52c862e880ff07a12bd628f841706a12bc628f907695db01043b84aeb8a3e0d42573c5c90be52b8619486670fe928963338698943b031c83549fb82f219fc23c49e58dd63eba0adc1db00da056a4f0c0c90196008a4efc15f0cce0bd24d6c1e3098526960ea87e50fd61c3c391817f01c520e60ee84d4904f07947d84787862608e482d426583ca033413290b88eff12440c74569862a0cc2132c1e515ea024c132856906611d960ed876389aa436c34ac77f0fe10a8e0a0802305460b5a2b4c315049e0f762788fb684cb2bd485e80cd03ca426419b8fdd06621b9436b86d50db21b6c37c8321062a09e40fb820504060f743b280b50126093c27f856904ca076c1de830b0142008c34a839d0732430c1b082bd08521184223876309aa1fa43bd90db15d62bc45768ae7035f12040d74763949640d45a0456981263eb2132c0b503b6024c12783bd09fe0c2c11b80a100461a541ce839921860d8415e842908c2111c13284d50fd21f943f3877b0f061ce440d90db15c22874502426583b615a426a87e90fce1f3c3b182650b162cdc590883915ed1d961ee8af5012607941988315019a0cdc36c827904060c8418586f90db61b5411b80a1217a07c43b28695135a277c4fd476581260c5412784ff06420c2c11b80a103e20af415d80230d2a0e741cc90c313ca10a44ef89a5134e17ac2408f3087bb2bd404981e5066e0cc406686d904f20c5410186db0daa0f7405a8695849e13fc01190c321a50f760f283370df20cc47ee8af507ba024c19080cd0db209e41028315049e0ef427f820303ee0c2c36d86d70dca426411b80a1217a434405a839d0732008c1b0810321860af4214869513c2209c230905b088e1e243c387650f1a))) (q (ReplayFast.packedGroup 6 0x1fa4412828305be186c57180630ec607dc83e8642856316bc2d541918d8a1b643dd922705623ec40f481d103c20ccc828830b0de248b4247811d20061fa43f387310e72454c0c8815f0366055418a80e112dd48b6501828712a90ac67ee86c50db21eec82881db244e46c4916845b245e1b1491386d90f7646c437083370666070c0f0830b05ae0c8c18a82b3056246b42f590a91b1e199c08e8a06a45b1b148d892270db241440ed922d245f1ecc16f861b219242ac8d6522d8d8a46c491386d90dc2052416b833306160c8c15091ad0bd642a4333922b94ea48a6143896ea44f29e41438970a44b3f7455d522385520c12910c48f023a133c8108154a43f36342df8d8a83d307a47d8521d82da26a284cc349068a230487388b6888f0d241a284469eff42641008f7ea0ff1d94571907f0161486e43b8502a433234c28148c7918e140a817c7bf205d485e24d8474a1071b6437085fd0ca905660ed920502b21fa2811c1db023a408c80146c584ca3f7484145578aa2155a322c1470895190632286c50c81485618a8a50a4270c541994fcd9f9a2b02908c4a508f544be377912ea2a34544267520f88fa0724226520383b604e4901520d8e72454a1d7c0c7027f04fc1d747858f0a1d0a83dd07b14490ebe1aa8621075d482622f920908c1482e202844ca4130f5487350efa1de18fa903c2f90495481637784d4a407408c2674bb588060e9251ac1d30dce124483d8a3493672ed414582811365480609f8432a3f347e450051ff94e20a244ce415982721cc44128159045202c28fecabd05be2a2a806d00d205147ee8df8ac0a3e747cc55d51f994220a244ac51f7932e0a2455d49679f9a0a2c4b351f59f6a40a28a8cfb522a129be5378289133547ce4cb827f15ad47c64ac827f1431167e2a8859ea3df1b643708654a36346c44c4c281051a26223d9c7b323db0a04146897ea0a34144146828714f941464c2828112ed0ebe82883aea3d70f0455d44ab895610aa8f4c1db2349479e09c8a6ca3bf04ec8ef51e5854226a28f1c139059d40c60eb830d206140d623d847502e63fb24f7c9f3135640d44f751e18dde1d920fcc51d03f1477e1aa86190869477637884d4a3b715448d24fe183720eba645cfe119154766081814a9c0b0da470240b5816a05028ebc61b05be190a8d2c6f1234a13528eac6910d1a3a5a8e9c6850fe9474623083d508bd473e298835aa39b021c273823ea397052416c4c0d981a332c1b48ccea38f34848e38d069a1f348461083691a1d3c4e6518ef706ce3c4a8e4ce1f189a0dac6fc477d8db242fa39fc1610e7e1df28e3c3651a1d46a63bd82ce92a73f741e147cb8f960a2c8d447cb92a60a344fe428384fa1f2c52e8979050629fa8e2c36101aa09ca8e1c46108be100c22651c182e23d5a8dfcadb04fe266a4b3c967051a29ba8dec2e1129d36ae15782d698cb33b41308e9c982331941308c1119d20dac66e4cc584c2095c66241f983f207cc36c90bf1fba420c13e4c379b56318c10e8c369b5708a410d8daa98cb319474c51a195ba09fc4ce419981220662533c0510899257e2a88a6684fb09f414682810516257a7c1c05f04213d4630d8f8320e1329606891bc991732647a88c7c92cb322c6528365190909f68d0896504fa261a8d0c27f051229928cac94f04fe276a8b1c05d087e0d8a8a0cd7322c6365a176c31506462a641768ac2a0c3186c09c8846a05b1bbc7b1c1db09a927d600789f49c4f0a3c4b84199833202ea3e5c7cb050a0a3c4b54bb5936e0a144d848119ec607f23e5c95d050e29323ddc949050e26da3d9ca73050e25b2038c95d00e225223d3d0610f751e8e1aa902d086a1f2c3d145a78f4e13522cfc6ed1021141617e824e83f34684290851903f22324465830b0db21b8418a8323064219547ee833715322b0c5088ac11576074437382ed8b4e21020fcd1950f66468436c83370386074485f8fdd0a32148437086550a460c2c0f982bb055e0c541918fcd05ae167c0fc8bb312920a3c4d841f98b0e13c4282859d1d3639ac6aa8e2705da179419d802f1f2207bc07d9141049e1e446d580850eda1d2437e81f905392ece16f82e1149d0bb65d98e9b176a39ac6aa8e2705da3792897c1d7225d46f60498272a14b408c26a4fcda14a25ea3d9d1a1232a146429086e10db219547a487b30a0a07cc36c86e1066e070c74c82bb055e365472782d7005e10047e691bb949e297c16f89b0a32b46540f986d90a32148437086551582155e2ab8a5ca37307340794edf86d20dac76f51b788aa0f0a8cac6d9217e146429081f3232946d631d8f40a367135c1e151958dc21b6432a9194a36325ec8d7c287150146b6541828712f946ae00e80baa32b4654147855312f544be89784d4a3530a3c4aa51a78fda1332058c61b0c8502b6058800301593eae7d58f908fb301547f5459f94c20a3c4be42ed81f617242b781ed0b821004017833b0d161a147c887910f321db42cf87490e5a453c14f87e50e6e187c3ec812105da40a43fc8139031e06fc06e89769023186c2e18643104a20428d2c7eb1026170a632ce6d06d631928d1c2710b69468636c8332a33f465452e519d8382072c079519b80aa0d828ccc5c901f60a7a8cbc3b522d546562a88a5ea3270dac68351918246002c057518f83be03ca8c6c0fb229d) (q (ReplayFast.packedGroup 6 0x125a950c4bd097e03f41e7529f86f24a767b887daa5370424011429d8ba20a7294cc6f706651c962b6837c81ef03e407b80fb0e494a5e31486e2a527017c9495295864e1afa7a5c6270ca937c67a58214988737c46fb83691885342e6818d0b06ca3452949c54306c14a46317844aa1630bfc858528f89ee13c42b2528d84ea09dc06a82128bb717742ed86e28ba717542e986e2a517172407f914f22260f42944c665090e1a4a943c1270256406a311c6250c46140a942c6f91f094a0e8878f8906f54a067ee845ea167076485948398de220e293fc627089549f61ae86b924f714fc3715279a2fe157a791d08b04f216cc35c40538046406c02982789d430d1c1a183a48fa73c8c7a284651e691efe7508ec106d631ba21ac7d30f7e10d293bc5390abd49d627c855ea4e714dc2af52718b461fd2937c4f900b149b627784f70b3504960ea8313014e1cfa08fc4b30d7d00160928005023d49ae29b8562a4d314cc879526796722d142458a40a203009c88051a38af6468a855c6f72155478e16f91e2a09316a48244f7b8cf23dea8e5c63323953e0e2a18f82885f1304217408b83de022a383c1390e0d299e02a8a66a4cb0154028844d08bd498e10c82271b7d4986009801900fd497e00d807ea4bb00d492a45b58a6616d292dc34d24b3125492bc7dd0f25495628e81f48a7b14f4107465d8cba3a328d1c53d2345494e28c8562a4a313ac2f7524f949e296c4d88ae314bd305e60b8365183d49361b583671e29492e307860708c143a604690e8a38347043af4f73809a3dca924cd491ab20fd46a751078812441a732ce6508020fdc7444e659cde0fe47324c518b8e17246284c85990a30ac61683f518693216642840107ee3252642cc8507f231ea923c533248b144c2b15243a1ce117a920cda71d1a088c630523f98ee48f6768836b1d5145460eb9150a15b42b450e523b83e2008a905c4612416117a8add0c307c90b3630d82cc9a1b0d9c6865009823a456a05ac0b301691dd680487751fdd48e620a8460a46f11841ec845e8f17210c3c59058a46b17ac24689e4a46701340ff414d829a1c3a918c12f086540ee249903a90831b9c42047a380da154430c813b0f4548be25f8619108d3d1e7a084d71e8d2b4e1438ad2a45b206c34946b7893a1ada915c05908991a163fa86850c79403e150900f0609473e02691cea44f00c403d517b8dd645ea906c39d0df53306660826919990a9615285e0a277172489d51c18e3e02aa8a8c15f22a141ee248907a82eb05d48e05205845a0b622d3c5a706dd47fe0658060a3f73a3c2df8e8ca2cf459c1514f079dd6325c1b38f06a3f337041348e1a9b7b385c1348dbca3eb3b1c751836b18e146e628b83408d7314ec1ae4645838646e22ffc6df0db217fc35c4447888e19128f9c52b1b7547c677a8f4506ca3c4264fc551193e3c3c1b38ef29fc3024404781ce80b301641b044358c320d547f08434a36315ec12650318132073a362c77d0d89403e0e482d6a00f00740984f599a7234ec31d8d2a8f13199c18790a88d8b1b14803819104fe0a044a7473d89221e1c7ac878904c21cf481846c58d8a401c0c8894b051a276a7acc3130f0e3d6451250078d8a401c80791faa3530c8c7e2500f9fba403c8d490070d8a1b6485f91f2a353064480386c50db246a47c290bf23e146a68d490070db242fc37781db032209fc36c899d092240a419987e5062a1e0c3c3898ea35b12140b08832a3531b6485586d9217e401c36281910db20cdc0f091f10db20ccc19b81d103220c2c56b8add130e1bbc053831520fe057c567507f892247d43bf507d84ae333a803c6c50db242fc8d890071fba4142803d007201f1b64855500783b6064414682811316064414682810db2401c7c28956a00f06442c586ed051a0a0436c8313092240a43f3833310360c545128980a007005c06a904c9bdf0e7c0d542f183ae057c8ee878b05e1379e01d80829bb3376412f82531bcd37666ec82571cbd331e6f78cc69ef70c6c1548f4c94df0474807462185be18824b4c85d05be213a3e5c7cb23f1259e4b38a6e8e2b47fc145828d12d10bb6259845883231df40c889c70e2a1b644bc81d91f6207a40f08abb06660bb43758323158529ee247811d03b201b426792210fce06cc90649739ef602c2460c3df0bc11c567ee87148f670d241a290e71181051616b82d5028a08423bac17504991c968d487248ec70d241a38475118518860ed9205200e188238ac1911582064455d86d906660cdc0f081d10dde064417646218dde41fa176c30b1192232c1768a108b9b070419a45af8c322b822d5c7150ee913562b9859a886712d40d443599aa2135c6a943418a66157a0c8c77d0d8a06443b187b283231b1436c87bb14f625cc09d85ab1f6207440f4905103221bc426a87eb10261f943c187e90f9e12ec0f0922d0666167419586210fea10cc21a85cd0c1a0c8c2d7834101fe0d648f791ad03de151c33386630b86162404547638d8a1b642d58fb103a207a482886f109aa1f943c181e1245a0ccc0e186e10ec60b5a53dc6d90b56064437084510c1a195a2d5cfdd0b5525ce53d828712e516ae36291b10dda1b643dd86e120a2076c26a87e50f0616ac3d983370666070c0f082d7245a1d8e14c85af86460c548d689df245516ae0ed86ed09aa) (ReplayFast.packedGroup 6 0xc340c686690cd721bc2598863023a213a334c58b144901c603888588c3f2174873886480e301c442f83290de211fc924885103ae3c9c43090290fce206c39c87ed0fca1684260826706720a2c4298f7f10ba187c30d886f0ff21294336886680e31bc423f924910a2075c793886120521fb42d084c110b219a414588531efe01c442e466986920d1c823886705ca11fc332866b0cd221bc37b83190eca17348f2476590ba1bc40eb90290fd220943bd8339109e25a4901876523ae478c08c852b0a9a022a2cfc6ef09990b3e435855110c21684260834506923b741aa886521ce217430d832b0aa21bb400d8343002a0d141a3834912d2213c03d859f23ae04e464f88230ef21fd4167865f0d0e0a6423a886f1fde219c336885e9dbb0d0c1a283491e1e3b741f78f04a687214499588669d4349247505341a68224ec378893ea6831bb437789388f47250448c8943111a1e8c497442386860d240978422a67f25044858919126e250c44688fd0b421bb419481670982030c33681d920c14cf61278274a6734ce449e4ea19d42007c00a80baa66f224c873889a9d434cdc75084f509fe166a99dc1c10daa0cd299cc485126d4cde1918f271f8a0f0a888c3470692444299ad0ab0b353fbe37b83190b9a3fba999d333091612444985333913e120c44e5331a662124c248891ea6632264246889e985730ac44c449f893e4caa997c31114494aee1a383490ce64aea996c4a726553c9e2d98345068e03641dc4f03816e06a2648c345069232441b28f0307ee35f2648cf2f07ee364263fcf271dd60fd479d4c7b86860d247938eeb07ee3622615c87500360d0c00a885100f601b46168c2b18fe0fdc6174c2b87e60fbc6154c2d86860d246168c9107fa31ea995c16f21413b6e1a183451de631fc1b48edaa64f4c9c44c5329868a0d1c2ce85a107722432993d32709ea13fc1a18347074a0c942cd5327816e4c964318921051a22fa98ec345068e0304061931ca6470d141a4813902764c7a990c0d90d813d3e7a78f5aa63f23c4873891aa63b243436088dca637357c6b284651ac14c6631482d7262f070c7d8531582d2049c0d2531383c20c840d2469583b6210434a91e2a2d742748b58278a6231b8c238930a8d471aac35186e2a61f0ef4949530d8c161962985c5db07d11e9e3d390488b4f1bc42a885a6a613075c242900ca19b015486653078922075c7de5305877a466a86fc53f0c4e437a981c5730aea1b8a976c13905be431a7e6d2ed0669259e4b38fcca6031b5c19b52ff9fc6140c2bc8276a5fb071436c8276a5f7175c1f446058dc21b6432d45f98bf2181428152f9838a09da8dad1b51e7911be37c846ea5ef1b5418352f59b1a10047a052f384ae09a42b784c9000e08fa978c2611a29421e7e9802d210d4bbe0fc84d4a5cf15e497352ed838a09e2975cda704d23782974c5c9053d28a616082bd1ac509061738a2904814b9e89a824b012e09e2972c0cd04f1418e01a807a89a705842694759a0c64772038c32b0c361fe2037c07100de01b44d842958eb21da414a4293843a16fc1308fe90eb21da414952e387624a4a94dc4f909e6157a3a1c1010e8544fe1d88360a0eb0b7c2cf506d82be0c440c7473f89161cfa269c1d7090a134c83a846a9e6f3cdc2df8f389fd309a48c149f7811244fa4a8c3fb2311131e263906c8acb13e427985648eff1dfc13289508eff27dc14689c88c3f1e0c248866702be41641888ae1144a20f43bf861d0c3e096a4f5c033253526fe19581390e811af633a86f51fd20c7c1cf86bc88db40a483a846c929b27ac4a689be93a71be4199494d93a60a344a652e1843e088c32152238cf2488a7e3c6751f8d274e4e989be8ac349b42b049d393d60a0413289d2a4930c8466850318492025c818446f8c52196a1f1c46f07c539967329248853b03fc14e413f8b4204fa96fc55b0aba140a8ecd1d9039d4b76287850b0a223d2296dc50b0a223cfa786cf0d1db14b6627b84f10abd4b5e8538f8323954b5631482d6a5a7038405547d987621f62819c65120650ebe2d483aea5a300fc7dc52cf845e4b3629c85629ee707ac7b94f0d9e1a0fd47804e418b8e0f4a6a0ce411a8a0fd46a04e4188020fdc7204811902208fa965c49103ae2792410c48710414b260e183368f9b1f5c3e646098c1217ec2814b0583ae2c12963c53706b905de2528b1682e705dc0b94b8397822edc1fe8b82a58b0af415b8304a2ef0794198467f8baa175c8bb417982f219fc18252c397da0fdc5e8458f9006163a849c493212640ea960c5150c2105ce0b98022a57f27b47a8c2df1ea14af62548b0ca08f05e482352bb894a11d233bc6770cf6140a95cc4c1097a12ec58b844f1619401e0089006a56f14d43158502a56b01042078770a5670fec5f852b180664192956c1850f6243863ef8496807b00f43b84571886e2f521bfcb73255a2dbc5a584f921c1023626084bd011a15c41bf50e1a1c22dd294ed2a9253a4aaa957c01902614a9e26084bd254d4ab65b98b6316de2cdc5ba52ab897a12ec95543cd897a12fc2e383cca2bb12f425f85c707e24ab48ae83cca55b12f425d868b07e21252805c4bd097e0fd42e3900b10294aae3458494a017402c1e652a9898212f42b68376a54f02241bc4f6d9eda4a82952c1852542457424b52a3830a)))) (q (q (ReplayFast.packedGroup 6 0x178c00f84ff18f621f444a890503b605848af80710fce094439c881b1a6e062c3ab892298f7132c43b801f09fe01c41288d3705ce0adc6a14a29868e0d24850933b08e924ae189830f1129248e34988d38cce199448248bf865a22a603888e2905f0d54824481f9262411c48347818b42168c3b7c9131e4e238a3b1c4b5096622923adc5a312291d3631486568d5f14442e4829d0eee207c87f423b858e1dbc14e41fb85c645e43b18659105e22a40fd874d0c761abc15d875b0f0208ea3a6c1fb115220bc3b182e3203208b41a48f2d0f02370a0fdc8a9105e1d3417191790ec64b6c80c822d068a0d247948f091b7e14c40fd48a9905e0b8c8bc87630cb222a415d82af0d5e392431d8e44915322a441782e322f21d8c32c8ec71d9638ac31d82b50d5d22a603e84f5003e13fc12f825300e2093494c859b1c3520be171917906860d147ce480780e223723b1c74d05c645e41a287631d1a0d947384763857a406410b82e322f20d143ad876304760b1c3c0829d1e121dbe3b78f6512d108ee171807d203208b400f8dad04be094c6e0823b1b3d1e063a6850b0a5607ea3b1c07d057a0adc00f8e2b04be094c723823b1ba507ee16381fa8eb701f400f83491d7a097c1298f2b1c2208ee038909683f707ac03e9019042e007c27f8339068a174414e876f0ee63d94276896903f608ec133824d1bfd1d361719019045a085c8bc8343068a0d2476c8ee51dda399c6da8529009a1d6c15b8e31058e0a743a681fe8eb70b8c03e83431cce45e47768ef10cb218ec35782bb1d46097c12e8eef073e340a357c93f2002248a03ec2e3068601f480c82331dda399c3578ef10cb218ec46946af857a1aba03ed019068a0d1c03e8efd05c608cc1b28f1a8d5f45dc1e5c82f10b101f617187811a160f2c03e86af1a1600b43cc8721011220bc05546af991a462203ec07d09ea13fc2cd82c11a160284357869f0c1e24ac3b188bf111e122463d43cb85c601f427a84ff191e08cc96d82bd2532166a1e4c0ff05ce0a7c3ad8fba80fb01f42878a2880fb0b8c00d8015145201f4119822d100e15b46858089005a0ce41a2834901564a0c38b87211ee21e64406872523122ec47948f091b7e0f241e583571ee501f66858089005a0b8c280801b09ea13ec00a807d01b602ac3908799101a46248c383ed0d06158c64682bd11521842514c3451e160b8c1b28f3d0f0308cc3c048a9869228a464383f711523af2643c343190d28a64548a289a17342c647482f905e2332685c2e30466006c00a807b05c60d0c1a280ed1a15323e171801524bd32361a1834506923c341b28f2907ea3cfa643c8a91d4531f603d82e298a71be47e0482f850e01c445842e386860b8c1a2917319150b8e1a182e311523a8c1a182e31cce31f41a482bb057a35bc41784271d4122ae375907e85c70d241a282e306ce3c041a18c8b22e639c44548eaf115635ec0a883f711020af421348ab85c60d9c1a28343191645cc45482bb1d5d22a618589d28f0313d427d856285c70d141a18c8b09ea13ec17182170ac50b8e1a28c870686322c1a482e3045e323c80b90e71e4e22ac1aa88a885c7314c1a28c87187625a43a883450686322c63091730c6e1e041714c53991a0b141a283431916323c1a28c5306ce38e473882c71b75314e6298c61058e30ea647c01b09f608bc1094c8d858a14040108343068a0d1c1a482ad208e3c141b38c8f191a0abc15b82b52002321448e84651fba492494c84b91e0d3c161a28c8706860d2415b82b520023c347388d7b1d4305444404d85868e0d2436a86f708ea24da512c46521b925a62989232927f0d0c1a4892d9b0a3bc46c783f71e5924ae15e82c1035123ce873892c917b23f4873892e90a711fc248848326851ece80c81e5099e1f943db8071217e1b5c36a87b3209223b447588e90b42476c2c588b08f6701c43d9884591d624fc14088d28f670d54265934109ea13ec2af84cf00e20d141a48331117a2114873892b11be0a043d9484586161f943ea84bb00e2006c27d8345068e0d2410a823500c6289442289690b52214c479920f11e9214e3f683470692186c16f87f9111a221444486670502214a4b4c87915c6235a422c161261225a441980c7075621144764a2586560cb446b49698a0213d427f84fb068a0d24099814f089a220a45ec4cb268213d427d855f00360d0c1a2834706923e7422f90e7089a085409981c9046a11f40318a6d10f2221419680c7235922de30786be90ef4ccc99c88a4893b1274888473788b2442c226407184ca3a8439b8070862f0c5c7a7407180e24924450828d111d219692488928e6f3a84855873690bb4c0416b473780e20754793850109ea13fc27d8737117a235426080c320323dfc45b8fdd118e210c3f8885d137e21da42ec347069205840af88c310a7411c45d4851910a411c43e473780e211fc79390191efe0a340538347069224544a088f906261cdc49990471fba242449c8667260e095c3c547378656030c26081d502c2063c39b870f027222223bcc345069204e409d876591ee19ae873892880e301c47ee886880e301c44354669838a0cda038d24910a2075c23f86f120521f9c39c881b00e221b437c88590cd2217c335830b066519ae1a48347208e219c0b081d708fe063485a866a8cd31bc40eb847f02be) (q (ReplayFast.packedGroup 6 0x241418a801f09fe0cc4199824d03824bda136c3112025059624886eb03ae40a43f3873906860d1c1a484a10852428423a811702ba070436a85cf0319058e0b0866509221bac0eb90290fce206c0b1831320fe098434c416389221994375816102ca124437581d720521fb425d816284470d141a488ef21ce243a0c5c3450692187a0b1c07102c623320b2c07111d60cb40b280c70182245c1de886c82cb075c81487f109760d141a48833137e04ec47988fa82c722c419685a30ff2186430d909881f3053c02280f9109e12440eb83bd0f6621fa07cc07110f20a1c444404581fe0d0c1a4804502c621d2022c0ff06860d2402281631145011602287310fd240b2022c14f01fe01141a2834921ce132c22f81fa808b011416f8864808b076c3758343069203e4214847f20521fa4412804525da12d444940f9822e04bc0ab8139112501160ed86eb09760ce41a183490ef6011407c81650272186c8f191d721b6055c31f81ef01f61424111852b008e045c0138f8f08521c9c23f874b0eda1d2481484c904da1f942d28ae082cb0d0c1a4889302c704bc25a842881f3172c2f2863e808b1dec0ed8343068a0d2402281570272224c09780699ada0d9c6bc404583b61bac25d83ed06720d0c1a48117004e10a423f90290fca1fc402280f902461c9c3b681630316059c0b2826d109a01a437e426d8c36478c974863e82c70ce41a38349208e128c44a884b1126058c89490da808b1f5423f802707da0d1c1a48fcf0316411c25188950eae224c570864323c626fc86d826d0a4e03ec022822303fa048c395875283170d0c1a2834911ea475c1b4836b1dad053e0c58763068e0d240a7816102be24dc823890a829f22340ed89430dde062c23f90290fd220943bd873101fe0fb41a1834506920f2408b81192002106c21690e711fa0b7c8f192ed23ae153c0a785c906d20dac2fa8ed7229a205a20dc4cb08bd0f260ed86ef08fe40a43f387390fd21cc40c0815702aa454c16f8063061623f4171841505860a8446a830d1215062e44681811286076c07f84cb06860d141a484210852045c81687e90e62055c16f924311f906061a28349027604e445e40ffa49203fc4a1888d0bc622940c586ef03b612ec1a2834900e223b419681811056053c16f88fd21ce24bc09d902d0fca0f248d680bd0182031c43789191eaa42fa1e4c32d126e361485090bf02ba21bc060870e83031fb4816414f8dde0d141a4863f218a053630d88bc81ff01c407f814d0316132c1a383490d2611d443b8349068e11d41f6841b0dd6178c25d83c90616214c36b814f1116221443a8879111219948af8311065a168c3f287f50c32186c44d887a829f0c2c1a4834708ea1bac25d850109ea13fc27d81db20521f9442c8311030248640ed90290fd2209436b814f218a190431f861b113622762a888f891370d141a490e7201e240a447c3450692235c87388de829f1b5c16f814f111e236480788d6911f1b5c1968833017a031c7aa88ff201e23ba42cc8a3112222744508757065a199493848538836223c20d85e307920c2c00f84ff06220cd412688bb03820c1a349c4cb0d26428443b85e30cbe14b418586d506651d5e1a283490c32186c99b46938dbe197c36e86eb09760d141a3834902ba07240e5844d07721a4c24888751146224444d889703b60cb409d861907a51a4e0e086d50cbe178c29685cf86160cd220dc5e3003e13fc20d8071057a0adc12683c9125614be180933b0605106e37584cb09760d141a3834909224ccc43a88a3208e428423a81db112a05740e481cb0dba197c36f83290772113444b889b027618641e9807111210f4e2d48b0087930d0c1a383490a5a197c33386650cc211d44828935113a221418a8a3502323a9475b8ebf22560f4a0a6c0ff0bc612d408b814d0b9e4cac241807111c20c840d480b704fe214a0a6c1170dd605341e4902903ba076c1908f03109d0f2699586eb0fce206c989816d1246162c4698697061e24220a6d32b022e1bac28084f509fe13ec90d88c303b6199481489e50fca1fac1858723035202840ed84bb016e216408b807111624c4c19680c102ba053407140ff831603fc09783c90a5e106c2e7d32b0906230a297d32b003e13fc20d848300e22384190931302da241411c824d1a5910be49390e711e9106e15e8d6487934cac37585e3003e13fc1e4830f00e20934989816d120a21f4332848303b634dc8148259245a1f9a1e4c2b72656007c27f83470692230c2418d871b02350c2e883c91a6e01c4126418b882607ea07fc5e309960fb41a481fb0836062c18582b3085e21dc6c38d4301fe14b43328b070b9d14b696589e503b621d2217c6eb068a0d1c1a490a108ea072436e865f089a0b5c965889b112621d4451813b0c320b7c0ed90ee83171bac2658345068e0d240c58d5f1aba2e046b08d6509224ccc43a90a108ea076c0ae81c903961b7432f86df089a0ee444d842f112d062e37585e3099612ec1a18345068e0d2451488771b0e35c46c08d7d03160b942978875113a076c33290290fca1f9c40d852d0d2514be1a28d7d068e36041a18d710692361c37585e30976075c81487e90fca1f9c412881b0a5a1a4c3658665126a0d9431e452d971e1a242b6850f056e350c0f78ff10a5a14bc3fa418b8686132c43b8d710dd6) (ReplayFast.packedGroup 6 0x350471b415d808a05749958163035e247a0b1c15d01860114993932b0a4e053437386670a0213d402282230c220b94010801f09fe17ac246816300e20ab41288e4d1c3a0b9c167415d88fe149c0a686e70cce0ca4022815d0b9e247c25d82c482bb11fc253815d02c6149c0a686e70cce0ca41a283490bd606bc25d807105d6184c30d842f089a235c0b38133037e076c854902906161f9438788f9018245dc0c542eb88fe0bac25d86e70cce1692175c0710bd611fc3738667068a0d1c1a4859d05d60ee40e684cd089a1f9c36b881b0d2e0c2c7ad42eb8a9e1d6c46d42cf8d2e469c41b41af829a149c3338931097a059649c85eb0dce05920aec163029a149c0ae81af125203fc49888f7078e1f3441041af829a149c0ae85eb0a0213d427f84fb035e0b3c3c4888282bb0574293814d0dce199c194804505d5058e293814d0dce199c1948045068a0d24873815d02c60bae2e7891f058b0b1448691a70ff20ba62d48806858b3c9c1de88dd10c6248441c85a31f15058e1a2834921ce0574293814d0dce199c19482c5125203fc49888210f1a058c3fc42c5829a149c2f583450692439c16286e70cce06bc4938167059e0c3c34b883100e21e0c829888e859f011422b807c835f149c0d7814d0a4e17ac022845b110a1e2403e414d8186088c2938045068a0d2449288a5029a439c4978181127a06bc996893683030f04167414d8a4e0ca411180c3114a0ba447e82eb127a127c49b814d05ca0f0499f886e829b12f40a68f2711da250421a86ed10761cd444683bf03020b7c859886e85d7088c06188a505d2149c0a68045124a0ca425d86ef05d624dc240859f0c3e1f92175c22301864cb445242e9868e0d2432f866d221a24da061c50109ea0114111861105ca0ca42938021003e13fc0af8339124a0f4c061893d0dde075c81487e50c8601c4128866b055a0ba4537888c85d30d0c1a482eb05d2372c6eb83f51ba119ae19c82230a4e030c49e81d70dde0ca4022892507a640a43f286430cbe0d1c1a4866d126e11f40e0866b0d270c2c198466b8672088c2938329008a24941e980c3127a075c37790290fce1ce41a2834921ce057c28084f50c22063408b8457127d190e37784bb029a0ca430fc7f5086a01c447644358b462502061c52704460ce421a80c30dda250221ac3470692197c3369217126d030e111833901860eec48c40c384460ce44a082230672030c1e0886e8187130429382230672053419485a102be07540618847030222321e9c14d068a0d1c1a4847f0912123c49b893d214211d41dd81c90dba197c48c8941089a13042d086ed125e10d43fc433982fa0ca42938045068a0d1c1a486670dce0ce423f93310916124c1e0891d0b9e218c49090a108ea0eec0e481cb0dba243498e9329089a13043fc902f12350ce619c804511020ce42e785270dce199c0af8329008a074c991807111ba0f4c486861f077a0304431461f90660eec48f43d389820f4a19cc3110a4e1b9c33385eb0d2e4b2c418878300e23f7428084f509fe13ec4718787118d088e95d85cb0782088c167c0450036005422e8c7c8447172c194861f0cda088c8b984ad02ce12f43418527068a0d248738339059e1906293804510c62484478814f8dda053a167c01b002a01ec1d38329059e030c0ec806d0bce23e42f6c13905be425483845e786860d141a48551193e32041f78c92867345cc25e8527008a0ce44408889037e212442786ed0b421b4c06185510f7a204c76e87f72082170c1ab85ed0bce0a341ba8e228447172c1e086410776149c022889710c226b422e887f122a10b437685511ea2088a320c61f0b96149c022801b06860d14320890d091212b448a91730aa2327c77990af192119061dd85ca8b9f149c02283450692173a30fc52712661bb4022891d0b960d141a483c1095a0eec43391731222154476e8355124e439c47a8f511109169619485a4878f0f1c90045cf8c32186c98f45cb808a11840fd45a58fea1f94266418b8cda12f41948527008a218c0d784810316186c2d287f50fca167a2d2c5a10b462184793885a8a9f16842d488e8885f0d141a486190c3610ba293c07110891326022846089471df4972442386461aea210c1db21490116855804488374084268414d868a0d2430c814c87930d1c1a487f515c2199440f41bf8a0213d427f84fb068a0d2430c861b1106439c43d416581fe22fc3c085510fed03fe1a283490c32186c3b24045808a3f7407f889f025e24e43c0893d12761b9c45f8343068a0d242a884b508464cac214845f1262178c87384bd0cca1fdc30d88f682bb12fc25e8926829f15447a840ff808a03fc49e83c110de0eec0fd844f0f4503fe02280ff110e24ec0a7886900e2238c1de8913018e16a40ae414f829e05740b1c7811271057637381d30ef222fc1a283470692058c49884a1214211d40ae81c90dba197c226922f1251058e37381d30ef222fc1a28349097a19940b081bf20c21fe447b86190cd5053e06180c10edd03fe0be801f002a03fc1e080ba81ff13d427f859b06860d1c25483a481f30d1c1a48850808b03e40a7804501fe058c03884910dd6075c81487e50f06059449a88e10792045c20d89050f0e230a20dc315083623d434a82990585106e18a82a105850f2624886eb03ae40a43f3873904da))) (q (q (ReplayFast.packedGroup 6 0x1741b0473d997a08b4609470993521842383c5c9058e46343aa90fc8da7488c1f146c3882241aa34ec51b0d391af67b887c1222d10c67c887910eda03ec2e4918d0a223e44218879505be43b21f5c3eb07111a762bc86b10b351a6e392800b1c811a66285802f06991a2600792ae8d0f2ab42418aa48cef12342408ab88cd70ca4063878520a504be0979312857309842e142238446403c16b86d5057119262cb85990a01182e30585fd07c509062e4850d0d1a15bc2fa88171ede1db412046439ff22c821e8c0fd07ee0f42320c51107f61a2c38488148c470dec7b387048c3f189c32b46098a26166a02ec05d22d10496245812488471bdc30784228bf3077c05b84b50a07140c0d145e7813a160412645dd8c0e11722e7c0d7004517360ee923488db05840eb846c852b095414a918280c314e429b80610045172e3e3880a8a7714ec93d4015802a4bfa2d4c0150bf1169600a90a28b3f00544f5459d802a4b7a2a7c0150c1114b600a86768a4f005495b4173802a05ca029c01500a5140e00a90728a03005431144ff802a4a1a27dc015209502d600a80b489eb00544f844cd802a48ea0bac01502e9132600a91668563005415844b1802a45b224fc01513c10a8e00a82a28173005405c449d802a3f8a249c0151fc9122600a8fbe886b00547d94141802a05020a3c015028d10be00a8f568047005401143e3802a140a1e9c989237d0f2e416868b0e3a1c84407880d0bea13ac37f43c98c2a1d22045c0fb0b92022a19ac1d706690f1e0eb88aa82b31bbc0ac43bf8a2a49a21d4c5dd07c50d263399210868f14444a84345802a406a1a1c32b20c10ce60eb900c866b1bac83d431f83a648820acc2df02b107be0f7870685d7074c81d42e98dd61cf2171c5a123d10b562eb883485a707b43b042cf83a62102162c2df20e10ae60e18334834f07840d3425185aa0b4c36b92c884731a74361869a84471b7436b83150b9a0c12058c6ef016107ee21b908a83c7192432786e2837f18942a241af98a231642e88c94834b1224249848f1679030e0a486332386429a038c07118d20da4753407186ce0d9463a4015802a209c1e58015104e030c140828d00e2216a0c5c6f1084106061b48e6282cb01ec11a415d98be0d9463140ff86ce0dac73940c38186233207cc2b72631030e0388015104e23a413f886a80fb0ee41e140698df20ccc1579318808b4c5c00d402186d6380a00fccc3058e32ea00dc62905b100562e5807d003e0114010801b002a01a4440887d01f2030c1e084ad026221d48b9848900f6324476d4069878201f425681810036005403d8069068a0d24873807d093a149c022802122e619040ae80c3026203fc08e8165126621ac244806d185d05961a183450aa2327c1f78d7282bb007c293890902ba217a034c07d003e149c022801b002a0f04256917300f601a435e89011212217c43e815d80da179a034c1810036005403e83c100f645cc25683450692439c00f8527008a00841a1813101fe01a444080f91112122464f40ff804200540988c2a80d319041a18345069230b408e8068818719d437a831f096248740f1816d0d760ae40d2407d835e01f449e8527068a0d240c090e7111a0f044a088fd029e21ba03ec15d003e030c07f8493047201f406181650316007c2938345069224cc0c085a121ce03e483a88f481ff07ec061407d8a4e062c26086e70cca140427a80450c2205742f580c3090e0b140b292891062094403e83a90fea186c07f8f3b04460b3a07fc5270a0213d4022861102ba17ac061848702ca0e6c7a340c382ca057429385eb0dce06bc0c584c10a0213d40228611003e0d141a38349120e22fc07f90471262121c94481bf10620f241d480c307363c920b2c1af02ba007c1a3834902ca121c40f816502ba121c34384930a4e17ac373818b0982140427a80450c22007c8b98239085e24cc2d08551180a1fda11cc3470692411c24f889482cb057429385eb02ca08e428084f5008a184400d8343002a0d141e0917300f647c426b82e2859f149c1a3834909ae45cc44e87d2858b2fdc26b8bfe84a30d0c1a283491e1a135c788423982ba149c2f586e7035e062c260801f068e0d2448388bf01fe411c49886650d2e20c41e485a9115105960ae8527035e062c260868902ca07ee0fd815d0a4e17ac28084f5008a18441a1834509ae08e2111c3450692439c1114239a2e647c2111c04508b906fe788839b1e2d06be26585ca83170574293818b0bd606bc48c418b8316057428084f5008a18441a184c922e6323477841af9e4e23b41de886f050e25020c5c15d0a0213d40228611003e149c1a38349077624548b9891911fe15442f590471e7e244426b87d282bb01140ae890d1e4e0ef446e8863050e24820aec15d008a0f04992415d808a247c293892506920d1c00f8901208e2474241859f097a1b9c3f286650b9e057417487f482c717a42f28faa82bb0cb4403414d8f223e42061c343068e0d247718f1907ea3c8203ec3471e42135c78e401f9fba05740618527029a011444c8071003e0b9427f82510bd6140427a82230c2200841a18015069201f470a8dfb07ee04c469d407d8186149c0a6889f008a226403888910bd64cc4333850109ea088c30882e500420d0c00a8345069208e403e813108b614b487382e7055a) (ReplayFast.packedGroup 6 0x21d602a906290df091c1d0909722ee3e5a425ce591d8e18ec7654247874202441238cc722ee0ccc1988875046a21bc36b86d50df207040e1887b07a6212c130835110b5091e04883a1113e221484b8099048d2216442886d06d60e5c4474247913e0e8484b85790496091c1cb889d00e1227e8bb83a110e92246295846a911f33bc12a8de890db33ec12a8dec8b0733c412a8dea83a318ec755409181220e7c1d0812583e207cc7e2924921560ccc19880830176221c37286d70daa1b6437c81d1038602542c183d309ea0492048c0ed073e21b41d0889f01220e64038873f049205c4266805f04691cfe448888f247a0dac39f489f90da0e6407380ef23ea01c40e79163113b150c11a486d874221d443680ed0469222e0a3917090db0e8443a839f045a097c1d081f1073203bc43688819e263b7c6418365191121d692490ab10e90086621888100423112440c36506ce312a436d0e52116017c436485390a633ea1d0c3a103e6219c13c80d525ca05960f881648e7b227441f43a18b620e841168881111621bc0fb889f20d60d441308cfb06d233c467b908b082e1064228873c913f16c41d0822d1102216e445923d04c2216c67d48818b6208b41d0825f04ba3484610888106d6341c918906a910316c41d0825f04ba08b444f886f114641ac1ca8d1d110222dc7e28333078642244d3488184be097444084191a2d228e2d883a104be097411688a19842464c690489fa61e343a44ec39d26290e8610181f310ce45f4266822d03e2227444f9037202209dc05d9293038a4c541d08070913f227411681f124920e64041930f00e1227611685b104a6097c44e8e1f202231349498e04913b07c4924889c90ef21dc64d489d84ca020a44dc5010ca9216694980708b6316c4855833110fa4be2038c07110b23a7a44cd1770505225e1988333038a41a239fc2571bd91b4e5348a65140229ac1748a708c6b1aec36e854508690e8e21c8634824b21d405080bb01060c1c0928dd90da609fc1468add14322b3c56b815f078d049605088750b0a0e8c84d88970e7e0492369c8950502252c16f897e848f091c369489790ea2254140873f0b16262a44ac959131e265c4ce82e9130d049613f8add1432049456a489392b2263c4cb8335133921d643a889304fe2b741898a1891272564189899c912331dc12b8c40911f37a412b8ea8911b0c1c33e86d2911731dc1308c12907f00ec41f4889997a09846d94887812202ea431c5b104f216940e5827510fa4b9c15389a88b6316c44314885988209546094883867a0cfc756473d90961cf43bf488184be097465b8151184121fe60f863b184521f628e913290f70adc96282d721c50d461a88ec890df21bc12f825d19d5212e4258cfa90f312242cd487782a2363239fc28d0502255c4c5873f130521d6146828112ae0c4c4c5486f99b6098472f473d8e7a0544655486d8c6605243c682a290d705444d3486983f2219e36290830939090e12186d383e61b4a029c01900a5219636e86d50ca9218e37086d903f21b142b984d50b521952430c055252645aa138c5130af209c242fc14b039d2166759836b18d5214e42c8cf084e3166c138853910a5216e1b58cee90b30d9467748538abe1226280848890a3491c37b8fcc909f14dc881484d86ca3ad2425c63b19fd212637c9102908b01549134107820e008a420c1cb039a04522bec52d0af920ee7cb80ba875f26e44db89bd075e270223cc17308f120764138566902f14b423a47fb80561cac38f91908fe7006c16c85350abd1a6e0f5869a8fc73a0c0c28ce28fab00ac044856d2049153e2c0854f0abd1f261198fca8eef0e6468f410182021fea1e7cf710f821c9400583ce8afb15f41c447278a5a11ea34dc56d067e14342e38fa30e0919b607e8527830a00ac35e8727024513b6345850d030a00ac40e446b8a1a15b419f84650b8e1fcc27687af0f8a1a6a1c3c173070e027a223c02525a50a868568842853b149c2234223a6320acc40f416185420c54111400d8cda075c26887e50faa1f8c19f816108d61f9c39c87830fd21dec19486ef22aa454c17b82f5222a022408d811903de2c8441987c9001a1ddc86d829c89871bd425684c287270d1413d43518086148c1a88f5f1ad10d461a88e5e80b7016c02b81ce86a3148c41d8c7706a22bd41f6840508223b547618ecf01fa0e4c67e88450e4e1af44204393907631dc57a8ed50a460d442028ec30b8e104476783ed07263aec88287c1102e43f48bc8ed0908b00ac0c28f8e9077211441d4847882e41aa422c7270f8241ac20b840508223b547618ecf0b8e4414420c38b1d7520ee013815120d60fb4202812101fa3b0a0c9c193039d20de33a83190d7520d63d590e490571bbc8eb8f8125d9208604c81ce903f18a432a48078cce0c4496541c7a4ea184202ec1c700b914ee0e3853a83c7071c0f147f7838e4c0a3e9c1c726211f360e3930a8d47071c35147c7838e47622cac1c70b291ef60e390308f67071c8ad47a3838e49e23c6c1c71fc1176e0e385da8ba7071c2e94789838e49f23c3c1c71be11e160e392968f03071c8b24779838e45fa3b7c1c721851d960e38f7c8a83071c2a04763838e3fd2244c1c709111d860e38f868eb7071c7bc4103838e040a371c1c70dc5073e0e381ce8eaf140432b4755838e)) (q (ReplayFast.packedGroup 6 0x24408682651bce3edc18d83508d8309847e588808cbf01047af464387361bea316c947051a26d2315c10d012249540089135063a21f2109c541042511964b1828d14d511066808d0506d230521d1c5750cf20f8a029c00f00a509d6263862f07c5097626d84d7089e0972101c45d09b611040e7410d821a09d49248202865f008412b888084eb08b4434827484a716a48f74203821a18b404882bb055e07cc0f88867057a40dc13b81cb038a07340688345017604547ee8fb1246e22441d1826104ae3332086c091064204320d7cfe707490436048831504ca043411a900320c5043604883151fce3f7413281f101060af419181f3055e0aec316822d040a080c0868891035e0fb41d18261065e0e5444883a304c216b412943a38cb246d443b877e865f19644488245113a1dfa0d7d06b035d094e32c8891048a197c3bf42459fbe306a0d7c091062a3f9c7ee826503e2020c191862d074a09bc101820503e207cc25c852d21a6091443a410d84de080c102822d01220c547f38fdd04ca07c404182bd064607cc15782bb0c5a0c2c086832f07da1014208881707861b041b1842d08a2116c0d782610746228c4cf8aff04a50e8e13083a3194618ec65343a384c2024418580e1112615441d18f42835f119432f877f0c56307c6078c19035e308c28386428c5718ac03685bf1335197e43f862b0c761ddc4358cb88c57346c1d1c86b0745119668e8cb710d6308222dc88f18ca116c1308e951cfa19b4743445b99d633846738ce919c611943458b3e865f41ac0864245840608140f983e107be133412283e2821b080c04883151fce3f7413281f101060af40f982af057618b40868fb10df207040e186550a0209142668115176a442a086c26f040608141168091062a3f9c7ee826503e2020c15e81f310ce0c8c15782bb1efe18b4185810d003a091404c83e310be116c1f6832f08be18ac2f0865f113a1dfc450826104a6228e14680a7148d116e22d862b074a12e429688c090bf08b413281f1010618b4608432f8bb60f5c197885e821b09bc1018205045a024418a8fe71fba09940f88083057a07cc4338323055e0aec7bf862d2162133412784fd021a0e9486984b907da304444e877f11420984451815118ae320c2188ca6914736546ba836b1865228645288a3196a302c1b58cac913b22844528261113a22a6653836b1e9122966848c2306d6348a451c151181e10c460a48a18c760e8c44f8261113a10c4727489f9a0a10c466b43a3996a09846ca410d821a04440e78115065e0e8c371487586c621d244ecefb0c763bda44cc4b30749224667282611d1d223e65482611aad22262d292e510f70064831487587860e34360486390c60ff41ff8e6e90c739a42008e9690b70fec6a9462d8c5a214c8088fdd1bde0f0a429d0ab10f9214669c82551969213665682551a5d212666e82551bb520fe5958b2f092228ca3e3c7c72282069441f8f590c76095465c483f9496123452147c79966095469b473f9bca0954674473d88020ffc77547099a6a095465846339bc2095467246318a760d82316c035045a218a2d8c6310c5a0f8a2d6c52d0b0705cc23d453389fa0ab21eed2f51ddd0d46278915885fb172432142a3a5ce09d212fc57907c5052e00e814a84bb073c22e87c702961dbc2144253933e2664983895a83f30bf40e741258d4a1ab437140918122094c0fc81250a323ee47db8011198e093427b8562824b07e412980911f960a0c092803503ea13c4827824d06a2331a092c1f904a602447e581250e7e097c42d412583f2094c0488fcb024a097412fc3dd227907e604881f90a32158c29c889683f30244151858304be094c7e5885b01220a8c2c1909d04be3f2c7db84ef03f209e402c807085470244867825f04a602447e5873f00e2017c7ae908b0c66216c01d80930545097e048853304be160e01a81f503f2169413c8019203d097e299909d04be094c0488fcb04ba22047db84ef03f2016413c45338a6609947fd453384be094c0488fcb04ba22047db8f5d252613c40b091592021094e12980911131094e12980910a3a158c29c885124d9094e0489255002249748138fcb0b62425c1418645233a07947e180f3019e49b402c807104a6008212ec25f04ba228227fd1030eb615d443c435186a203b439f435184a6097c70f8df906d603b4626412584a6097c8e4409186a202440f99177024a331c27f85e71f8a0ccc19886d90df207142af853700f913fe048822f112d04968bb8351024a45dc048822f03e207cc652883f0a66157c2c185ad093a0e843058273068a13fc15582c28a6713dc27c85330ab6124c13c85a5049e072c0e284ff262a0a9c25a87090585160e13c85a5038a1cf21d0c5ad093a3dec1274351812242ac199926d1091091e163928a812307c41d08091048e160c66385e706a23f14199833100f61b640e2805500f90d462c18247045a024444f8889074207c403a80f101d20ef41a88cf704c23b221a8c1eb198e179c426906b06a20e5457a840507da098467c8cff19ea33ec4488cf2909b331c42982611da23aa4436884c90a721b4429486f839205d43de486d86be466c21f8fa1039d160e123809110de21ec4369177072e223c1b288750b052216217849f013d21ee048824710de094c12e8ccf22ee0e5c66483651996) (ReplayFast.packedGroup 6 0x3bc3848083048a276c4e889cd027e2752073c265003645e47ee81e5104e024415e803b062a081c1cc80e6840f024400d8519062a3cc411782af04a20c8401d82bd217e1b543728fdd217a209c1cf8257073e006c1cc80a125b2157c27c853701660e441ce829d085640d410382e9050203ba174cfff107d095e12b830901de0b7c43b8a230b162882140c32f05d20a046de8a1f16710cbe048830b22960cbc4f7828113ad0cbe80482df15d10c2650d82810e290ba638389d884af116c14089a2840f385c12b8f3883ff144c881926d0d5a1a943d140b9819202e20fcca490922120c51d41e98cf219f42ce41a18a6e4a4208ad13b22262c82086c6790611020e8fc82611981007e91b81148037020c00d8081010603b4041801b003e020205ac1f90f79007e041801b209e007c866810d012200d47e581f509e209341038827217a3f741908315065e1cfa00fc01b24ba020a00dc0b5021a0ba47d881c303d24a140418f9703420244116801b03fe11041918315055e0c6c124826104ae007a174c827016904de3fb859a816b3f74086813707a602d40418f970342024411681ff05be110412ac2af04a107fe086809106460c8418a8249198a0c6a09bc08303420954086809106460c8418a8fdd026e08b415e82af04a207fc22d8715112246d433592f083ff3f74048831506420c8c0ff8890826f3f74048831506420c8c04181a104aa043422f822d239604dc0ff845b0e2a0b7c5798acb15f228841748ae48e2b2d0c5238b0916920ba456d466b8c760b7c5798af91442201c57241ff821a024418582810e7a081c11b81ff0cd60b7c4e789a313ba1e2c4ec466b95922b345638a170b160cd20ffcad914362b7c3c58ad0826f020c0d080771fba024412a81e5062a117c15782bb01d208b48e581f3057a11841f690bf0daa1b94190832300ea1b1410b810d0616319444787150e7a1ddc0ff873f08b604dc292930488b726ac4f189db13e60ba44fc41ff87da020c893838b082211d422d4137810603a48e583ed00c60434048830b0e7e212421f81cf02e60ef47c892b90f2219ac3a5876d026e04e48c681ff1b451dde03182370bce1ef44378133087610fc23e83b9257219ac4d589e313e61e2c4fc466b94da2b5c5818a4102be19aa39ec10d01220c2c14085510b7e2b6450d8adf066a2b4238acce904c23a62360c57f0d81068604180ed010600c4048819983323e5c91381a10ec919ae5818b4515e6290458d86670272074c335470785be2b2212ac0910646043412a858501223f7419083150635095604882550d5a42fa12ac397010601dc28e809106420abc1168fdd00ea21f42cd8577057a0aec936871507360ef42d6919b0e7e095438383ed0f8e118439e42558eee1dfc1b28d2304aa38823bfcdfb04aa34223bbcd1104aa381a383c70710a2227c12a8df708623752383c777109a1dfc12a8dcb0e0e366a3bfccd30e0e32fa3bbc3650eee10c46e6825519a91dde6988255195d1cfe424873f06ca337c12a8ddc8e2b03b4041417182e2073c08583088297005c0a546d38f56422a360c2ff049518ce2ed8fec8c5b18b44c7827f159d18b61468281130118ae0488645217e119636b8daa888347b4220427da3420a34140898a8107024419080910646020a05ad195051a0a044a54083821a02d40418091062a0abc7ee82bd04fa01a43d583d308be0c6c2c282611122345431d8d1884fb043405a827d046a3f74048831501064394871831b04c2095c6064441931a09fc565431b81220c2c18d889504fe2b5c56e8a19066a2b3a18dc09106160a3414089571316260419a8984816b024419083c1077a02d404181e501e60324322831b217e07c436b84c8816b020c1e083bd03ca03cc32280b5063704347e5808301220c8c18a8fb10f7a0c6c02c926d040e3044197c2270da60a044af4207840e41f4690420784aa098470f40b5904e020c1e081e501e60324065919d0c8a04340488323062a0aec15784cd217e1ef408a82350daa48dc872821524da18cc3848c8b072a0e2c23d8245134e344c12a8e168107024419080830122043405a827d057a0a2c85b808f012a1b1411a82071fba082415787ab06c601f2145c6f9103d02d604190bf0dae024405a8daa81070e640488323021a0a2c13e809100760c8404190b7046a005c872821524da0cba145c091064602dc05981e501220af401d810d062a3ec415d8fdd073e0e74073842b0882439411a8fb7088a0a2c3698225043230ea145c10d05020a2c4d9921f13fe04745314441821a092419740e7873a02dc059846108be10a40a383d923a2039c3c6817a848b09140a8826119350d460ef81a281df378412b8e8e81cf03bc07381ce8637008412a8440821b0994086901112a50a262d886e2844749b4977928c80a7005c029410d821a088c1328080844702441a88223063606ac11b810d0512259a111c6f904450a2619183210e2a1f2c23282890516253c3158fdd23ed18ae16787e50f06058482c898e88cb3f742324351863606ac315810d01220d447e5862d0d8211062208c1706d63432316cf5d062a400c7d881c522d50d4611b89671f9630443bb83510c591dde144828b237918b60488fdd12ce0c8c232c62d08ca1c54048830b0f960b3c3f28783062a4164860828d12c10d4619080908637))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc55a848b141d223e40784e287cf40f4339909b226906760ce84f307cd170e2e18a431496120c51e447d86664bf4198431386261342114cc1d0452223c23e8cfa91232af41408a9a90d3006c541897d050e2b0a3bac1c9039a22423b2c4f50312061c65445f1810e3ebc7ec823e8bb7253416f8a88825b49b439e80148253027c09681290045170e2f88491090a2d022d8c01b14060a1c50844f59a8e396c0c28cda83a30744753449d8af21dd482b431383b60c4a1a2c345093a09da249c6d710d111262d884f482d71bb42e1409f82d6027a139c4f90bb5015e7ae932100ad0676890816f089104362498273039604320cac19d032a1d92009c0130559228636b886920f1227e10690e4913b3b8c78f83651dfd22561dd835e841b404410640d59e46035406c835e841b083494984ef2389224e34f86a70f45223e0c281891acd17c62f88b468cab195460e8229111d18fe377863e842b0e3c99040d781ae08522e7c1970d1114f68458f8d21c911261f3912109f21c9a106d0112526124c937827280af3e0c106853d00ae0ee20e7c5a30ff1034e06985ce833f21a42244197833e065c0e74891813e051a447cd9110ff060c68d487788a60d7a431cc731d4a0dac766477798fe1ddc1fd88628eef1ddc7784875948a121c51c486f871e01f2434c6dd0dc209d2431c3f11dc9216e4b2924d1dc20da477c482181c24a0a04bc0971041117600991aa830312a422e410f821e46ea0aecf9b19c903fe0c080ff02b910e621c87d28c4b1894434481da3aa3a743478e948d5f0d9c738469b872239da32ec8631a92216c6ac460d929225ec4bb862112d91336295869a830339ac0c08c5c82170b0c08584cc862707740eb8944861b0c34585430f86260c3c51345f189162cea2d7c2c70d5d155628b8aec88df00fc92a431f8aaa2b02034cfdd00d108ae15787aa84434a4c11542138a6e0ee2034c01b00d216bc1098a5b0cb2181c530860d14aa26c42f1846f250a293c4fe8139100e0c7c52885f100dd084e2d78069261a3f5c302822103ea003c37c82128b5f01a400d865d14b626c452e8a5f09761bc42a88f631d1a32643f28bb300de058485e826514a2298452692d70b4616bc52b465d80d2006c1108fcb0cba21bc2aa8c9900de099440e486f938e0b84560486ba0ba210a40ecf83191501a640e8567050601a44e9410f821e272416e89b88a7f1de41f1422ba3960d748b8853f05b108869208221045630ea433c5b310cd21a631383628443088410f8c98845708ac10f8dbe90cf036413d485f862a0994798457b8af6182a428c517259917de014802f184d15ee2bd857f0ec117c618a8c5289c717dc27185f0909b1be47ad43d3834a12341e9473d89fa1cf223ec187196910ae507815f152d05ce0b9847c85b71834215410f97660b6c547410b8216043a3b5c76b0521212628d87f70d3e166a41fc5bf1ddd141637b850487970ffc1e546a383221a8a109c785042520de31487f6903f1bcc44d48198de61aea40bc1c507711f1e68981831b1105163be86a280ff49247ee81450102209c85f917703ca1b5c18a803500fd13ee27d82510dae0abc1994431880210c23b1d0111fce4c820a2c7c7028a181437c8fb1104e11bc7eb8763038a09e414141458f8e006c7ee8063006a020485f917704ca1b5c15781f509de1114822814524c6493a3e3c567104e0202278c4f709e2158a3d9ceed1b16100479f478d80aa465a2f0c6e10dbe1784158477f895210aa3bbc3ef1e590f6e1ed88168e7f2b9c055871b10311cf6279859a8e2b27f452d8a6105022942384c49d04f11c1e3f78f6b21b907e626581f888db1214236467980362ec2148c01b05210a5e00d8296855319e415440e78dda039a33ec6f7106d19b627983e88caf074c84940f7865603da2efc4070bbd064600d81908283050416b465598e608a476643d98b52195a030c5350a6e118422f8147089a0f64030410f821e073a1ebd10f20de1c120bdce5d0452316a03fd04f24c201fc22f876514ce47440bd430387ae299a154c2a906050a5613482948bb7176c40b462d80ee10bc0a3876f08990036242800c866b03c407481ce84eb09d4371428186220cd2107c20f05020832108c05b042118ae22f84610812439a282c6730dc5049e093812b004512062438ab488ef05cc23b445b87e619b2220c51b0c2102e63c080b8885318bc2a243d3890228fa081c1030ede109a1a4c65515ea196a197c0c308bd0c6e3b992e88613026c0b9838885d33fac1ae800f08a21dc214ec57f04950a0627790f084ff005c7f5427d88521182130d291042903be18e9134812346dc1e18453071e136c1a487b281070264282401b8106006c04880ef04c201a637c8fb9066e0c540348011038a405482642618d8a03bc041801b012214647dc831500224a3c802933c8107020c077801b045e42744a94257880a41aa122d09d078503be7ee80910642020c048831506460c6c130808304fa02441858321062a0c6c316858b112a09fc077815f143104fe29c92528107209c041813e840f026412741ff8a2604da09fc567003503be56b8add078e2862073c6ef0dce2d12041c09105763f7400d882701ce02440ff92d903ca099418a824b0a3245e411782af03e2157c322919d01e618ac24f8537077a02f4064801f053a) (q (ReplayFast.packedGroup 6 0x45e462c80e1045e006c714822300363f144e982510c19043600d80bb19b204347298e510b7e04b44bc80e118b208b40d58fc513a6225c1288abb111a2a3431089c6835702ec66c810d1ca639442df801b025a25e40708c59045a36941498dd70322418c7cb8053062a0922096c10d1ca616fc28381910036085c05d8cd91c52036c4e391770f1e00ac0a88c59045a369497282951bae179c1eb8e3c817704347298e29017606ac096822f045a394462c801b0b7e271c0a8878f22ed06ae0d5878f1b4a02ec714819125ca07b40a880ed18b107b600d89b710be08420d5d1770177492405d812d9c520434729803b1f723944113812c8177379c6eb803b110e02ec0868e5303561e3c717830104b216840c8917d1f8a42ac4588869073a124472641ab822e0b0c0868e531bce00ec05d80951c7a0cfc6eb81ed003606442d0917d062a0c8c7ee8869035616fc728822f073a3694726826909161c1a0d5c01b12f22a6482f8aba821b04341cf8cd8821b006c23283270356375c2c282291c5e11bc0708c59045a369408682691f8a14bc8559249108111be29790ab24924462114c465064e06ac6eb8e290f1e08a42c2822d1b4a0434134896b062a0c8c1908fdd0b6229d4340886888cb0c9c0d58dd70efa40dc8bb82bb0f1e11948bc822d1ca236941348a7f0aa2209c5404465814246741cd8e4d262606142d043279c5249742378c591a8a054411289b08447088c3c7422998b2088e070905a8357006c28e913303561e3c19386b50b42061472641ab835614748998223003a07c41618229096612dc09842299c5e1474899801b1c9a062419285a08357006c28e91352266487418e85a11c5e06240d542238af2147492a846f00220b0c89a80831352166a108c2691bad06ae1cd8e4c834f42f47ee9177062a4924560866b138d04b600d918481ff3274778836b1e7d033e13a853a817b0cc423283368043008403f839f03ca467493681ab04220ef43aa83c1072e006c7d885611916117c8e5810f01fd00861418021017a158400d92490b420e6c1cf926d0e7a01fc237851d10fa08a400a8223055e07140e6885c817b3ec40e2851d025900867ee801b14c20084528866712ba161452d80bd03ba16840f080cf0d263ef2067c39b073e22dc19081a6817b006c530828114b5008643e802105060584111402190fa49b400d8a5d14c216140c880db03ca40dc03f89b1149a168c1cf919d0c8a03cc10880cf072e0e6c1c783c1017a294c81e8a5b00b222dc0ed91e922f6151c470854b009a1d3c010453f8a2a194420992c10d521a842e9853e8bbb183c2ee48e1987a0dac6db48c787764422448d257069918a631485a08eef0fb47f687768f97168c53b476b83121682314c891158918660d4876b0b41043608681910545043628e8897055e0c7443e810c8b4305244d042f38f220d320a4ca1105e605244fe828504ca280a0a4c2f31fba283c8558a150dd628447b187e50976209c85f826522ee284c36b8a03062a18842d18a07140a2b8430c814886df18a48464149941605246d542f38f963f745078955142242ac50a86eb1ec601b42d887e50f061fa43d284bb0322231c7bf88e10df23ec4502830b038a0cac8f38277046e0c54503866705e60b243fa85a10b7628241b7835311c7484c3b148c79fba231c1438f7f140520be03f80688fa31f4441748e18f963dfc50289a106661be43108a12883701d403f415783b6106c0ab43d98de619242cb83d890f3064443c48df950e287453948dda3fa271246dcde10bce39da46cc531009a1d3a408c5311021235e28984892205235629b913e91a71a442c948cd8ca2071a399c4b703510b16162873323c510a621b8428910322048f98f08918f26845078a05142601b457147bd829e2a4212ec4db00b60972394c64501e603343de44e38d16138c3948f76918710fc22f48a391463cf2460ce431c2e3cec1208f38917f31e4755836b1da502e6322919d03be02e48c748bd882a10641d2457f849a09242bf8f4c8f8f15fc126476b8ed6435c3e3476b9ac633dc0c28ec48e9f448c134876b0e9d22ee00f849e91371ab4352889a854f00741539134884b10941ca8426902309a40268810910314a42988dbe8a7714ec1b148198c0e166440c48499c4a378c74b82411d2920fe3288566903310d440c46dd8926113235cd2dd0d723be42868ef68d73141c2848efa8aaf20fc77642a9a11601c2082c1050551127624e9132863f467c2ab831e88e700a463a41118d1a220204dc11101350fae36e86d51091026e04d847307d514ce17c8533240d09ee02f835d0d7213dc127827a8cf727ec7f3824f0cf611d2154c2a907c5228e70c8f3f048239121e5c50d0795195650688a28b6f16dc8e9430f94c2124452d422984521952186c30f061a292a45bca5914b6120c53048b1941e2afc1888a9691573a9c77c8e331bee090477b48a5911a25ea44dc59704e9223600d91af158121065418a0314ea1a061408a7c88ab389c55443a3897612fc2608b1287270e8c340427b84f621041c9421d843a4bca120c2590481097622a825c8a9f14542a7486d80aa21b2342c6e70d09080e101910a910b01dc44241638676058a174c53705d121d637c889a87430e848d8446b87e211aa121c2431119071e28a81c687a728bc1e988749147) (ReplayFast.packedGroup 6 0x16d433a877911ad049607781c110fa070c1cd85990dea0e5c1dd838f07ce04f42bc806903e2067c125820d024a0b0415d86bb0cde0602106d1a30469067e33a831d258a1aea09ec01d054e26a489a412580d2112437a81250f9a067c645878906be19d480e801704f5049630784aa81df130c43e4045808a1474899812501de1df435686a50af2020c44d828902960cd2092c51d0249011628e8045024b3f0c89940458af2011428e91330efa1a943568125063a140489a92e7002e15041cb813d2206322a0fcc39f01e501160fc8def008907e6022807f045a128a0f3c415200d0116022887c81331d9427a8ce70306354a022c1f9008a19f482b4045808a15e4126809923ca415a0a2c4930a02117a022c579049a011411481e705d901160a286ab0af21b84317804483f321f428d857903f218041f141f98a3613e4353869f0a82033434e82b7093907a611a8068819b033438441018dee19a2022c599086a09d2010cd8f020235dc0228c35004209046944021820235dc0228c3506d6365c28c81f700420d9c6bf85370ac6157c29b81910eb607a414e9003213a3faa010cd3b04a234a40808d77008a30d401480211b32006c13483671afe08340fc8cb9010e460c07091c083f300846cc8045186a04046bb836b1b2e146469483671afe14dc8b187f31ab2006c0c88a7303f20b1c1ce878f1506364c3488d6a84a3011461a81011aee09061b58d97043f146496741f9886a1d6a0a9c3b1233500860a990ab0041054e0c8839f1972054c022801b045e07e469d857910fa235c29a81250d4635ac399876b1b2507e66948c35197203846ac8225020235dc014801b21d609a438c87690521054e0808d77008a090461a413d8b32165c45081248203040410f8d5882030e5c6cc838b1b0615b419f81f9073232e40449179186a00941ca8d9317322e5c09e8d7f00923f2c0808d59045e1394694801b01c24a0c88783ab0e2e1c643a58f710dfa1c4c4b4872521f201cc16382cb08d2054c3a1413d83f245e461a8399197200941c58d83072e366428b85370abe006c0709283074e0ba46c74101872e36641c58d830ada0cfc0fc8399197202248bc8c35004a0e546c98b99172e01246ac8fcb045e34a40f58531003603841eb910f0b8216e438b874b1ee21bf43a489690e4a43e409e861d058e119c2348100843f07e48bc8c350a2e085c10f92cd1a5107e60fc8045186907e60fc8d9704a20e5c6cc42518b7e141c070802500360e2c1eb8d8284830dac6cb41f9873232e20e8c59500d1011603f822d1a52356400d81d103f2274c0228a8d058e1e3a0fcd17903a218dc6cb85bf1b320e5c6bb83651afe0154128906283a308b400d91791b2e07442df85511b320e5c6bb83651afe0154118906283a3356400d89c715820b7c6c78a8d23964a020c0c3450b4a081412f415b9e8a348c0c28d96823f060422f4115839607140d140ff84fe15f204ac1a90b41023e28d805f0a860d8c21e83610c9e1fdc1f185d50bb2131c2d9883480f307e493340579c0231241b38df4807300e415d89d280730aec7e280ff2492424401c8079220e1174098841508320ad415d82c1012a27d423b83ed011e221c6f3830108be10b43d5805707860e7c08f8241022a48fc43187bf117e1a2c2e185c714920744320855108e5045612088670cee04540ad42418a32084a08ac30d1156045405d82e70ac216ac3a3411589160b9c12081151e65122e71f8c551c96393c2e384b282b7219c0ad8213061a36846f28e211c26091c6ea430d8aa20c342458a4910910c3631d866b0b5627e20adc1f30505015e1e1805703e6178444f83b881ff492401c883a80f349244fa803900f6483415d89d3073e16c41cc82c1073a492415d82b500f207cc1f69091012a023c01c88871bce0c0408b811f0786084c34091f501fe228c18680e70aa218ec5a289f902b62672186c30d15891a068fa80ff0d1e2302109c3410426157a33bc30d114901e603c80688b634924803909084c3439413045ab8ac21a444548efa8ac332847a2836b1de9152e36a85828a5f2b4c594451f883241aa259c0290c81122e40e8e611cb61a2c72f44818cee120455f446f805a4212232c3fd009700bc02543278a36224a0ffc51324da157c329864b03fd07260e480b484b336240a88c9684ab15e404b824e83a3074472a42298296025a111c6f90e9905ee0bd8227044a31d20d5c5c7228500f628f84170079069e7c8888f0f2904fe1118397027e311c0d5801b1bbe08b48bc8e0b1c1a16fc413917704aa069a111c13f188e45e47058df30452088c2a88251803608c641391771fba42f492483150c5108a609f8c4722f2382c2df8df3044704fc62391791c1606ac00d8ddf06ca37f47048827217e3f740d386d7118648120d5c13f00fe311a09fd177027e367406d82bd055e0aec6ef8e0f1b9e34cc16391010b56463209fc2231be604fc11781aa827f08a409f8e0a8453088c1b58df284474c3c6fe852306d24b3c70542118a6e07b628a90f283570dac705412d8066441a086c23100fd02ee05d810d1f9638da086c12d1c7604341b38c58825b043462c80bb1f9638dc1b58e510a3249aa086c07f017706440869179045e369409692e522ee316400d80bb1c521e3c0a889b703ca0c5413487291bad04b605d8cd9021a))) (q (ReplayFast.packedGroup 6 0x15cc82184ff025a08265e7836916a1013626084bf0a4a0d6c024804d16a22e6c03f82091fe509ce25e84bb09fa13cc1398b51025a05f424c82f98d06166a139c4f309fa13e41b48bcf10f24a6a0cec10908122cdc21b82f909f213f4279835d07ca0ed4139848909b2115a001c31d061a0e3c057851100060bb41f683f507f60e6c1498beb059a2f6459b843709f20d8c0ce8688859b0d941b38bfb000f45e45ad4003863a0c34127839f015e2d8c00183fb07362dda001c4bb00062ddc26b841500362a9a001c4c1097a12fc25d80030f221e543cd8f710f821f7c1bc8377079a125400384e716e61a0c1ad82f916dd000e28884c1097a0d3400182bb06f22dac3d8868f0fbe0b3218ec30d072e0e7c057839b1796144495982ed16e90c660c482bb176d0c361278397071e0e7c0578b71178e2e24186839b17c50c36186868f05762eea17cc73d166d093e1cb838f073e02bc25e84bb049e0be45e3840106390be6057839f071e0e5c12783450a120c641c383450a12093c18c833e85cb12f425d92a2849f130425e84bb16da2dc4200839b1f222ddc3c887950eda3dc43ef808d06f20ddc24b8b67010a15ac0c3824f16d60b9417c919916d10d161d5834516da2dc45bc851307363e445bb87910f2a3dc43ef808d059a2d9c3419132868b0eac25e84bb068a2f1c18ec39b1f222f8c18e8794875710041c3c3ff07362f321a2c33f0a220bb219fc4bd09760e6c95392ad17990c760c290e086331004176430d897a12ec1a383fb24b10c0604492a71f12111a176d2a71f3e46220a5c3ed07ea0a4c5f58bf1021213640a542cd897a12ec24a429387f610045c840af852630241cb8bd300360a4c604839b073e0e3c6008b7d17d2022401692a70f6a1c8405789f7030a2f0c15d802085271304149917916c20b345e9839907162df45f482d5804a0b9a166c2d5052645e45b085190982143c0148bf900360b345f4856d25523dc43c88803102a0b9c5be839d1802234c13a82bb17850b9e00d8820859b14dc2af84c109760ec41ae845315410a4e603829307322f4c00d85bf059a066e0cd92a88527301c2c284c116fa0a4c5b0836b17f22f4c1c5825720d62fa45f783ed117a0dec7b680208527301c28382d5098200d402a807f045a2e9c00d85bf05262ebc1738bd305d22fa41d8809d0b02222c184833520c50ba61bd819b9ece066a173c4c10716188c5f442d5897a12fc25d8bdd05ce301c1b28bd317f20e2c83583990d8610642028be907da2df416a8c0085cf2f741738b7d07322f4c1b3917916c10b9e5ee84bd097e12ec8bc8b6106ce2f4c5fc906b072a0e2c20c840507da30045f482d580422fbc0c283cf0fb6125a166c39117d104fe0438089027d0b2e16686e712e50a9e00d8a78854b006c2d0425384a61222151c0e11059071e3288407038d06961e98a1f034a2c9c2488b24853b0a642f18fc8851312440eb88431f6a41b213ac3fd04e9096e20b9054835f45640d74225839a48aa088c85b022201c210cc225043230920e7c78b0bca055e30b825a8117210c3f488250b461fb43f2849109761bb416f86950c3604e48f091d715c23d840e781570a561534331808a83b307642f6427b81f61192128c43705a9089e10b807f04a2089c61f8219186d089e1138c3684a3089461b41378a261934323855b0fee16a409b420b84f6356c1288d6722f230a400d826f1ad20e641ca8cab071641ac6b280e1004a357c2b6820b221e008438b840d1ee243e46b0427f881a0082128c27b1ab609441cc8caa84a309fc614826f1ad2141c00d827b1ab600941c582511abd09fe1378d690b7e141c00d827b1ab6148c1c58399072a357c655856d0e0a02244018f7106fa4c6c8938d62843b3dbc3a5821c84f709ec614827f1ace0d946ae803500aa45dc03d427f84f645e4614427b86ce0dac6ae8d670a6e14644e9855e84eb0fec0104271804a0942137c39b072e3f148bb8d5b1aca0e7c1c783c31956357c1d3826f21d2214c696426f9abe022400d87b51ee21c443908791088e0d1c614802122f2214c7fd82b71eea359c6968d270db634fa0e7c32d039d00160a88185000909ae1c583b884bf186c31f40338066105443d813084bb10dc87b423f8ad608fa101c2030bdd095666b839d1c9509462df80e107ad09361268187030a33ea126c87f1d99092e3fd880a8483116c75d42298a1a138a106c02b07ad082e2b6910f0e42203437f83951ac9081e3e891de840713a42ac41c987fa1a620cfc1cb0391066e2878704824b13e409240918dea02420c9c3191f8d06060cd8192829710e4319413d802e0e1a092c4f307b503be0af86e9065a20cc135878a81a3088485340918ce61ada041c0830322166444d8fc48107064437a859901de15e4041824d20ae19d414484db0451020e2cc80ef024a136c048826f010619d421a9135041608a2041c397095a1bd42cc80ef0af21aec371828901a2020c12e82028123049406a8091095a1bd42cc92e7063a18d2092c5dd01dd03462bc80910b32207a048c4ad0dea03bc2bc83bb09b604f41388181040e44d412a80d101221b7c151409187761bd42cc80450f461de4303864b08a6024412f82a5029503be07781c510fa1bd41dd8125027a09c484f85990f461de41ec41818b3219d418e87a30ef2206209ec57920ae) (q (ReplayFast.packedGroup 6 0x2bc5b68bd103022f320a6c03f0066000c057814d16da2f445e6817703034a741c88bc682ef05345a8803f179a00cc5b6818d015e0ffc1f88bcb170a05dc5e4414d831a00fc0578195029a0fec1fa829325662d6c5f58177a15e04b4028804f030105360ca818d007e05340bb8039172105de001803f17fa00bc0488176829b065400180af032e00bc08e8b5f000602bc017811d031a093c601810d174a00c41398bdb02121e6c0a64273831a4192127c031015e00bc08e800306ca41945ed4197832a063400180af049e065c01c8b8d172a4aac8ae87db17163dc41b292a9170e01745c4424f831a06548bc80391699065e01c8b92832b02bc0c6803f0066000c5bd8b7716960fec8ae92ab02921f6c017879b1ff62d94084837e831b130425d801b07822ada0bbc39117c50476288811c829702bc288834d0f2a1f7c04892ab17d62f8c5ec805d17e1052605785110066000c5bd8b77023b2244955409b805200bc5a64091a25a4aa201fc033000602bc1ce838d16f62db45b8856d25523dc43c888031f222d8c15d8b6b00361ff2019c0af01361434019803f005a402c1a682ed0f2a1f7c955809117be0e345f54091806600fc057809b0a1a0bb425e84bf0976024408e838d1712102c5f084d7164a2c8c2538272825745e45aa411d805a14341a687950fbe4aac176811c812302bc04d8033007e00b4286834d0f2a1f7c95582ed012204765f1811d17e10246057809b006600fc048850d022e0bb41a584c1097a0e34095814909ae0eec3bf8b0c829312f425d8b2508062f82095c4bb09361284253814b14620ef419f8aa6812300b4286834d0f2a1f7c9558091023a0e345f8411d80ba0e341668bd8812300b4286834d0f2a1f7c95582ed097a12ec5f18be10806135c59284a5165900fe01f8091023a0e2c12b8be0823b024401f8033013602bc08e8bdf079a1f0c3ee92ab072a2f8a08ec38b012300fc057809b178e04ac01f8bc70066026c00180af098212fc08e8bcd0d164aac3ed87df0f36202487d8ba90292231c0488381162a0f54588414982920e040a5c4c109760e8c1ea8b0e829302742c084bd0976442481583bd178a26540848b9b13da3fec0368b50823b00fc08e412b97924574127403f806602bc04d84c106f61ec43ef92ab007e2f341b980a1000612f425d812b113212d425084a9167a28e458b83bd067e2ad2095c4c1097a04ac24d83bb161904ae25e84bb164a12945948b2d0b162a9a024d0110a5d00fe260837b0f621f7c95587c5079a00fc1ca825717d500fe1ca84c106f61ec43ef92ab17e100ce05783ed009200cc01f92b320d62f3201fc033013600fc057411d871a2f1a01fc03f072a2f2a01fc50d098210045c6811d071a2f847b4868d007d0476131803f85762efa019c0af013614348a3811d029200cc260838d02562f1a019c11d0292135c057809b0a1a1304016900b0802052c0bb8033071a00fc5c4812b80363da2019c4d702562f5c5c58033096e130425e84bb071a0ef42528bdf132a28e40538f688067135c09584bd09762cf41b384a7077a00cc5ab417789820e3421b8bdf17163da413182bb1779052e25e84bf09762cd42528b308213130425f91ce807f05241f690770876042401f91068257130425e84bb02ee2c7a084c10909ae065c0a5812b01a5052e26084bd0976129c58b4149823a451c02480af013602845e68293005a402c5f5814916b604b40019295179a02bc25d801b03222afc0a583a4829300b4260836717b201741738be2823b451c02483ed015e026c05080030d1a17ac08e8bcd05262f04016900b17d604245e683a500ba2f640a483c1031a0d9c5ad418d825a3e5c0ca859e829301745ec84bd097605241c083b316761f341b2865317f5052602e8bd9098212f425d83a3163a2c5c1ef836706ca0e145ad8bfb0b3a01fa08ec0af01361a3402483ed098212f40db81b1037612ec26b8461029227a458b84a7145a04740c6873b0e62055403688271321052626b80af0136012425e84bb077a0524253831980362ad20a4c4d70d1a12ec18c8149023a0c7419f806d12ed0cfe2c580a7132d05260a4858b14810c760db81b1037605543978739031a006c0a443198976006c4e24273825a10dc5aa836717a901261f680af07f60fc41ff8273009241ac5e4427387f60fb48358bca8093026c057847f014201248358003178a01741d240498d1611fc05084c1097a12ec8358b85063212643ed87df0f363dc440490fb175201241bd8bc6809301245a8812d013a0aec15a807f1ea615fc11681f3074209e2024c049098212fc1b4835b179e14c410f8b9a8137000c04d8bd1228e09ca186c089098212f494f82e484e7000c04d8bd107162f9c29180890006026c5e880af098212f41bc87b10f8a1f7c1e68bed256a2e54172839517f9026e0018bf5015e1444001827317b60c345f6843700ba2f9c17683ed07f641dc5fe405d886e0ec41af83a30136136c02e430d800602bc28883f505da0f345f387c5071a1e541a38bfc84e7000c1b28c0306ce45e45af424f871a2f320cec38d004a2f1c26082e6809b0e3c9538bc680070e5c00180af071e0c3418e839f16da093c5c2839b179a4a9c3d887ad0f8a1f7c3ce804d17920fc41e6404d8a3a06745e28bcd04e60134204810907d206745e283e30a5a) (ReplayFast.packedGroup 6 0x2e2c0c08b9306d62d341b2816d170d06060a6800106960604001417787da0534000834b00060ff41fb8beb02ee2fec0c0c8cd0ca20c9c1d241778092136c0a6800100060dac5ad836517b205b621b911f076e09420b5c11d000200cc5f88b8d07fa0b920a6c0490936053402484c1097a0eec95e414d829a012426084bd077612bc515414d8092000c2f186cd098212f40db86c7029a0c2c35983bb1632195c4f3414d8092135c08e8b8d0066060c5df4049897a12ec024814d1472130458b8033077a26540538ab4809300cc00185e30d9a13040db86c7097605b423f838d073612842528177208e05ac0c08b0f165a065457d83bd0306264c34b88310f060bdc11b8048830305b425284a107360e3408e8033000606045c48b95254e15b45c68f71119a200c33c8b92830305ac0bb80010066000c0c183f7057a2ef20b5c17702da1294250839b071a05340198001005a12fc25d8a37146229140d18a410b1605ac0c083f717bd065608e8033000200b45c48091172905de0b680030bae12942508521057a274c308416d803605b426084bb156d05b60a680010696000c25f84bb07860e041d2851b0b422abc1f5816908ea05b42eb83d50d6211042cd86270df21fda0b6c11d00020d2c0198bbb04de2e0c1868bc082d30474019818303122e420a6c11d029a0e6c0b4816f02ed05a625e84bb063105360be80010696000c25e84bf097605341c684a7096e12d45988b39167a2c940b583f702d223340b68c0325860d9421b8bda82db00cc000802d0b1606045f28bdf029615c20b4c033000200b45fa816917c105ae08e8033000200b45c48b9502d3162c0c0414d832a0ef408e8001069612f436384bb22de0e941d88381029a2ce44ca816924fe429c59d8aef0aa24afa0b4c4bd032a0ef425d8381132a2ce40a683b1076604740d4830b22de05f40198001005a000c2f186d10d9e1b340db86c7036205a40b68afd03762cec2a8863d104620a43c1881305ee05ac14382b90ade17c20ddc6270c9e11443e9844c836304740bb41a3823a00041a58003172a4b0c1f08bf504ba23345ed819d86ca300a0cbc14b17f5065625e84bb09822c5c0b7811d094e05de0f081a2829b12f425f84bb07460e04598414b86ca0002026c3a90a750006019800107160132007c00f172904c625e84bb17c62e249528bde809b000c578804d108e2e32026c003072a451c021825b17c20c345f8400f97fa0c345f3400180022f3c0bb8033009a003c3ef8bcd071e2f440a681b1176d01360268b9b006605dc0008bcf001e1f7c0018515179a2f1c95381950f5a2d441d2879d033a04245e285370f1a440c3b085d50aea14b41c9404d80022f3c0018515259d003e38e87a10f624a9c5e3804d1752003c29c8003179608bc819400f8b02027400d80030a2a2f345cd8109178a23543ec85370762003c00c8b511ffa0e24070867f105a153c0988b84809b1ec49538bc70eba01345cd8fe902950136043871d003604342238b50800305dc019800103762f440cb87b10099065e3ef83ed179a000c25e84bb092e06240cb41bb80020fb40bb8bcd0066000c25e84bb03761f7c0a68497176e061415f8b84837720240bb8bcd0006006c2df85910d22065a000c177179a00cc0008bd103622edc3488263029a1f7c40485bf0b2106c615e8002800300cc0008b51071e06545e3419d800612f425d86830d6212640c48bb6832b006c1804001979605dc5e68033032a2f1429484c1097e0e3c0268bc70f6a1eb4390879d06b60004001801b13ee065e15e8bb6832b018c1a9836d0f521cd402a8195179210dc44a8458832b018c26081b1037612ec02687b10f8a06345c28155215e0ef41e089e8831b0fcc950417782ee00cc260819d16a20e345e3837b0ada3dc440191790cf22f3a0c0d2a71f1243420bbc39b17a1053625e84bb03121a4424c414b871e2f4208ec2c1000500ce001803305822d8a019c003098212f401983ed023a2db4017814b16f60e3c5b88b75080e2dcc95087c30f8a1ebc3ca837709c20d320a5c11d16da00bc01983ed000620543c887c125422dcc2038b74823b00cc1f68003081a2dcc95087c30f5e0e2c5b892a9072e2dea019c00316ea00cc5bc88cd0ca246a423040af897a12ec1fe802f0a1e496a019c03316de02bc1b28b6c815f000c5758369169502363cf87af255100ce0198b4b06d641ac5b6403396ea00cc5bb8003097e12ec5758b6d07fa1a643c887c125422dcc21b911f07762c8a019c033072a2db2019c03300060fdc5b98b75011a2de428a88cd0ca21a8435487a2811b135c001836b06ca2d2c5b7878d086e0ea40f18456807f15d43b04033872a2db4017838d16e20e6c0488b7a800700cc01f808d00060e545bb40038066023408e8b6300062dec01f80af07fe4a741c58b70823b0234019811d16e6000c5bd803f015e0e548ae8b76823b00fc207906b007d02361cc803f806602bc01f818d011a04745b68bcd07fe00e45c24149a5522f1a08ec08d031a00fc01980af07f60a4c01c8b76811b00fc0bb814d005205240c68039007e05dc0a680290292063400180af097a12ec08e818106ce3dc43e083cd0722052c7c88be717fa1e5404687df175a125c0be8de6830305dc0a68029015e1444179411d800602bc5c8811d172905de01f80330006)))) (q (q (ReplayFast.packedGroup 6 0x26a077cfdd00de006c0f28331217a09944d980ef050a2a042a982e100362a0c4578a7d06160c8418a85a114ea21040af83c70922201c28681cf2261055e0ab878a81df01bc13289b303ca0cdc36b8331061642f47ee801b114e297c52d8a4d14c2076c19083150b422944045815f061e0b3c3338a4f01de1f940dc809080df006c52e800980de0c540378009062e006c7e28abb0b42005c5608159151a186c16e831f225d002600d80091586005c5608159151a0b7414c8567063e089c0fb82ca8013006c0378159151a3f1455d801715823fbc7e18299138e0b14004415982c201be00d806f017b49242d0406f80de006c54c8283032202f413b82371fba006c55d878b01b342ac56140bd850603644a9406f803647ac00d8a9902be01bc05090bd15860c441e3406f8036271c00b807f03ca191405e806e81f33cc4394406f8036297454681591581005e10b8183002e089c0378f5d0df2238c107406f802e03e41454017842e209c1418183213a14e40c890110af61be41998f85104e085c03f801b09e22144922806f00d2074485882ff002e1d8c0d78b3301aa079c6428451030d063610c8c27043634920c3c01b08a9060e37c8181a17e254a0bccb33086e0064319865308ad05de8bc806882df16642cb825282db1434345855910021ffc4078f9524a21632027c04f00a2173a0b5c01b054502de05b80b882d310ec22c414d809e0ee20a5c00912d9052615e8618828325ec4b6800912ed04c635e871721a100c60188198825f19441df92d9253614fa095c3b506b9000600081d8823b00042db410d80021a12084c001137d03de00080f6820f00041a140af8002269204dc00115c10246000908e811b0004387405d80021d02024c0010ff100fe00087f4807b041c0a0400f8a3a0052004c6ef1292076c09c82df00121fa4268847f001e25f419285a1204612144b889750ce6108a007c4d108fe186c8648843090625c42d0897502de04ba004c61b05be04e437787310ef6209486382d123ae4b8403181f70a8e08d44ae40078c6e132c30640038036111a000c003001e14540038537000243cc01f40018002002402480090002042400180090a1e000400d839117c24aa42b68f711006234c15e8bbe8013003c00382110005001e001800700020e645e2800917b60af408e8bb9170e0244046403b880e0972007c00f00060af401f803d176e01740988bcd030e006c66885a0801f003c1b5803a81271b4c44f403b80760002048c691015d003e000800f007704741c88b9317ca00bc004839d18062fec1fe8090801f0004007839117c20524084400f8002001c01d809316a62d3c0fd811d16ae4b8c04d8b4d07ee003a049c03b001245140008ba5072205245ce403b80020e7c0fb80030a42000415e803b021a024c7db82b7046a052c0a4812b1fce179c2c08179213a0e220a5c00700023e4c5ed4149803616fc0cd412b800e00047c98bd4821b000400d810d175a0e442df819b1755043600d8001097a09a408683910e0e2f9a086c01b0a1608742df858e807b000c01e800080bb000408e805c811b0e745ec400f873e2d540488b5e800f0234003800f06ca2fca084c39f17e90236007803f821a2f2a003c00f021a2f2c00083910012003c003879f0f5e2fd49548be0800f151c00783670212001a019c4b10a2a440c01f83e2801f003c019917902d500ce0468367001e0534019814902121e7c3d792a9025505268bc8b4e811b000c00786510a2a04340a487ad0f3a042493b8b9a801f0004007839f021a05a2007c00102da03b40a6810d001e2f1c046814a801f00040b680ed029a0d945f292a90f5a1e74084800e82db05b41b2836716b905b6086820882d704340b5800917a105ae1b3800916bd05a60ce8bd0829300041cf839102922f420a6c391000100ce0198002829704245cd8bcf06d23fec5a84131873a0002086c399000101761cc8b8480930e745f840338a2a194493b400f9ff62e8a004c39f0001001e5ac8b9f021a2fca000c00f071a012437d8007001e00cc00084bd097604c4004814b030a125c3ed87df0f821e540c68fd3071e003c5ed805d17d9052e08e800100062e1c0a68b4d06d608445c9400980660004007811d0006052c0048b93071e2e547e981690f2100260198001005a130425e84bf0976061424b87db0fc21f7c3cd872d0f2a462426f835b0012048a098c007001e00040198131029a2f641b28bfb02d61e6c1c787911fa62ff20a6c04909b2003c00183b100aa465c88f84dd10ee18c42e9844f257219cc308413196b60004098836b17f504c60018b5b0a420004328855f0a6e0d9c5ec4007800204c41fe83f717e22fac0a68bd9032e000409883fd17e20fdc5f5814d17b20d9c003416b80060d9c0848b5b23022e82098c11d0002000c5c88b8d07de2e2c0a68b8702962e4c09887db02d31e6c1b38109169a46045bf414d80ba003a098c003023a00045c88b8d07da0d2c25e84bb119a1a0c24c8169057a2e0a007c14d023a00cc0008003097a12ec0078be317122f840c283fd0262125c3ef87950d323f4c5f28be70ca20c9c0e3400f829a04740198001005a000c95387b10fbe05ac0b68091001e05dc328832703fd05de000803305da142c08e8bfb05ca2e4a0b6c04909b6053408e800100060fb40bb8b9107de) (q (ReplayFast.packedGroup 6 0x3a3c05484451f3a015401a816503e900860148c61003603b401c8391004239dc017911d07fa0e7474540a980523184222838b008e0e5473b8af1256a3a2c748846b1d0100a60668e6701be3a340548029072239dc1ce8e8b01de14dc35740ef81de3a3c0668e670036037c74684450abe18dc2bd8e9107f608a2014c0a90d3603bc7478de10ade037c746821f25d60334733850f0052006c05487ef0e0e1d7c7b7839d0f2e200c745834d090e164a077c39f015103361cc80a98036037c74680ef1d1e3394012806302ba0334222839b071e3a2c73b80f50112168405483250e2e44cc3048f6f1bc24bac11f40ef99ca009406f8e8d00c6057407780f71ccd03be67280ef072a396474582bb057a00841e58e9081ef037c746802501ee0d9c6f08e7101fe0e9c1d882e71ced03fe7388537088a157c2bd92c70df2187a07bc02501be3a3487587171ede087c7f48da681df33941ca804307163a2c7d68e77031215b486887170e423dc440690f90ffa3a042068e9081bf037c747850700360dac0778e671cee0e641388ce481bf161406f8fa681eb06140c4802105763962077c36b1f51038e30a86610bca1b9c01f918a81bf0e5c74740cd845e05da05cc1ad036606d403680e302fe0552058c7bb138d026e0ef8502805700ac0138c12813312043438aa68107145c2af85372372020c1c58fc50662205c1e140838732145c8bc86450ace157c96c929b0a7214dc29a8449019a47fc1ca804320d60f041c583bd0172482c948806fa2ee0aec19190bf0a960196032801b0caa09641d740659d16006c32a4047872e00dc0108065008e0e5412d8aeb22360e641f6838b19ca00ac041801b00dd020e8bc8021010639e473d801b030a16fc12585910d220af472b4083804200ac8bc911b0ada020c749801b0cf2202c38f90d1057a0262041c56d00560614041845b0cf23a12041c80b0e3e006c868406f99d639f47438e9501fa01ba032c5e300360e2c1cc8397008e020c1ca806504ae3a3a041c395008e0e641cb802100ca020c12b8e8a8107020c12b8e7681071a2c2868f7710161c7c041818500564342041c25719c90196010806519c63a1c74187e31cea006c3ea4065804203f41fc80651d2a33ac2938e7c80e700ac037c18502610196010801b22f214340328e9319ce39e42df802b07ae036c7fd84cd1b51019628685c70d1613b46708f770b964412023c04718ce00841ca8e97072e3a741cc9179071633b474d8e7f005606142b6801b21a21c844068678808f0e5474b8021073233b40b58395072e0e64835838b1cfe3a5c6768e9d0ada1c5c7b890f91d12101474840218042011c1ca8d48808f0084023839b1aad011e0108047073a32a2023c58500ca01bc02380b1184d011e032804680df01946aa836b01ea309a032d179184e00b41a5802108fe0d9c6a58d5106b214dc1c681ed1a9a01947e987910f323dc4390837b074e0f0c06d801b221d011e1b58d548043037c6548d53003600840238d5707163534044856d013645e48358c27088e1c5c3908f71101a43e437f827f1a9d011e1cb80219a9203bc0108c2706d6355410f80df1952006c0778021184e35241c78d4d0112111c38c87130e2e1d2c7b780e10e3600b419d8d25031a07ac023806f0e0601cc6958135008a020a077cd4901be0e9407b8d5501de309c28c8d4906ce352c6a88537076203fc0c8875a81df03bc07bc0df1952151c1b58c27016203d686683651a95037e1cf8d51073235246a98d5700360e446a680df01ea15b46a4850f1eee234c3458f7481eb202c3cb9179184e17dc40a836704ea08446a540df9aaa0dac61380ed06ca21146a5408390fa037c041818b12ed037e00d897880430e5c6a480df004203be8bc8d548043006c28e839f19520e3c6a68089005a0e6c19d850b069a11bc3c887950132203c15e8017004208b41578d251a7a07ac29585c90e9217d42b582f881bf006c1cd839f0cba0af40d480990b4102c604d8d49005a355c6aa822d006a006c2df83651aa2352c02a878d01620e341d881531aa60d7c27b8429085a10fc1848d4f066a0fbc7cb8fd31f32008c3c884eb01ea4532058c09b1a9235546ab802d0b7e354400d80a10a0e35341d282e907ae135c1d39124813735546ab838b072a35346a9856d20d619e44018f7121f2353c2028d5080df006c89182692399019629b83ed1cca197421b84d7025605e200bc01b00ca005c0378fdd14b501be03280170df201bc0c8801b0136293c4138fb12632274c3c28283038a078414c830b05f609dc2d08a51046e0bc204dc01b00ca005c4d8813900ca005c00d90ab13a648541948065002e006c53089b103b601bc37884cb250a3ec42d081e51086057c187831112ba1f9458280dd01190196077801b013625747ee8a5b03ba01bc4b386ed0506064441c87e50f06019485581612492298452887150b420ca43338311207216e40af80910c2600fa032c06f01de006c04d895d1fba296c41c87e9104a1dec3f887e503ba259c376828304ce293c195861b021e26c40588f6115c6436c8f181390b76152403280df03fa108401f80f700ba1d44177831a813701bc077828304ce259c7ee801b051e25dc147801b0296006c42b86ed21560584924897d12de44642d0815f1086201c14083c70fca17942f485b902ae) (ReplayFast.packedGroup 6 0x42c44b91771f8a146400983070bce084c1e1401393a6042c19986d70662070c16c82c300264a6c156401393a64b6416182ab003a274c08583330dae0cc40e182d9002607c408981c51f8a45e428c83e30106006c030892d084e00a42ed8aaa802714642b2801303e900067ee8651019a00cc00080e2806707b407582110ca214e428a834125b200ca000c65108be000437785470ca2033410884610036432c0a5800901620a1c7a88a728003006c066897703da14e428a865106824b640758211000200ce07a82788003151c328821108c200cc56b80c108be27cc00090cb1ea22bca019c5470ca2084423086ed050e117c4ec90cb1ea22b22000c1ed0a6a20fc108865108c203340978515068200cc36480e70dda1bbc0c98505132e2c0c59c816708be27cc865800115e503d60e686dd08bd03ae32885152156177a066c2bd22ed01ce07e80728133186c16f863e8127145c939407d8ce219bc2ce8864802b42ac417801524da01f428e84d50b3615dc06683bd20c501f6417807d2206024c32183c28127147400a90bd00ee01d41cb926d0b3615dc1de83610c8601141cd85ad073e03a400d90d90caa026409485f880fb01f428d855d0cb101f67d881c5104e1be400a864301ea15dc2b987f721be01f200ac397002a1bdc36c86d7020a14741cd926d220607a4899809322ee42ec0f281f9039607346d58786812749b488181e92266190c08482bb056a0cc404980ea8213190c8998585073e0f0c808801b01761862082c3970df2005619b81c503823e1485f83330a3a190c08280f509ee13f42bb85730b2e15e43fb88370736005443786270e4e189444f8019057a1ddc15d82db034a36f41534105866e071485f851d0c86041427b84fd0ae64b643fb801510de07a402f8363088614f2082c51d266903d6082803301e9041637c812481eb1be43ab40dd803602f2019c0dd24da440c2fe803281bb04dc19340a783aa210c7da80a681b3131408e404f809e42ba05dc01b001242ac92483151fba21a42d0884120a20a0491440798df23d2a018d179006201e479f80b98b7e02be00d8008806345e401a8fdd006245dc4e9833106664a64668807b08be070c36b80552386299c90591d1003619548f840319fba45e48a28227006a01e400d8191001222242df8e9b1b9200c471085e7020a02a40f28827077a0cd4074845f10da050c21d91cb1e2a3cd4299823b017502a603d80cd078500c62df801b00c615bc13489b714fa076c3ac88d901ea036c04380311a4501e600d91791e92002403c8551046101e68bc81911fba00d47a4807b10f601540548f1706ca3bea004d225017a02bc4bc826514fe271c0eb800900f245dc85e829715861d9c42184910eda1fa43f287e70ef61e0c39c831515324164136880713be09a408c90db229d02be4e380af09220362057c0af0616274c0578ac10616232c464833106664a640e086d70daa2b0c4358a99201e0c1454682990d2902be09380af026604e409d8a8d156202e496a845104460acc4e940b9815e04e454680db03ae05f446588c915820c4c3f387392156058456180a7153102be06d81d702fa005c46588c9015e2b0418987e70e7242ac56180a71532058409540af83ae005c0c8806d099e1fa43f387eb0fe21cc439c8723017205540c780dd015e04241968a8d06de29fa093caa9024e18dc4e98079250a0c2c4bc89c714f61682093cac1138e005c093812b8c422a32093caa91582049c4e381db09a2232c464924902c242ac2d08a9920ba2b0a093c48f091a16841928ac2824b140432d40a7892221ac053906c823b1e04093410f87620e9201bc0a1006d0046008813c8217146493b41058382067a004c217001103fe2de811c81ef10040d340f580362042077d26d22660412075c1c510dd03964be89cb15861ef456240e380362292059c6f30c921b8a054c0a907850256071874880f3209c5604037822e11fc0c28094804300dc8358021080a3f1419989d322ea117c36b8a66806f41ac0108af5083200dc072841b01d601fc059810a806f0f048358021080a104401b807f071601d423b906b0042104420c81a901b6082c1cb8af50d7e10143e480ef00f203d42df8ec119f6116c75c40f59d86090467e40ef80363b3c7668cf901ee3ada010d06b0f92455c07787c920d603d420f884b083a0e5c8a2807f042e0ad471580211d8e3b246d680ff058e16fc1108af681ff3b1c7648ec51d9622042df816c81ef141c2df820c81eb0e541cc801b0c3103be077803707160ef4066807a81df0e9c1cb906b0dc21b641da83b3110603bc1cc82b1072a0eec2e281250bfe45e48a2834901ee48c407a8ecf19f23ac475b8daf0a0e14a42b6837b03d6419a07bc5c511060e5c8358ed119f63ae47598db10ada0dec0f585310e1a1d1428686031da503d603c85510b8503be1a7906a81bf18140df40d38c9e1aa42ef40cd80aa0532054c0d304d5013e20a804e805311140148c6122920086054802918c200841cb8e67088a00d40fa91791d1a0d94738805502c902a60148c610042064400d91791d1a03b4972804525d629fc2a88a810cb20e6c1608148804300a463081910036369c8bc8e8d0a56089c0f58e8f23f6141c0548e670042339401680cd01b64b9414a83d711b503360148c6122f2369c0f58e8d0a56))) (q (q (ReplayFast.packedGroup 6 0xe6c12640438a22143475383971da1010600692b0807b003401c40339bce00c60be82b704f638b200fc00d19f600e410585111f221e4c7ca801b073a0e441cf8ecd1d7243d476840118d3e1502006d0ab002e45dc85f86e503ca15a41328fb124920f0400d80090b4200342158a9714fa271455f8abd0cce168c0e983bd1542031c0838a8b002208ac22f4011954203441038aae801b492400d85a1001242fc36b86e503ca15a413291771f62075c1de91dd0fd21f3c006801113962b14551862123be2a440688ab28023006c01492490b42075c00491dd0fce1ce43f287830fd21f3c3f680110922007c19489df050241b433388070b72028402486450c720b246d58a8e803f006c4dd88b914ea2a6c549808b23be2a140688a94801b492400d85a103ae00241e081e51f6247743f387390fca1edc3c187e9104a0ef48bb830b002215a413280f9003e117c0068491006226ec45c8a7515362a4c19685a30116476c2a882a120922a142c4810d06a60d5c061861505a6015a018c49103ae00441e0826d13be41b408b8299014219148ce80f303e222ea006c46107da117c2168a83153a272c5628aa30c4200348248a9115720d4c904401f8062007c32f84f3072e0e641c588bd008200448ce86450066441c7fb81df01b100ce00883990c8a0f0401883970716007c45e84592216197c27783bd0e6e08941b0918f0d11007e01883990782004402181e5104e45dc8ce864501e6127c157801e80630184008803120d602dc1de8235007a099402183990c8a46741ca838b078207940c09177217a016c36a804700c500c6008803d04ca010c1cc8645072a0e2c1de83c1008a209c0498033006247fc0d0806e80c7160c15d806480c30044034403d877a03441ca8399071600440f28181233a191407986d70daa032406582d708f63e948358043056e00f4212404784c207a2022d19d016e15541a840338a2e49da018c5170abd008e043870b2305007606f860a8023209c00d800904ca01fc8bc83bd07820074066807701da03a4078806301b642f485f86e50dae008c0188373071e0e2c35c80450022272c4db89bd054202f2008c5510036085c4158f6303b600cc3f487e50b4e16e441287b711be011c5518a77065a043492484c90d961684008846d153d011e19e87b70b72154400d8357143a0eb44568a83052206f42c3810d07921d9a022c03106e6006c004806301e201fc1e090bf0dca008c2a886d7217a09941de801d01da03a453e8aa1157e1e9c1aa8a1d06a62abc3dc862d0fae492400885a1207e2ad2018c01b0012018c078807f078242fc37280230aa21b5c85e826522f20ef400e80cd00ee03b40748031118a29f45508abf0f4e0d541ab8353155e1dd43169249089a112c00885a1220e482c8e18655156a056c44e8ef31b220dd40b1403180fe42fc36a80450036002403180f107821b9401185510dae42f413283bd003a01dc07680e90062272c4db89bd1376199c3d3835506a627043ba862d089a004404f83c51386134c2d04031a17e1b54022806301e20f0437280230036002413283bd006200ca022c01d00fe03b407480f102ea05c4442403383b615448ed82e30f9500c600d800900c603c41e090bf0dca008c2a88f630fd21e941b8834b03b6169c1a9882b06620c2c1de801d01da16141d2847f249216840188a93150a0d540618a948063036c0af915114de04fc8434023a17a099400d80db158a2a044e48abd1ec6076c3f487e50fce08c492485690f4a1e0c39c80b90b422a6c82c83710922201c144823d04da1004843401da17a006c00482650782007401880f100fe03a43b7842f012e008c1c58395008a01d403b80ed22f20cc43608f370b0600cc32a840f0a0500ce3368770806301fc85e803122f200741ca838b00ee01d423b801b078201140048f3724921952018c82701e203a403f8077077a02c41e0845f21ce10b48a2801d008a0e2c0768033117a011c1ca807501360fb423b801b019a45e400488dd217a0cc40188a0d055e01840418f2f048e392a041c01b017218ec11840619b8e16fc6e24033a0d60072011c40502d1007600e9179008a006c00485570782008c07880e901da01fc03b807500c20f04041840322f203c407480ed00fe01dc03a80cd00c20ef40588265003a011435c83c1104e047c197842d066202d40a18533228a00c401980b91cda3ba471a863b05f900ce7358ee71c66091c6dc401d806645e403f8077019a011435c83c101b600b400d8265003a02741a687990e4202ac042824902ea0cd40a3882708bd027604e801c80470fb4041401d806645e407880e901da01fc03b8075019a01841c680450d720f0401180ad003a0f72056c2bb22ed008e132801b005a036c1a687990e4202ac056808502fa008c3e3876f020605cc85e84b881632184436409d87da0f04041c82708c100ce00d917901da0114004803300fe03c4074807700ea033403083bd078209940418d231a2a209c674847f247232d42188331055e0952041c0b9238e21b468b4061877a01141d28061013a4424238867a80c30ef41d2809d2212008c3b78478806734142df8d06803b02e43d940139f8a274c0858333066245dc44b86d703860b6400992d10036001e004905101c6001c14389b70c4229ca009c331038a070419986d513a6) (ReplayFast.packedGroup 6 0x5400b80130469005600b822f1fba002415a82bb058200f4001801b0a3e42ac00a89d3006a48e401981108023057c3748491002100ce087802a803b006c00e40118022046419c402f9fa21f9c40d87390fca1e0c0ee86f10cce41b4997826d0f16277c188883d1faa029407d918305361d7c3ae872b101e04842f9802380464782008cfd10fce1ce40ee8011023609b2011c61b06563f443f3881b0fd220943bd87310fca1bc416f91e325da480c04c91d70b9203ec035854d226e1d4c3a8872b101e1dcc09185f5053e03fc99740158f564c6422f401189223f443f3881b0e721f943c187f10dd60ca499789df02be41b4333878b01461a5c2e481ef0086023405f8022801f03543b14009802200240ff80148013002400780170092422c03c808f0029003e004801124da003c1db8058801f00541cb839b0012005c024908b087a0044936916303f6017c39e800f1fb60adc15a827c801300ac1cf839b0012005c0c8804900664a1400a804b0c560452004c01b0012011c2c2803b13a5002600485a10022161402680170092080401b802f0072154414081d7234a05842d18a748097004493692ef00950136008926d002e0644024802b0097085406b803280230134008884f009501362cb8599002e01240c8804b00be458437b80ce8097064408080328023005c379804b009216642cb816f0022207a025c017026e01f40c880b28093000c11a4047842a00aa022d02d0fd220943bd86ef05be04e48f1825f053a1082021c32d01820172006c00d0281010600682448077003405d4039801a414201bc00d01c500d600680e4806700344374031801a4462017c00d10d100b60068de6805700341e14027801a215a012c00d10a90086006897c803f00344bb401d801a252200cc00d12f5002e006896e800f00344b54003801a00d403d80030322014a001c0030036003401a807b00aa02041198f97228a06447ee84fb01520f0c0038383003a1962001c00d010207cc0068fdd078600d403d805500a2020411991450006002c0548383028a15141f185d50bae078c932400b85621b142eb85fb0e6d000e00680810466000c8f786c4800700347ee83c3006a01ec02a8081046645140548383028a21d42a2845f08c20c0c1f14001803231a4000839718ed000600080030b7e006c283801918d2002c6098395071631cc6368c5b02f61c144058809100a1c7c4078701004231e4160801e8043141c31d868b0405007e1058c1d0056434200cc01b18b6002c60980010006007c105803718e6008463884d7003231e431d84011556213400689710016304c01b8c730002000c2d080a307360e3434c8c77004e31b200ccc710042007c105801b004a14840058c13006e31cc000834b07ee31bc0698071007610dc00c804c804f15b43c887931ee23e541be918708c644e2012c01f0416008400d8c710016304c01b8c7300020d2c0128c6f217201c2012c00b182600dc63984d7154e00344b881dd099e1f9c40d82b7189e178c2e8924b20ee0e34556842d18da08e44f283d10cca44aa010c00b1826006c00f820b006e31cc000834b0042104c8fa402187da002c609801b003e082c01b8c7318b60004001850b18f218ec1cd8c771fa61e5440781ab18de100c638401f856a002c609802d058231e462d8c4f004a31dc2e4864118e60084637840b00020d2c00f90b923e9009662d800100060b0463c863b0036147415a8585215649247e289d301de18a2010c001000618ec285834b07ea0bf42d7842d055230e200fc001069601c2005c00b003e31042b780010006003401c820b073a0e646398c6903921e4c7ca8678803f316c00680390416000400183991bce0e741cf8c6902fa31cc63b850b04f6313c15b8c790c761a2c07b400b873e31da000cc710002004a002c5870129000e72e8ec700423a9c012850f0006082c017801f19f6009c766824d07fa09ec40a8e2d0f321cb40028c7500160adc7694027804a007c67d838d1d7200847538003041600bc01388150f223dc41bd83a7001a46ca013c0030416008475384011da614841fb8ec101a60cca00fc39d1d9a00940108ea70006082c01783fd102a1e447b883911d720284287800d003e3b4c01880331bda289486e8ec108c6101c22e92fa804b3b1c7688fc5001a000c10580211d4e0e6c76683fd073e33ec1c78eb90036274c199833100e6117c36c81c51d8210dc43740218006082c0108c7502a2009c00683971da20e648358cfb072a0e2c2198ecd049a3ae44388873128a15b403380251d82103476986bf0d1626ba012c08901fa420487c40038082005c0018ed118ea003401c8cfb004a08d400d80e100863b340228eb907164b8c0384045801a00e467d856d221e1c8440682c10dfe3b4a021c00d007233ec02183951d4d010e63a834b071a3ae416a83a710b1000e0208c750086003401c8cfb072e3a9c1c78eb90112000c3908799068e0112020c07f19a208b46d8800d042e0104857812d00aa3b0415a8eb3047638b2020c02100824352022c2c11da5010e1cd8ecc8017082c0108ea700163b3400f818501b9002e0108ea7003e0114105800b00850116006804f1d8d010e76880211d4e3e443c88f71003e00341c68eb906f60e9c8d98ec68017100402180470016006c050804508dd011e050804b008b)) (q (ReplayFast.packedGroup 4 0x12401c801b015e49242d080070006002401488dd1086008c3f487e50bd617344128bf71e821b2c01b4001815e006c00390ab0002003e55f89cb008a2b12001c01b00220c4454d4001815e006c009800724921684001846100920fb401c802b0662011c02181c1046e00b41178035007a003c036800118620c442a88a9a8057006c05780072492168418583150022008c4e2814f1515008e00d80af0922008c4dc802f1375008e00d80af0922008c54288b5116600ea007c01b138a1e2c4dd40078092003c4e982bd062a1be47a580070055012614380ae808b188414380391521004600d80af119e234454d8abd00222722020ca9713760114542400f843e0102003c00f000d01060208006808f11f40034043912e001a01ec243000d00e67bf8006806b081400340158182031405540079fba001c18a89d3007a00d2003c007003626da003c007215600e2003c01b1fba001c53e81e11f620052003c5a100863f740578a7d062222bc4568011000d010e00d8a74807b42ac00a803980362a0a00ac0150036001a00ad249054a005401c828d136e22bc4568a7500770c44008403991ca239c0538ace802b0c540b0801515b60a345404015803600544db40378b7216fc0864035803629f2019c1dd03b6007200ac04514e5004e15d82c10006) (ReplayFast.packedGroup 3 0x7ee8017015e006c0008003001a00e42d1832d003a007c00c80330de200940139249215605842d08021001600c416784910cce057c14088070fca1f9c01f8b050b121ce430986170c7209b4048800502361c5c00a40038036274c18592850b421be431b8001003e484c855800b0042199c96582810a1a02bc00d8001003e00cc333849102be00743788843160a4b2c3f287e70f061ce417a905904da0bac043811b0e7d000600b801b015e001c855800f0002002419881c1009200e40238043046e00d401e801b249216840038003005223743c58040801300041858315057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25414 : (runProg 6 (evenMask 217) (s25414,get4 s25414 0) p25414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h92 h96 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R Z5070 u120 120),Z948,Z948⟩,⟨Z2156,Z6699,Z2156,Z2156⟩,⟨(R u90 Z2998 90),Z7457,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4096 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1186 24),(R Z5325 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2349,Z6845,Z2349,Z2349⟩,⟨Z3175,(R (R Z7673 u44 44) u92 92),Z3175,Z3175⟩⟩,⟨⟨Z429,Z4488,Z429,Z429⟩,⟨(R Z1494 u95 95),Z5701,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2537 113),Z6992,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7782 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z677,Z4801,Z677,Z677⟩,⟨(R u102 Z1899 102),Z6125,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z7148,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R Z5124 u120 120),Z979,Z979⟩,⟨Z2183,Z6729,Z2183,Z2183⟩,⟨(R u63 Z3037 63),Z7487,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4180 u120 120),Z247,Z247⟩,⟨(R u90 Z1262 90),(R Z5393 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2379 102),Z6880,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3209,Z7691,Z3209,Z3209⟩⟩,⟨⟨(R Z483 u26 26),(R Z4664 u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z5835 u120 120),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7034,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3380,Z7814,Z3380,Z3380⟩⟩,⟨⟨Z711,(R (R Z4905 u76 76) u86 86),Z711,Z711⟩,⟨(R u102 Z1968 102),Z6279,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),Z7304,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,(R Z5187 u120 120),Z1048,Z1048⟩,⟨Z2225,Z6782,Z2225,Z2225⟩,⟨(R Z3095 u44 44),Z7622,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4292 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5415 u86 86) u120 120),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6927 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3229,Z7720,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z550 79),(R Z4728 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5868,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z7101,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7848 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4946 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6519,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u24 Z2874 24),(R Z7390 u44 44),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3697⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,⟨(R u24 Z1092 24),(R Z5207 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6824 u44 44) u92 92),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3125 63),(R Z7642 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4352,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1414,Z5593,Z1414,Z1414⟩,⟨(R u49 Z2510 49),(R Z6974 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7740,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4772,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u100 100),Z6027,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2695 u120 120),Z7122,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3525⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4998 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2122,(R Z6611 u44 44),Z2122,Z2122⟩,⟨Z2961,(R (R Z7429 u44 44) u92 92),Z2961,Z2961⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R Z5080 u86 86),Z952,Z952⟩,⟨Z2166,Z6711,Z2166,Z2166⟩,⟨Z3005,(R Z7463 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4112 u76 76) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1194 24),(R Z5345 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2355,Z6854,Z2355,Z2355⟩,⟨Z3186,(R Z7677 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z441 65),(R Z4504 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u95 95),(R Z5705 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),Z7000,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7788 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z691,Z4811,Z691,Z691⟩,⟨Z1923,Z6139,Z1923,Z1923⟩,⟨Z2764,(R Z7163 u44 44),Z2764,Z2764⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z989 24),Z5137,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2187,Z6737,Z2187,Z2187⟩,⟨(R u127 Z3051 127),(R Z7577 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z268,Z4224,Z268,Z268⟩,⟨(R u90 Z1268 90),(R (R Z5400 u86 86) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2385 102),(R Z6889 u92 92),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3215,Z7695,Z3215,Z3215⟩⟩,⟨⟨Z492,Z4680,Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5847 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z7067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7834 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z722,(R Z4917 u76 76),Z722,Z722⟩,⟨Z1989,Z6311,Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z7339 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3898 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5191 u120 120),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,⟨Z3100,(R Z7626 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4301 u86 86) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,Z5439,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6936,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3236 63),(R Z7725 u44 44),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4735 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5872 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z7108 u92 92),Z2652,Z2652⟩,⟨Z3467,Z7852,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4950 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2089,Z6547,Z2089,Z2089⟩,⟨(R u49 Z2921 49),Z7396,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4036,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u24 Z1130 24),(R Z5255 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2304,Z6829,Z2304,Z2304⟩,⟨(R u63 Z3136 63),(R Z7648 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4360 u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1454,Z5633,Z1454,Z1454⟩,⟨(R u49 Z2515 49),(R Z6979 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7757,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4783,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1828 36),Z6051,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7126,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3546⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5032 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2134,Z6627,Z2134,Z2134⟩,⟨Z2976,Z7434,Z2976,Z2976⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u81 81),(R (R Z5085 u86 86) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2173,(R Z6719 u92 92),Z2173,Z2173⟩,⟨Z3012,(R Z7474 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z225 65),Z4132,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5351 u86 86),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2364,Z6870,Z2364,Z2364⟩,⟨Z3197,(R (R Z7681 u44 44) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),Z4632,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z5822,Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z7008,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z7793,Z3328,Z3328⟩⟩,⟨⟨Z697,Z4879,Z697,Z697⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6155,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2777 u38 38),Z7167,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z5174,Z1006,Z1006⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z7592 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4256 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1320 90),(R (R Z5405 u86 86) u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2390,(R Z6896 u44 44),Z2390,Z2390⟩,⟨Z3221,Z7701,Z3221,Z3221⟩⟩,⟨⟨(R Z507 u76 76),Z4696,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),Z5853,(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,⟨(R u49 Z2610 49),Z7073,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7839,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4921 u76 76) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2004 104),(R (R Z6476 u44 44) u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),Z7350,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),(R Z5196 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2271,Z6812,Z2271,Z2271⟩,⟨Z3111,Z7631,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z340 79),(R Z4307 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5452,Z1366,Z1366⟩,⟨(R Z2477 u44 44),Z6944,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),Z7730,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R Z4749 u76 76),Z579,Z579⟩,⟨(R Z1762 u100 100),Z5991,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2664 36),(R (R Z7113 u44 44) u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3503⟩,⟨⟨Z758,(R Z4958 u76 76),Z758,Z758⟩,⟨Z2107,Z6563,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z7417,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4049 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1168,(R Z5311 u120 120),Z1168,Z1168⟩,⟨Z2338,(R Z6834 u44 44),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z7655 u44 44) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4444,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1468,Z5646,Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6983,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7762 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4792 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6071,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z7133,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z5050 u76 76),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2142,(R Z6675 u44 44),Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z7444,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),(R Z5099 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2177,Z6725,Z2177,Z2177⟩,⟨(R u63 Z3024 63),(R Z7480 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5360 u86 86) u120 120),Z1235,Z1235⟩,⟨(R Z2372 u38 38),(R Z6875 u44 44),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3201,(R Z7685 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z460,Z4648,Z460,Z460⟩,⟨(R u96 Z1530 96),Z5831,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7030 u44 44),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3373,Z7804,Z3373,Z3373⟩⟩,⟨⟨Z705,Z4899,Z705,Z705⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6167,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2796 102),Z7172,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5183,Z1025,Z1025⟩,⟨Z2218,Z6768,Z2218,Z2218⟩,⟨Z3075,(R Z7600 u44 44),Z3075,Z3075⟩⟩,⟨⟨(R u102 Z291 102),(R Z4267 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1324 90),(R Z5411 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2397,Z6900,Z2397,Z2397⟩,⟨Z3225,Z7709,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z518 15),(R Z4712 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,(R Z5863 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z7079,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z7844 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4939 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,Z6499,Z2029,Z2029⟩,⟨(R u24 Z2863 24),Z7359,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,(R Z5203 u86 86),Z1085,Z1085⟩,⟨(R (R Z2290 u76 76) u100 100),Z6817,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3121 u92 92),(R (R Z7638 u44 44) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),Z4324,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5504,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u104 Z2497 104),Z6970,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3250 127),(R Z7736 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4765 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1773 36),(R Z6011 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2669,(R Z7117 u92 92),Z2669,Z2669⟩,Z3519⟩,⟨⟨(R u15 Z763 15),(R Z4962 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2113,Z6587,Z2113,Z2113⟩,⟨(R u113 Z2947 113),(R Z7423 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4064 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5320 u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2344,Z6838,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7663 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4460 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,(R Z5651 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6988,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7767,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4796 u86 86) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),Z6091,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),Z7139,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩,⟨⟨Z937,(R (R Z5055 u76 76) u120 120),Z937,Z937⟩,⟨Z2146,(R Z6687 u44 44),Z2146,Z2146⟩,⟨Z2992,Z7451,Z2992,Z2992⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z5073 u86 86),Z949,Z949⟩,⟨Z2163,Z6703,Z2163,Z2163⟩,⟨(R u90 Z3001 90),Z7458,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4100 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1188 24),(R Z5326 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2351,Z6846,Z2351,Z2351⟩,⟨Z3177,(R Z7674 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u95 95),(R Z5702 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6996 u44 44),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3321,Z7783,Z3321,Z3321⟩⟩,⟨⟨Z688,Z4808,Z688,Z688⟩,⟨(R u102 Z1900 102),Z6127,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,Z7151,Z2750,Z2750⟩,Z3589⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3858,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z980,Z5126,Z980,Z980⟩,⟨Z2184,Z6730,Z2184,Z2184⟩,⟨(R u127 Z3045 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,Z4184,Z249,Z249⟩,⟨(R u90 Z1264 90),(R Z5396 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2381,Z6881,Z2381,Z2381⟩,⟨Z3211,(R Z7692 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R Z484 u26 26),Z4668,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5839,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7035,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3395,Z7816,Z3395,Z3395⟩⟩,⟨⟨Z719,(R Z4906 u76 76),Z719,Z719⟩,⟨(R u102 Z1970 102),Z6283,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),(R Z7320 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3652⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3884,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1064,Z5188,Z1064,Z1064⟩,⟨Z2229,Z6783,Z2229,Z2229⟩,⟨(R Z3096 u44 44),(R Z7623 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4296 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5416 u86 86) u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6933,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z7721,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4732,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z7103,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,Z7849,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4947 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6531,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R Z2880 u40 40),(R Z7391 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3701⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨Z1096,Z5215,Z1096,Z1096⟩,⟨Z2295,(R Z6826 u92 92),Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z7643 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4356,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1416 u26 26) u32 32),Z5594,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u49 Z2511 49),(R Z6976 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7744,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4780,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1815 u100 100),Z6031,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7123 u44 44),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3528⟩,⟨⟨(R u79 Z788 79),(R (R Z4999 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2130,Z6615,Z2130,Z2130⟩,⟨Z2965,(R Z7430 u92 92),Z2965,Z2965⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R Z5082 u86 86),Z961,Z961⟩,⟨Z2169,Z6713,Z2169,Z2169⟩,⟨(R u90 Z3006 90),Z7465,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1195 24),(R Z5348 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2358,Z6855,Z2358,Z2358⟩,⟨Z3194,(R (R Z7678 u44 44) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z7004 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7789 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4812,Z693,Z693⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6147,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2768,(R Z7164 u44 44),Z2768,Z2768⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z5167,Z990,Z990⟩,⟨Z2188,Z6738,Z2188,Z2188⟩,⟨(R u127 Z3056 127),(R Z7583 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4232,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1271 90),(R Z5401 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2386,Z6890,Z2386,Z2386⟩,⟨Z3217,Z7696,Z3217,Z3217⟩⟩,⟨⟨(R u90 Z502 90),(R Z4684 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5848,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7070 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7835 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z723,(R (R Z4918 u76 76) u120 120),Z723,Z723⟩,⟨Z1990,Z6319,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z7340 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3902,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5192,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2240,Z6790,Z2240,Z2240⟩,⟨Z3105,Z7627,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4303 u86 86) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,(R Z5440 u120 120),Z1349,Z1349⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z7726 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4736 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,Z5955,Z1712,Z1712⟩,⟨(R u36 Z2653 36),(R Z7109 u92 92),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z4951 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2090,(R Z6551 u44 44),Z2090,Z2090⟩,⟨(R u49 Z2926 49),Z7413,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3716⟩⟩,⟨⟨⟨Z152,(R Z4040 u120 120),Z152,Z152⟩,⟨(R u24 Z1132 24),(R Z5307 u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2318,Z6830,Z2318,Z2318⟩,⟨(R u63 Z3138 63),(R Z7649 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z390,Z4364,Z390,Z390⟩,⟨Z1456,Z5637,Z1456,Z1456⟩,⟨(R u49 Z2518 49),(R Z6980 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7759 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4784 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1834 36),Z6059,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2700,Z7127,Z2700,Z2700⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5039 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,Z6659,Z2135,Z2135⟩,⟨Z2977,Z7435,Z2977,Z2977⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u81 81),(R Z5086 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2174,Z6720,Z2174,Z2174⟩,⟨Z3018,Z7476,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5355 u86 86),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2367,Z6871,Z2367,Z2367⟩,⟨Z3198,(R Z7682 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),Z4636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1520,Z5824,Z1520,Z1520⟩,⟨(R u113 Z2568 113),(R Z7027 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7794,Z3352,Z3352⟩⟩,⟨⟨Z702,Z4885,Z702,Z702⟩,⟨(R u102 Z1957 102),Z6159,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2778 u38 38),Z7169,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1012 82),Z5176,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2212 u44 44),Z6746,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),Z7594,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4261 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1321 90),(R Z5407 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2391 102),Z6897,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3222,Z7702,Z3222,Z3222⟩⟩,⟨⟨Z512,(R Z4700 u120 120),Z512,Z512⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R Z5857 u120 120),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2621 113),Z7074,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z7840,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R Z4922 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2006 104),(R Z6481 u92 92),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),Z7351,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1078 24),(R Z5200 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2274,(R Z6813 u44 44),Z2274,Z2274⟩,⟨Z3114,Z7632,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5490,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2478 u40 40),Z6961,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),Z7731,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z582,Z4751,Z582,Z582⟩,⟨Z1765,Z5995,Z1765,Z1765⟩,⟨Z2665,(R Z7114 u92 92),Z2665,Z2665⟩,Z3505⟩,⟨⟨(R u15 Z759 15),(R Z4959 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2108,Z6567,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z7418 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3722⟩⟩,⟨⟨⟨Z162,(R Z4051 u76 76),Z162,Z162⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5314 u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2339,Z6835,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7657 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4448,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1469,(R Z5647 u120 120),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z6984,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7763,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4793 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z6079,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z7134,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3559⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R Z5051 u76 76) u120 120),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2143,(R Z6679 u44 44),Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z7445,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),Z5100,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2178,(R Z6726 u44 44),Z2178,Z2178⟩,⟨(R u63 Z3025 63),(R Z7481 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R Z5361 u86 86),Z1248,Z1248⟩,⟨(R u102 Z2376 102),(R Z6876 u44 44),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3202,(R Z7686 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z470,Z4652,Z470,Z470⟩,⟨(R u90 Z1532 90),(R Z5832 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2572 113),Z7031,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R Z7809 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z708,(R Z4901 u120 120),Z708,Z708⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6255,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7297,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3880,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1027,(R Z5184 u120 120),Z1027,Z1027⟩,⟨Z2219,(R Z6774 u44 44),Z2219,Z2219⟩,⟨Z3086,Z7604,Z3086,Z3086⟩⟩,⟨⟨(R Z294 u86 86),(R Z4268 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5412 u86 86) u120 120),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6917,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,Z7710,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z519 15),Z4716,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z7081,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z7845 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4940 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6503,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u24 Z2866 24),(R Z7365 u44 44),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R Z5204 u86 86),Z1086,Z1086⟩,⟨(R Z2291 u76 76),(R Z6818 u92 92),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3122 u92 92),(R Z7639 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z353,Z4340,Z353,Z353⟩,⟨Z1402,(R Z5506 u120 120),Z1402,Z1402⟩,⟨(R u104 Z2498 104),(R Z6971 u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3251 127),Z7737,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4766,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1791,Z6015,Z1791,Z1791⟩,⟨Z2682,Z7118,Z2682,Z2682⟩,Z3521⟩,⟨⟨(R u15 Z765 15),(R (R Z4963 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2115,Z6595,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z7424 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4072 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1181 u95 95),(R Z5321 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2345,Z6842,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z7664 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4464,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,Z5689,Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6989,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7768,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z669,(R Z4797 u86 86),Z669,Z669⟩,⟨(R Z1894 u38 38),Z6095,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7140 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩,⟨⟨Z939,(R Z5056 u76 76),Z939,Z939⟩,⟨Z2153,Z6691,Z2153,Z2153⟩,⟨Z2994,Z7452,Z2994,Z2994⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z5075 u86 86),Z950,Z950⟩,⟨Z2164,Z6705,Z2164,Z2164⟩,⟨Z3002,Z7459,Z3002,Z3002⟩⟩,⟨⟨Z194,(R Z4104 u76 76),Z194,Z194⟩,⟨(R u24 Z1189 24),(R Z5340 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2352,Z6847,Z2352,Z2352⟩,⟨Z3182,(R Z7675 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),Z4496,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u95 95),Z5703,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2541,Z6998,Z2541,Z2541⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4809,Z689,Z689⟩,⟨(R u102 Z1905 102),Z6131,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2753,(R Z7158 u44 44),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z987 24),Z5134,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2185,Z6732,Z2185,Z2185⟩,⟨(R u127 Z3049 127),(R Z7574 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,Z4188,Z258,Z258⟩,⟨(R u90 Z1265 90),(R Z5398 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2382 102),Z6882,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3212,Z7693,Z3212,Z3212⟩⟩,⟨⟨(R Z485 u26 26),Z4672,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u96 Z1542 96),Z5843,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2594,(R Z7056 u92 92),Z2594,Z2594⟩,⟨Z3403,Z7817,Z3403,Z3403⟩⟩,⟨⟨Z720,(R Z4914 u76 76),Z720,Z720⟩,⟨(R u102 Z1975 102),Z6287,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2821 63),Z7331,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z5189,Z1065,Z1065⟩,⟨Z2230,Z6784,Z2230,Z2230⟩,⟨(R Z3097 u44 44),(R Z7624 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4297 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,(R Z5417 u86 86),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6934 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7723 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5870 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7106,Z2645,Z2645⟩,⟨Z3463,Z7850,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4948 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,Z6535,Z2083,Z2083⟩,⟨Z2912,Z7392,Z2912,Z2912⟩,Z3703⟩⟩,⟨⟨⟨Z146,Z4028,Z146,Z146⟩,⟨(R Z1101 u18 18),(R Z5219 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2300,(R Z6827 u92 92),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z7646 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R Z4357 u120 120),Z380,Z380⟩,⟨Z1447,(R Z5595 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2513 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3264,(R Z7754 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z633 15),(R Z4781 u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1821 36),Z6039,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2697 u100 100),Z7124,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3531⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5001 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2131,Z6619,Z2131,Z2131⟩,⟨Z2966,(R Z7431 u92 92),Z2966,Z2966⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u81 81),(R Z5083 u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2170,Z6716,Z2170,Z2170⟩,⟨(R u90 Z3007 90),Z7466,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4120 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1198 24),(R (R Z5349 u86 86) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2360,(R Z6858 u44 44),Z2360,Z2360⟩,⟨Z3195,(R (R Z7679 u44 44) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4624,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1508,Z5818,Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z7006,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7790 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z694,(R Z4835 u120 120),Z694,Z694⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6151 u44 44),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2774 u38 38),(R Z7165 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z999 82),Z5168,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7585,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4253 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1287 u81 81),(R Z5402 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2388 102),Z6891,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3218,Z7697,Z3218,Z3218⟩⟩,⟨⟨Z503,Z4688,Z503,Z503⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5849,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2606 49),Z7071,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,(R Z7836 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z4919 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2001 u40 40),Z6343,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7348 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5193 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2241,Z6791,Z2241,Z2241⟩,⟨Z3108,Z7629,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4304 u86 86) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,Z5442,Z1363,Z1363⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6941 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),Z7727,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z567,(R Z4744 u76 76),Z567,Z567⟩,⟨(R Z1737 u38 38),Z5959,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2658,(R Z7110 u92 92),Z2658,Z2658⟩,Z3500⟩,⟨⟨(R u79 Z751 79),(R Z4953 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2104,Z6555,Z2104,Z2104⟩,⟨(R u49 Z2929 49),Z7414,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4044,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨Z2319,Z6831,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7650 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4368,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1464,Z5642,Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z6981 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7760 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4786 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6063,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u49 Z2706 49),Z7131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2136,Z6667,Z2136,Z2136⟩,⟨Z2979,Z7441,Z2979,Z2979⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u81 81),(R Z5087 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2175,Z6721,Z2175,Z2175⟩,⟨(R u63 Z3019 63),Z7478,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1205 24),(R Z5357 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2369 u38 38),Z6873,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3199,(R Z7683 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4640 u120 120),Z455,Z455⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5827,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u113 Z2569 113),(R Z7028 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7795,Z3357,Z3357⟩⟩,⟨⟨Z703,Z4894,Z703,Z703⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6163,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2779 u38 38),Z7170,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3875,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5177,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z7595,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z286 102),(R Z4263 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5408 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u102 Z2392 102),Z6898,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3223,Z7703,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z513 15),Z4704,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5859,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2622 113),(R Z7077 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,Z7841,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4934 u76 76) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2009 104),(R Z6483 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2855 u120 120),(R Z7357 u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3985 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1079 24),(R Z5201 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2280,Z6815,Z2280,Z2280⟩,⟨(R Z3119 u92 92),(R Z7633 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4312 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5500 u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6962,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z7732,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4752 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1770 36),Z5999,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R Z7115 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3506⟩,⟨⟨(R u15 Z760 15),(R Z4960 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2110,Z6571,Z2110,Z2110⟩,⟨(R u113 Z2943 113),Z7420,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3733⟩⟩,⟨⟨⟨Z173,(R Z4052 u76 76),Z173,Z173⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5315 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2342,Z6836,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7661 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4452,Z406,Z406⟩,⟨Z1470,Z5649,Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6986,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7765,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4794 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R Z6083 u44 44),Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z7135,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3560⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5053 u76 76),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2144,(R Z6683 u44 44),Z2144,Z2144⟩,⟨(R Z2990 u26 26),Z7449,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),Z5122,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,⟨(R u63 Z3031 63),Z7485,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R Z5362 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2377,(R Z6877 u44 44),Z2377,Z2377⟩,⟨Z3203,(R Z7687 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨(R u90 Z1533 90),Z5833,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7032,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3376,(R Z7811 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z709,(R Z4902 u120 120),Z709,Z709⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6263,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2806,Z7299,Z2806,Z2806⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,Z5185,Z1037,Z1037⟩,⟨Z2223,Z6775,Z2223,Z2223⟩,⟨(R Z3092 u44 44),Z7611,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,(R Z4284 u86 86),Z300,Z300⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5413 u86 86),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6921,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,(R Z7718 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z524 15),Z4720,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7095 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7846 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4944 u76 76) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6511,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2870,(R Z7388 u44 44),Z2870,Z2870⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),(R (R Z5205 u86 86) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6819 u92 92),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3123 u92 92),(R Z7640 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u24 Z356 24),Z4344,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1403,(R Z5507 u120 120),Z1403,Z1403⟩,⟨Z2503,(R Z6972 u92 92),Z2503,Z2503⟩,⟨(R u127 Z3253 127),Z7738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4768 u86 86),Z618,Z618⟩,⟨(R Z1812 u100 100),Z6019,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,Z7119,Z2688,Z2688⟩,Z3522⟩,⟨⟨(R u15 Z767 15),(R Z4965 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2116,Z6599,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7425 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3745⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4076 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1183 24),(R Z5323 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2347,(R Z6843 u44 44),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7665 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4468,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,Z5698,Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6990,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7771 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4798 u86 86),Z671,Z671⟩,⟨(R Z1896 u38 38),Z6099,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z7141,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩,⟨⟨Z940,(R Z5057 u86 86),Z940,Z940⟩,⟨Z2154,Z6695,Z2154,Z2154⟩,⟨(R u90 Z2995 90),Z7453,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,(R Z5076 u86 86),Z951,Z951⟩,⟨Z2165,Z6707,Z2165,Z2165⟩,⟨(R u90 Z3004 90),Z7460,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4108 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1192 24),(R Z5344 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2354,(R Z6851 u44 44),Z2354,Z2354⟩,⟨Z3185,(R Z7676 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),Z4500,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1497 u95 95),Z5704,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2542 49),Z6999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7787 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4810 u120 120),Z690,Z690⟩,⟨(R u102 Z1906 102),Z6135,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2755,Z7159,Z2755,Z2755⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z988 24),Z5136,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2186,(R Z6736 u92 92),Z2186,Z2186⟩,⟨(R u127 Z3050 127),(R Z7575 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R Z4191 u86 86),Z261,Z261⟩,⟨(R u90 Z1267 90),(R Z5399 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2383 102),Z6883,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3214,Z7694,Z3214,Z3214⟩⟩,⟨⟨(R u90 Z491 90),Z4676,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1545 90),Z5846,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),Z7057,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z7833 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z721,(R Z4916 u76 76),Z721,Z721⟩,⟨Z1977,Z6291,Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R (R Z7338 u44 44) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R Z5190 u120 120),Z1069,Z1069⟩,⟨Z2236,Z6785,Z2236,Z2236⟩,⟨Z3099,(R Z7625 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4300 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5431,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6935,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7724 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4734 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5871,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z7107 u92 92),Z2647,Z2647⟩,⟨Z3465,Z7851,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4949 u76 76) u86 86) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z7393,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4032,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2303,(R Z6828 u92 92),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R Z7647 u44 44) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4359 u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1452,Z5597,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6978 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7756,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4782,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1822 36),Z6043,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7125,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3545⟩,⟨⟨(R u79 Z793 79),(R Z5031 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2133,Z6623,Z2133,Z2133⟩,⟨Z2968,(R Z7432 u92 92),Z2968,Z2968⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z965 u81 81),(R Z5084 u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2171,Z6718,Z2171,Z2171⟩,⟨(R u90 Z3010 90),Z7467,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4128 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1201 24),(R Z5350 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2361,(R Z6869 u44 44),Z2361,Z2361⟩,⟨Z3196,(R (R Z7680 u44 44) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,Z5819,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z7007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7791,Z3327,Z3327⟩⟩,⟨⟨Z695,(R Z4846 u120 120),Z695,Z695⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6153,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2776 u38 38),(R Z7166 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1000 82),Z5173,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2203,Z6744,Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z7587,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4255 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5404 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u102 Z2389 102),Z6892,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,(R Z7700 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z504 90),Z4692,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u96 Z1648 96),Z5852,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2608 49),Z7072,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3433,Z7837,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z727 15),(R Z4920 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2002 u40 40),Z6347,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z7349,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5195 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2269,Z6807,Z2269,Z2269⟩,⟨Z3109,Z7630,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),(R Z4305 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z5451 u120 120),Z1364,Z1364⟩,⟨(R (R Z2476 u40 40) u44 44),Z6943,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),Z7728,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z568,(R (R Z4748 u76 76) u120 120),Z568,Z568⟩,⟨(R u102 Z1755 102),Z5967,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2661 36),(R Z7112 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3501⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4954 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2105,Z6559,Z2105,Z2105⟩,⟨(R u49 Z2930 49),Z7415,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4048,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1167,(R Z5310 u120 120),Z1167,Z1167⟩,⟨Z2327,Z6833,Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7651 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4440,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1466,Z5643,Z1466,Z1466⟩,⟨(R u113 Z2525 113),Z6982,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7761 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4787 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6067,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u49 Z2707 49),(R Z7132 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5048 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,Z6671,Z2141,Z2141⟩,⟨(R Z2987 u26 26),Z7442,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5089,Z970,Z970⟩,⟨Z2176,Z6722,Z2176,Z2176⟩,⟨(R u63 Z3023 63),(R Z7479 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z5359 u86 86),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R Z2370 u38 38),(R Z6874 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3200,(R Z7684 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z459,Z4644,Z459,Z459⟩,⟨(R u96 Z1529 96),Z5828,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2570 113),(R Z7029 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,Z7796,Z3372,Z3372⟩⟩,⟨⟨Z704,(R Z4898 u120 120),Z704,Z704⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6165,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2787 102),Z7171,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5179,Z1023,Z1023⟩,⟨Z2217,(R Z6767 u92 92),Z2217,Z2217⟩,⟨Z3071,Z7596,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z288 102),(R Z4264 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5410 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u102 Z2394 102),Z6899,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3224,Z7708,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z517 15),Z4708,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R Z5860 u120 120),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2623 113),Z7078,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R Z7843 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4937 u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2010 104),Z6495,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2860,Z7358,Z2860,Z2860⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3987 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1080 24),(R Z5202 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2289 u100 100),Z6816,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3120 u92 92),(R Z7635 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5503 u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u104 Z2491 104),Z6968,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3249 127),Z7735,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4753,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1771 36),Z6007,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2667 36),(R Z7116 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3517⟩,⟨⟨(R u15 Z762 15),(R Z4961 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2112,Z6579,Z2112,Z2112⟩,⟨(R u113 Z2946 113),Z7422,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3735⟩⟩,⟨⟨⟨Z179,(R (R Z4060 u76 76) u86 86),Z179,Z179⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5319 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2343,Z6837,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7662 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4456,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1471,(R Z5650 u120 120),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6987 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7766,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4795 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z6087,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2732 113),Z7136,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3561⟩,⟨⟨Z917,(R (R Z5054 u76 76) u120 120),Z917,Z917⟩,⟨Z2145,(R Z6685 u44 44),Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z7450,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z5123,Z978,Z978⟩,⟨Z2182,Z6728,Z2182,Z2182⟩,⟨(R u63 Z3036 63),Z7486,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z244,Z4176,Z244,Z244⟩,⟨(R Z1260 u26 26),(R Z5392 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2378,Z6878,Z2378,Z2378⟩,⟨Z3208,Z7688,Z3208,Z3208⟩⟩,⟨⟨(R Z482 u26 26),Z4660,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1536,Z5834,Z1536,Z1536⟩,⟨(R u113 Z2575 113),Z7033,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z7812,Z3378,Z3378⟩⟩,⟨⟨Z710,Z4903,Z710,Z710⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6275 u44 44),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2811 63),(R Z7302 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3882,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1046,Z5186,Z1046,Z1046⟩,⟨Z2224,Z6776,Z2224,Z2224⟩,⟨(R Z3094 u44 44),Z7620,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4288 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1333 90),(R Z5414 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6922,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3228,Z7719,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z531 15),(R Z4724 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5867 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z7096,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7847 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4945 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2065 104),(R Z6515 u44 44),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u24 Z2872 24),(R Z7389 u44 44),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R Z5206 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6820 u92 92),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3124,(R Z7641 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u24 Z359 24),Z4348,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1404,Z5508,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z6973 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z7739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4769,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1813 u100 100),Z6023,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7120,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3524⟩,⟨⟨(R u79 Z786 79),(R Z4997 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,Z6607,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z7426 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4092 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1185 24),(R (R Z5324 u86 86) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2348,Z6844,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z7666 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4484,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,Z5700,Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6991,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7772,Z3318,Z3318⟩⟩,⟨⟨Z676,Z4800,Z676,Z676⟩,⟨Z1897,Z6107,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z7144,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3579⟩,⟨⟨Z941,Z5058,Z941,Z941⟩,⟨Z2155,Z6697,Z2155,Z2155⟩,⟨Z2997,(R Z7456 u44 44),Z2997,Z2997⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25414 ok25414)
