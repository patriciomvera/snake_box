import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37534 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3482023) (lf 945846087204700196) (lf 155655)) (node (lf 57728185999369) (lf 900799095143464976) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069697294480) (lf 8265105209906579554348) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16309182643) (lf 129757338746922) (lf 16309182643) (lf 16309182643))) (node (node (lf 139275) (lf 819744752848519196) (lf 1062947380003225642) (lf 139275)) (node (lf 131954281644176) (lf 864776894657396764) (lf 131954281644176) (lf 131954281644176)) (node (lf 121510733439131) (lf 9150593969139103825978) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 13556768856) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 981891932693938220) (lf 1098999267706437688) (lf 1237139)) (node (lf 1581241) (lf 1008892084881096732) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 9298239990318203011150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 990883186613731336) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 1080969474624847936) (lf 1237135) (lf 1237135)) (node (lf 12027736550504451858438) (lf 1080973869248479272) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224444023324234301610) (lf 1044940126843371540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277117) (lf 909828289731166228) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597587) (lf 3219847) (lf 945846087607533604) (lf 1597587)) (node (lf 102816082649227) (lf 8855220860888101011472) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 9150485876150976970798) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 1099000916571226162) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 1099008062859935786) (lf 13892722831)) (node (lf 12416606357) (lf 774704903452196892) (lf 12416606357) (lf 12416606357)) (node (lf 139103322218653) (lf 981890277923520576) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 129756465717330) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302433935496) (lf 1008901984982138926) (lf 1044950569250865212) (lf 828750302433935496)) (node (lf 1126004372998078634) (lf 819749693805658152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 8855446079352376918102) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 1062950676256456712) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 963883583041880142) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 1117012562409111592) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 111063493541924) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 8560181044298291658772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 89619861667856) (lf 909824992404193318) (lf 9597689991)) (node (lf 15906218149) (lf 8043645186436697161744) (lf 15906218149) (lf 15906218149)) (node (lf 103367511432038939215151126) (lf 9298023804341949300790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 108864469516348) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 109962102112296) (lf 120958225154098) (lf 1204243)) (node (lf 31339772796967) (lf 819740899725983772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 9150666030031676768320) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 15839494239) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 1044956073117417542) (lf 12550627467)) (node (lf 11658900734477227884572) (lf 981880382318559272) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 66527500738601) (lf 860288693024784392) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391773) (lf 1044946173352017928) (lf 3391773) (lf 3391773))) (node (node (lf 55528357437477) (lf 1117010368419266646) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439435) (lf 9150404810258172526636) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 1099000915631702052) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473751) (lf 129757137240084) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1188989886728839174) (lf 981874338628845584) (lf 990900780813303846) (lf 1188989886728839174)) (node (lf 8781505959233624260750) (lf 1008885487811330064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332425) (lf 900822185693216826) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 138551552344104) (lf 8560181064089500958776) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8043645193033766928412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13060808272824844976162) (lf 9150566955237920948296) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1958079) (lf 9002677715489687502856) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1116994973108994106) (lf 134156257935476) (lf 270359)) (node (lf 11806492703664705568800) (lf 1080966172666970152) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 129751499661320) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 909817294614724628) (lf 3162411) (lf 3162411))) (node (node (lf 127005875364007) (lf 6862891436130552741904) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 9150449846254446313516) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 1044940128051331110) (lf 17248952553) (lf 17248952553)) (node (lf 3473761) (lf 7748398213060121411620) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 129753378422820) (lf 1138821)) (node (lf 1400875) (lf 1080943082922639376) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 8855446056262632734764) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329415253) (lf 891817741525762098) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 368657) (lf 864776894657355804) (lf 990893084500230186) (lf 368657)) (node (lf 11289668611578869858322) (lf 963856087935942684) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855819) (lf 900825484228100160) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 127556905664607) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 111063962533948) (lf 12282159251)) (node (lf 1531963) (lf 8043744272225569259548) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1117010363385823316) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 765686707470549000) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 1117005965339246632) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 1098983322371915796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 8560117993903508357140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 129753378652196) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 7896026197850478526480) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972369429) (lf 963865983540953134) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1116982328255512604) (lf 891810587452342322) (lf 13892706439)) (node (lf 16443138197) (lf 8855211860285916020764) (lf 16443138197) (lf 16443138197)) (node (lf 1135030266232520860) (lf 1135012667535818816) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 1099000918718709842) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808402568) (lf 1116999921649516590) (lf 15838412860) (lf 101165808402568)) (node (lf 35738222026797) (lf 927836086473162792) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577798375) (lf 9298276025712291807322) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 945830694041911304) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1117005970372755534) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 1117024657037197352) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 1004418176631062564) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 120959836258324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 828753594928267302) (lf 11208351879)) (node (lf 61026049810471) (lf 9298023783451228373008) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1008906378532257846) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 122609640030268) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 13086916648) (lf 1098999267303784498) (lf 3422773267)) (node (lf 65424633258007) (lf 9297978754052024352796) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922144) (lf 7896134315027861192776) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 129757942186079) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1116999922186387510) (lf 1099008064738984006) (lf 1286173)) (node (lf 516151) (lf 837769590141796392) (lf 516151) (lf 516151)) (node (lf 66527500509225) (lf 891817738707189768) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 9002956938666584981512) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069726666786) (lf 1080987066810892384) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 981897982089117834) (lf 837764094328520748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202318730371176) (lf 860288695038050342) (lf 202318730371176) (lf 202318730371176)) (node (lf 3277145) (lf 1099008061383540756) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9731907717) (lf 1080953530431176720) (lf 1098989370893828134) (lf 9731907717)) (node (lf 12953444497) (lf 8043744265628499492880) (lf 12953444497) (lf 12953444497)) (node (lf 103972048137830297584173128) (lf 9150485882748046737466) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284712) (lf 120959567388742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1243039678521843730) (lf 837764099630121004) (lf 129755929575480) (lf 1243039678521843730)) (node (lf 9076653868811560468630) (lf 9298023790048298139676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 9150666034429723279432) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 738665109706276872) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 927847087293972544) (lf 1098999269451268178) (lf 778267)) (node (lf 1153027620231119008) (lf 927847081589604392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 860277698713649172) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 9002749779680795328532) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583015338118) (lf 702640712344371216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893181585) (lf 7896107278036934131756) (lf 13893181585) (lf 13893181585)) (node (lf 8255348851) (lf 1098969576328912934) (lf 8255348851) (lf 8255348851)) (node (lf 3162467) (lf 1062942981553995812) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 8560181053094384680996) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 7084324422609508073488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404365078758055954) (lf 9298276000423524368428) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13724936101522781798484) (lf 105015306551346) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973579) (lf 900827138327379996) (lf 1044928579018129450) (lf 1140973579)) (node (lf 12550856883) (lf 1116978477548240924) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 9150485886046581620800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 15839518922) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 129755660206140) (lf 14429905047)) (node (lf 32439015923739) (lf 9150566931048665137180) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 1117012562409111636) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 1062947377721524232) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 963880284506996808) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 136347495596072) (lf 118211393151111) (lf 118211393151111)) (node (lf 9298240007368016167084) (lf 860285396368900132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 111060607008788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 9003056033251550101540) (lf 1543577607)) (node (lf 1417261) (lf 837748701165731856) (lf 1417261) (lf 1417261)) (node (lf 7852466261) (lf 1135002771931168814) (lf 7852466261) (lf 7852466261)) (node (lf 16712130775) (lf 105015709204536) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 94568939094056) (lf 1098976173398392882) (lf 1140973577)) (node (lf 16443023509) (lf 7600842270470639566876) (lf 16443023509) (lf 16443023509)) (node (lf 794719) (lf 9298122889031309770816) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 127550328922200) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 134155183489084) (lf 6107144219)) (node (lf 68723570860077) (lf 1008900880973791272) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911015) (lf 108864469721158) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 129751499374600) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 123151745450019) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 7379481350381815316524) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 120959098191908) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 990907376675209236) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 878304191582781456) (lf 1062950678269722662) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9150485859658302554128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553853078) (lf 9298276005921082507318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 127550328922172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 119859854393384) (lf 891813885987225656) (lf 12013707411)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821409) (lf 1008916274136907848) (lf 17248821409) (lf 17248821409)) (node (lf 2105535) (lf 134156257230943) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 878307492936286266) (lf 1098993771356258386) (lf 121506572230805)) (node (lf 1564855) (lf 963870381587218472) (lf 1564855) (lf 1564855)) (node (lf 108807751456828358694338600) (lf 122609103601672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 1098953083654438920) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9297996777246626889772) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1004411579695415334) (lf 16175194345) (lf 16175194345)) (node (lf 3391835) (lf 909818395200110628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 1134996725959720976) (lf 120957419847718) (lf 1138699)) (node (lf 16174817453) (lf 8265123208911926280208) (lf 16174817453) (lf 16174817453)) (node (lf 12691900407449987481672) (lf 963872580610719802) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1153058410315186360) (lf 129755660410950) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 900814494413422636) (lf 1062964973129056312) (lf 10537312403)) (node (lf 66524279136297) (lf 8855337961075482624028) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 981897974504915022) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 990882087102087176) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 107215269298240) (lf 15839494232) (lf 1319063)) (node (lf 696393) (lf 1080969471201902632) (lf 696393) (lf 696393)) (node (lf 16846266603) (lf 891817739512496148) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 1062940781456965652) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 8855139796094808195088) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079625) (lf 9298059827641410191404) (lf 16175079625) (lf 16175079625)) (node (lf 16577896691) (lf 105014769451050) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 9002812838871671652388) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 120959836389412) (lf 1204363)) (node (lf 129204361732267) (lf 8855211853688846254096) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361377491) (lf 864786791604420654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 129755191328818) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 107212853379100) (lf 120957688283178) (lf 5301985295)) (node (lf 16308986035) (lf 6862963500321660567580) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956382669815962) (lf 8855365002464456196160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 115455096979538) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10805747849) (lf 900815593925050414) (lf 14765604924) (lf 10805747849)) (node (lf 102816351084699) (lf 9150666010240467468316) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676901) (lf 1117024657037197396) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 909828288925859848) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 1080973874818842696) (lf 1319069) (lf 1319069)) (node (lf 8486430125394151096454) (lf 1080981565829988392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366828) (lf 105014366797860) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260741) (lf 1044916484390223892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 909820594357616678) (lf 4764852231)) (node (lf 4094009381) (lf 7379562399781945344016) (lf 4094009381) (lf 4094009381)) (node (lf 12544308436063486623764) (lf 864791189650931766) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 129755191377976) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 107214597963816) (lf 120959836504114) (lf 9731956873)) (node (lf 1098979476094877844) (lf 9150368772665060474908) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1843423) (lf 9298140903429819285568) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 134153237332056) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 900827140072210486) (lf 129755929690182) (lf 12550643867)) (node (lf 68723839311901) (lf 864786790262095912) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 860277697908342792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 8560181037701221892104) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 136352529055828) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 7084369473998944649260) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 129753378709540) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 1044916484390453268) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133315338247) (lf 927831143100301328) (lf 91265371176998) (lf 40133315338247)) (node (lf 11745419407) (lf 8265069165716397735952) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882133) (lf 8265006138411358617658) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 111063963525190) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 131954482479144) (lf 129754720600120) (lf 12013756563)) (node (lf 100617327796375) (lf 7379562406379015110684) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 8265105225299742343240) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 7305577260705321746440) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 134153975529560) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 900822184887795752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835899593) (lf 120959097962504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 9003056017858387312648) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199943) (lf 702640709391581200) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893198023) (lf 7896071249239915102252) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 105014501244966) (lf 16175177961) (lf 16175177961)) (node (lf 3318163) (lf 1062940782530707492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 774708756574732316) (lf 1044956070969933862) (lf 11476885643)) (node (lf 131954281660588) (lf 774704900767809564) (lf 131954281660588) (lf 131954281660588)) (node (lf 12765696389844703002650) (lf 1135009369000935482) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 107213927120940) (lf 129754720829496) (lf 10537312389)) (node (lf 16711622839) (lf 7896134290838605381660) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 8043744299713359953998) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 6272640657369000624136) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 981891934036115520) (lf 134156257230936) (lf 1269911)) (node (lf 47834058006599) (lf 109956800512040) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 105013293285396) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 9002776801278559600660) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241161) (lf 783705503087001616) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406408) (lf 963864884029325356) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577880275) (lf 111062083690538) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 8560118002699601379364) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155659) (lf 3506545) (lf 90165859549220) (lf 155659)) (node (lf 10920940896786378440740) (lf 927820693310341136) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 131956429357200) (lf 9150548925446248644652) (lf 131956429357200) (lf 131956429357200)) (node (lf 9224480056519836713138) (lf 1098971775352168490) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237579) (lf 878301993364799516) (lf 9002812842170206535722) (lf 237579)) (node (lf 1466419) (lf 900805692213231644) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 9298167921729048674362) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 14765604959) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 1008900885470511148) (lf 1062977067757142072) (lf 1237127)) (node (lf 16711688377) (lf 1080949679992766492) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 981902372551442516) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 8560036922513145774088) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 1080971125838446656) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511622) (lf 1117002666804314152) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 139104396091627) (lf 129752304705556) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326269) (lf 7748461254658811691028) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9150368766067990708240) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 927837186387722286) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 105015708975160) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 828760193877082162) (lf 11745222795)) (node (lf 16443187379) (lf 7895981168451274506268) (lf 16443187379) (lf 16443187379)) (node (lf 138553499295962) (lf 1008911876090396736) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719085) (lf 129757339074642) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87970997764232) (lf 1008913530592428078) (lf 1098993765584617532) (lf 87970997764232)) (node (lf 1126004372998078618) (lf 837764092583575592) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 9150593984532266614870) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 9002839845076273135624) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 1008919577168183374) (lf 1581217) (lf 1581217)) (node (lf 7047028807) (lf 1080987063388209192) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 111061681037348) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 1062958373643272212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 107212047712272) (lf 8560090982201348735014) (lf 10134560903)) (node (lf 129753983303844) (lf 8265006115321614434320) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511432038939215052822) (lf 900819986669961270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 108858027065404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 109964249595944) (lf 1044932977064869938) (lf 3422724115)) (node (lf 31339772796951) (lf 7896026204447548293148) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922200) (lf 9298239982621621616704) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 974959) (lf 15839518940) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 129757137649734) (lf 14698111115)) (node (lf 1564735) (lf 1008901980485435432) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 105012487749640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 129755929182216) (lf 3490077) (lf 3490077))) (node (node (lf 1315075283132653602) (lf 1135024766928781398) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 129206509461643) (lf 9297978762848117375020) (lf 129206509461643) (lf 129206509461643)) (node (lf 202317723713640) (lf 860280998456541222) (lf 202317723713640) (lf 202317723713640)) (node (lf 3490135) (lf 1098999265290518548) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188989886728896521) (lf 981891930814890000) (lf 1062958374851231782) (lf 1188989886728896521)) (node (lf 12953444525) (lf 1080943082922999824) (lf 12953444525) (lf 12953444525)) (node (lf 66526963769429) (lf 7896107285733515526202) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283625) (lf 108858027212870) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 151734483853330) (lf 783720904101576748) (lf 1062958376059191352) (lf 151734483853330)) (node (lf 9076653869361651925158) (lf 8265006121918684200988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 6125057697579801018376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1135009371618508858) (lf 120960372637778) (lf 270351)) (node (lf 12953526433) (lf 1116994970222805032) (lf 12953526433) (lf 12953526433)) (node (lf 1117020816129425608) (lf 129757338468360) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195179) (lf 7748371182666264117268) (lf 3195179) (lf 3195179))) (node (node (lf 127005338427527) (lf 7084252365015470014480) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 9298023798844391161900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 129755191230502) (lf 1974505) (lf 1974505)) (node (lf 3490145) (lf 765702102512386084) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1098968476816998436) (lf 1204357)) (node (lf 32438747504683) (lf 1116971880478474256) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033483997203) (lf 9150593961442522431532) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867093) (lf 1004411580500721714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 368669) (lf 864780749122306076) (lf 1062950678538158122) (lf 368669)) (node (lf 11289920815357227327522) (lf 981870486713860124) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 120410684874907) (lf 7896107289032050409536) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 127558315753576) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 945864778902454332) (lf 14429642899)) (node (lf 33539064487979) (lf 8265105201110486532124) (lf 33539064487979) (lf 33539064487979)) (node (lf 958565) (lf 1135024762163740756) (lf 958565) (lf 958565)) (node (lf 17248952513) (lf 8560054936911655288840) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 117653516222504) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091565) (lf 1099000914557960212) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 1062950677061763092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 90169886703749) (lf 3506557) (lf 1098968476817227812) (lf 90169886703749)) (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7852433491) (lf 1008901980485746734) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 111063493705784) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 945853783786094642) (lf 13892968591)) (node (lf 12416491669) (lf 9150359765465805717532) (lf 12416491669) (lf 12416491669)) (node (lf 138553297944732) (lf 8265105220901695832128) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975724) (lf 14765514840) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101165808386184) (lf 1135002774548742190) (lf 134148203937852) (lf 101165808386184)) (node (lf 35738222026781) (lf 94563637493800) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 9150666047623862812768) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 74772696760328) (lf 3244301) (lf 3244301))) (node (node (lf 15101075617) (lf 1135020368882270286) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 1135039055815114792) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 105014367027236) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 129755929280532) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 828753596807315494) (lf 13355835527)) (node (lf 61026049810447) (lf 900799095949033488) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951430) (lf 1116992771199762486) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 12818513980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 117658683621416) (lf 1062977067354488882) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7084387479601361141788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450662432) (lf 9150512912042392404040) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 129757943160936) (lf 2105591) (lf 2105591))) (node (node (lf 4093911069) (lf 1135007172595253302) (lf 115462277627986) (lf 4093911069)) (node (lf 516143) (lf 864791188308672552) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 891787499385962504) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 120955406581768) (lf 3178789) (lf 3178789))) (node (node (lf 11611185285) (lf 1080987068958376032) (lf 11611185285) (lf 11611185285)) (node (lf 1053955576127045770) (lf 8264979109117012951084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107241) (lf 1004403883113906214) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293529) (lf 6272640672762163413028) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13490004101) (lf 1080971122617221136) (lf 8560235097389424853030) (lf 13490004101)) (node (lf 16174817455) (lf 8265105194513416765456) (lf 16174817455) (lf 16174817455)) (node (lf 12691792317210438565960) (lf 9298059835337991585850) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445854497302812360888) (lf 1044943978019749958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 151738242007061) (lf 878304193461829676) (lf 945857082723811384) (lf 151738242007061)) (node (lf 1515577) (lf 900805693018800156) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 7305649318299359805448) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 927848738507571264) (lf 9003056058540317540434) (lf 188431)) (node (lf 1630403) (lf 105558753935400) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 738671709124853780) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 747678906030800916) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981061849222) (lf 7895909104260166680592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 8265042159511796252716) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 9002776810074652622884) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1062958374717014052) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 7379472327789397770256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512451469814947858) (lf 819750795330633774) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13724936103172250566740) (lf 97862910935090) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140973575) (lf 927831143905607708) (lf 129753781076010) (lf 1140973575)) (node (lf 12282388627) (lf 1134992876326158364) (lf 12282388627) (lf 12282388627)) (node (lf 8191345281055680184474) (lf 9298059838636526469184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 134153975529567) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10134659209) (lf 837765199141748782) (lf 1098987168514752572) (lf 10134659209)) (node (lf 67623924949035) (lf 8855446047466539712540) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1080987063388209236) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 9002812823478508863496) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 981894683016511560) (lf 4362346513) (lf 4362346513)) (node (lf 127008023044231) (lf 138546787287080) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080994218402152620) (lf 1004400584444756004) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3547567) (lf 945837291111677972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 1099008062457282596) (lf 2617319431)) (node (lf 33538124898341) (lf 8264979093723850162192) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973385237) (lf 8264979114614571089974) (lf 5973385237) (lf 5973385237)) (node (lf 16712130743) (lf 122607895248952) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 107213926793256) (lf 1062958375656538162) (lf 2214731785)) (node (lf 101167016476820) (lf 783712102706954268) (lf 101167016476820) (lf 101167016476820)) (node (lf 778331) (lf 8265123235300205346880) (lf 778331) (lf 778331)) (node (lf 1153060609204256988) (lf 15839256664) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 129757942186044) (lf 6107389979)) (node (lf 68723570860061) (lf 1080958476085461032) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 122609640030271) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 1098953083654209544) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 123158389325908) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 783720898799976492) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 120957285687332) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 1062964970713137172) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 9298059812248247402512) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 7379562422871689527354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 15839256636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 123156241842216) (lf 101160975827000) (lf 14161191059)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564941984) (lf 1080973869248577608) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 134156258107508) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 900827140340645946) (lf 14765604952) (lf 121506840682645)) (node (lf 1564847) (lf 1008906378532012072) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 945830694914506760) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 1044956068956667912) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 1117024662070427760) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262754990153798) (lf 7379562415175108132908) (lf 1504262754990153798) (lf 1504262754990153798)) (node (lf 16175194345) (lf 111063493558310) (lf 16175194345) (lf 16175194345)) (node (lf 3440987) (lf 747687704002871332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 352267) (lf 1135014318145765392) (lf 1044926379995103270) (lf 352267)) (node (lf 16174653585) (lf 9150593946049359642640) (lf 16174653585) (lf 16174653585)) (node (lf 1794139) (lf 1008908577555513402) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 129757338976326) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312389) (lf 900827139401121836) (lf 9002956965054864048184) (lf 10537312389)) (node (lf 66524816023593) (lf 9150485866255372320796) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 1008919572671791182) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 8560027915313891016712) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 963875884313002048) (lf 134155183489112) (lf 1319055)) (node (lf 827477) (lf 1116998268757737512) (lf 827477) (lf 827477)) (node (lf 15906726091) (lf 891794096455729172) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 9002758786880050085908) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241189) (lf 9150287701274697891856) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101141137) (lf 927836086876094508) (lf 15101141137) (lf 15101141137)) (node (lf 16846332147) (lf 93464864194602) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 828752495416639524) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1044946175231066148) (lf 1335435)) (node (lf 102815948431499) (lf 9150359758868735950864) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953375891) (lf 9150449847353957941294) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 129754318233650) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 1044928579018358826) (lf 9731956875)) (node (lf 133602945163411) (lf 7084324429206577840156) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103322218715) (lf 9150512907644345892928) (lf 139103322218715) (lf 139103322218715)) (node (lf 1711438235534573628) (lf 122609640079442) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 12416458901) (lf 107214061338670) (lf 127556905664572) (lf 12416458901)) (node (lf 138001260109995) (lf 9298239962830412316700) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547813) (lf 1135039055815114836) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 828737104132898824) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 1117002671837872200) (lf 10805813393) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 1117010363385823272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 90166329311268) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 129752304680980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 8560054953404329705510) (lf 2617434119)) (node (lf 11611234469) (lf 7600923328666862616592) (lf 11611234469) (lf 11611234469)) (node (lf 1761367) (lf 8265006136212335362102) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 129757338861624) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187983) (lf 102265520603176) (lf 129755929526322) (lf 1187983)) (node (lf 134152365310100) (lf 6863008536317934354460) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827035) (lf 8855446067257749012544) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 134148203995224) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 1098989373041311814) (lf 14698127515)) (node (lf 68723570745373) (lf 900815587817930792) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 860278797419986952) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1062958372837965832) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 138551552344148) (lf 1400995) (lf 1400995)) (node (lf 15638012041) (lf 7379517379178834346028) (lf 15638012041) (lf 15638012041)) (node (lf 8855513644349823500462) (lf 129757338697764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359063) (lf 129752304910356) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926016521) (lf 927848735286345744) (lf 120957419618342) (lf 40134926016521)) (node (lf 16040452263) (lf 9298086833846011674640) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 8855301948771138011194) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 111063962738758) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 136350381572136) (lf 1098979471933276216) (lf 14161240211)) (node (lf 135801968418983) (lf 7600923335263932383260) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 8855401035659521736776) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 666607517547266056) (lf 2023647) (lf 2023647))) (node (node (lf 120957017759898) (lf 1008908582051905594) (lf 15839494346) (lf 120957017759898)) (node (lf 11806492703664705601592) (lf 102260219002920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803273) (lf 1044940126038065160) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375401) (lf 1099008060578234376) (lf 3375401) (lf 3375401))) (node (node (lf 88859811120685952419553314) (lf 6346382602065745772560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16040714443) (lf 8043645201829859950636) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 91265841168422) (lf 17248952557) (lf 17248952557)) (node (lf 3375457) (lf 9002758795676143108132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624369291) (lf 878296495806578716) (lf 1062977066549182502) (lf 13624369291)) (node (lf 131953073684624) (lf 783712100156768284) (lf 131953073684624) (lf 131953073684624)) (node (lf 1558312547588464666) (lf 9150548933142830039098) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 8255135803) (lf 115462277685330) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1098979471933505592) (lf 1237015)) (node (lf 12953526455) (lf 8043708243428550230044) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 8265105228598277226574) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 6789149491433807593480) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1008911876090232867) (lf 129757943136360) (lf 1269903)) (node (lf 12027736550504854519879) (lf 963880277192015912) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16846250187) (lf 81370236518420) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 1062947378526830612) (lf 3522871) (lf 3522871))) (node (node (lf 31338833158153) (lf 819734300642836496) (lf 31338833158153) (lf 31338833158153)) (node (lf 123159128375440) (lf 1008900880974118956) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577880243) (lf 105014769680426) (lf 16577880243) (lf 16577880243)) (node (lf 3408241) (lf 1062950678135504932) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3539313) (lf 120957285400612) (lf 1161947396767301638)) (node (lf 10920940896786378440712) (lf 79170474672144) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 9298122878036193493036) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 860288695843356722) (lf 2007157) (lf 2007157))) (node (node (lf 3020136465) (lf 837759151358033948) (lf 828755793951522858) (lf 3020136465)) (node (lf 32439284424723) (lf 927827290380107804) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 9298239979323086733370) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 14967079114) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 1008913530458210348) (lf 9003056044246666379320) (lf 1499287)) (node (lf 2039993) (lf 1116978477548601372) (lf 2039993) (lf 2039993)) (node (lf 7852597349) (lf 1008923970718318676) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 1062940780651659272) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 1116998271643877440) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 1135017065582231592) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507057873069) (lf 129752304967700) (lf 132507057873069) (lf 132507057873069)) (node (lf 3350935) (lf 828743701202665492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 120957285629988) (lf 10000343173)) (node (lf 129204361715851) (lf 7084369458605781860368) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 9150512897748741242926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 122607895019576) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 1062950679075029042) (lf 13892706443)) (node (lf 12013838485) (lf 8043555121041219354652) (lf 12013838485) (lf 12013838485)) (node (lf 123160135155868) (lf 1080969471202066496) (lf 123160135155868) (lf 123160135155868)) (node (lf 141304224719069) (lf 1098993770618060882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165808402580) (lf 1080959579020197934) (lf 14764671036) (lf 101165808402580)) (node (lf 1126004372998013082) (lf 864785690750451752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 891787497708158984) (lf 3293449) (lf 3293449))) (node (node (lf 1843361) (lf 1008919579315667022) (lf 1843361) (lf 1843361)) (node (lf 4899528713) (lf 1117015860944044072) (lf 4899528713) (lf 4899528713)) (node (lf 7449960495) (lf 122609103831076) (lf 7449960495) (lf 7449960495)) (node (lf 3293511) (lf 9002902902068126203924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 1062947379734790182) (lf 11208302727)) (node (lf 1433647) (lf 8855301925681393827856) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 122608834625596) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 113260637044776) (lf 129754318176306) (lf 5570207763)) (node (lf 30239992635415) (lf 8264961085922410414108) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457315872) (lf 9298276011418640646208) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 909407) (lf 134155183489119) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 1062977068696666182) (lf 14698373275)) (node (lf 532543) (lf 1116988373152940072) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 74773166522376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 1098989368880562184) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923201055662114) (lf 1008926176385433690) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129207314768011) (lf 7084387488397454164012) (lf 129207314768011) (lf 129207314768011)) (node (lf 202318730371182) (lf 860285396503117862) (lf 202318730371182) (lf 202318730371182)) (node (lf 3178841) (lf 1062977065341222932) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9731907719) (lf 1008895936393117712) (lf 111061815197734) (lf 9731907719)) (node (lf 11745468561) (lf 1116971880478834704) (lf 11745468561) (lf 11745468561)) (node (lf 66526426865737) (lf 8265042167208377647162) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641238713) (lf 122608834773062) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678521843730) (lf 819749701120606252) (lf 111063023157304) (lf 1243039678521843730)) (node (lf 9076653869361651925142) (lf 8855301932278463594524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 6272631650169745866760) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 1135014320964337722) (lf 129756465659986) (lf 778273)) (node (lf 17248559289) (lf 1135009369000722472) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465800) (lf 1098983321566609416) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359023) (lf 738671708655091732) (lf 3359023) (lf 3359023))) (node (node (lf 819750800901554310) (lf 7379400270195359711248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190345) (lf 7600959372857044434988) (lf 15101190345) (lf 15101190345)) (node (lf 2105585) (lf 129757338714150) (lf 2105585) (lf 2105585)) (node (lf 3514795) (lf 990885387516067876) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 909835987386417188) (lf 1335429)) (node (lf 32438747488267) (lf 1134986279256391696) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 9298167914032467279916) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 111062620561458) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206988891270283274) (lf 878307490923020316) (lf 93464394432554) (lf 1206988891270283274)) (node (lf 11289920813158002606098) (lf 1008892084880736284) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855771) (lf 8265042170506912530496) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 15839346879) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 108857557303356) (lf 12282159239)) (node (lf 67624059232307) (lf 9150548916650155622428) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 1008926169741606996) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 1062942979674947592) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830097) (lf 109962102210632) (lf 2214830097) (lf 2214830097)) (node (lf 127007083520135) (lf 123151745450024) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590573) (lf 860278799299035172) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473729) (lf 9002839851673342902292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1044956070835716132) (lf 1105927)) (node (lf 8633913990596238000266) (lf 9150404794865009737744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933397) (lf 1080959575597416494) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 945860937456959544) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 1044932977064640562) (lf 7600842263877932630150)) (node (lf 16443187365) (lf 9297933718055750565916) (lf 16443187365) (lf 16443187365)) (node (lf 138553499295900) (lf 8855401031261475225664) (lf 138553499295900) (lf 138553499295900)) (node (lf 1153060609606975708) (lf 14764728408) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 127558113624124) (lf 1269787)) (node (lf 68723839311931) (lf 963864884028997672) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 9298240000213807661152) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 120955406352392) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 117660831105108) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1135043453861691432) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 90166329540644) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 1098989369685868564) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 990893084231794726) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 8265042144118633463824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999917328870719638) (lf 9150548930943806783542) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 6376063036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 117660831105064) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7379535384781250838556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 963880277192114248) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 1099005865245966440) (lf 2105583) (lf 2105583))) (node (node (lf 4093878293) (lf 1135014320695902262) (lf 120960373571666) (lf 4093878293)) (node (lf 1581247) (lf 900819985864507432) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 111063493312520) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 1044909887320686600) (lf 3195173) (lf 3195173))) (node (node (lf 15369347237) (lf 1117015865977405536) (lf 15369347237) (lf 15369347237)) (node (lf 1053962173196812426) (lf 8855274919476792344620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 105014501015590) (lf 16175194349) (lf 16175194349)) (node (lf 3342681) (lf 6789149506826970382372) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490069641) (lf 1116982327450206224) (lf 1062964971921096742) (lf 13490069641)) (node (lf 16174669969) (lf 9150548910053085855760) (lf 16174669969) (lf 16174669969)) (node (lf 12691900407449987498068) (lf 7896134307331279798330) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153058410315284664) (lf 1044943972181205062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 864785697394393132) (lf 990907379091128376) (lf 10537312403)) (node (lf 35737953558569) (lf 7896107269240841109532) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 9298276015816687157320) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 909817293809418248) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 105558753935395) (lf 1099008065544290386) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 963875879145439272) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 860278798225293332) (lf 8255266859) (lf 8255266859)) (node (lf 3522863) (lf 747678907909849108) (lf 3522863) (lf 3522863))) (node (node (lf 8486322024707295297670) (lf 8043483056850111528976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 8855337969871575646252) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 860285396771553322) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 801730897652367396) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 945866983428735012) (lf 1335431)) (node (lf 102816082665643) (lf 774698306382430224) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668838203410) (lf 837765193840148526) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028083) (lf 122607492595762) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 1062958375119667242) (lf 3154255887)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675162) (lf 927847081992372288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534573684) (lf 134155385520244) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 12416376981) (lf 864786796906020910) (lf 115462277578812) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 9150593952646429409308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241445) (lf 1117015860944044116) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 828737102253850632) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 1008916280780783688) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 981902372551442472) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399415980) (lf 860288694903832612) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3178821) (lf 81369766526996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 765703200144965670) (lf 4764803079)) (node (lf 3020251173) (lf 9150422809263519252496) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 9297996782744185028662) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 1044940129259290680) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 95668450738216) (lf 9002902918560800620594) (lf 1224996691971784712)) (node (lf 134152768077988) (lf 8264925057125391384604) (lf 134152768077988) (lf 134152768077988)) (node (lf 778327) (lf 8855419045659984740416) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 15838470232) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 1099005860212703292) (lf 10537361555)) (node (lf 35738221912093) (lf 1116987273641295912) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 12818571352) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 891787498916200456) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 131952334995540) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 8264925065921484406828) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 1044940127917113380) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 9002956945263654748180) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 891803990382575654) (lf 1122313)) (node (lf 11745452175) (lf 7896134284241535614992) (lf 11745452175) (lf 11745452175)) (node (lf 53332287348821) (lf 7600923351756606799930) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 15838470204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 123158389325864) (lf 120958627577912) (lf 12013723795)) (node (lf 135802102669479) (lf 9150422815860589019164) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 1117002666804412488) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 6789068426640514777096) (lf 2056431) (lf 2056431))) (node (node (lf 87971467575444) (lf 927843788759089210) (lf 127556905664600) (lf 87971467575444)) (node (lf 1581121) (lf 1080963973643681832) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 105012487979016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 129757137141768) (lf 3326245) (lf 3326245))) (node (node (lf 25841275035655) (lf 1135039060579942512) (lf 25841275035655) (lf 25841275035655)) (node (lf 1504262754990153742) (lf 7600923344060025405484) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 1974511) (lf 945860936248999974) (lf 1974511) (lf 1974511)) (node (lf 3490139) (lf 990883188492779556) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476787339) (lf 89620666974236) (lf 129753512869926) (lf 11476787339)) (node (lf 16174817425) (lf 9150666003643397701648) (lf 16174817425) (lf 16174817425)) (node (lf 1558312547588464722) (lf 1080966172667183162) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 2056315) (lf 1098987173548294214) (lf 2056315) (lf 2056315))) (node (node (lf 1286293) (lf 927836092177694764) (lf 120958627807288) (lf 1286293)) (node (lf 12953526455) (lf 9298059818845317169180) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1117005965339295822) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1062939681140015112) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 963877535526600768) (lf 129757942186072) (lf 1564833)) (node (lf 178127595274312) (lf 1135012667535654952) (lf 178127595274312) (lf 178127595274312)) (node (lf 15906726059) (lf 111060607295508) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 6789167512429386874900) (lf 3326259) (lf 3326259))) (node (node (lf 31338833174537) (lf 9297861653864642740240) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174882961) (lf 8265069181109560524844) (lf 16174882961) (lf 16174882961)) (node (lf 16443662547) (lf 891817740988891178) (lf 16443662547) (lf 16443662547)) (node (lf 3342697) (lf 828752497295687716) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 129755929411620) (lf 1597579)) (node (lf 129205167038635) (lf 783705505637187600) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954113218) (lf 900815588623450158) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980582645) (lf 129757338812466) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956871) (lf 981874339434151964) (lf 129753781305386) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 7379472334386467536924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 9298086860234290741312) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 1044950575089516626) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416360585) (lf 963877534318641198) (lf 15839346748) (lf 12416360585)) (node (lf 138001260044443) (lf 9298275991627431346204) (lf 138001260044443) (lf 138001260044443)) (node (lf 1099008067021611172) (lf 1135043453861691476) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3318163) (lf 990893082218528776) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 1135017070347386952) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 1008926169741606952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 891817740586237988) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 1098959680723976212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 734172510832263184) (lf 1062942981688213542) (lf 4764917767)) (node (lf 15906218155) (lf 864770298930003984) (lf 15906218155) (lf 15906218155)) (node (lf 48934106587207) (lf 8855301946572114755638) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1098983324787834936) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 105564055535656) (lf 1098989371699134514) (lf 1187977)) (node (lf 134152767963284) (lf 7084369465202851627036) (lf 134152767963284) (lf 134152767963284)) (node (lf 1827031) (lf 9150593972437638709312) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 134155384815704) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 107214598209590) (lf 1044943972181147718) (lf 12550627475)) (node (lf 11658630518499585654812) (lf 927837185984806952) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 62129454243881) (lf 860280996443275272) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 9002902895471056437256) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 127556839325832) (lf 7896026213243641315372) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974385) (lf 1098983323445657636) (lf 1974385) (lf 1974385)) (node (lf 3408215) (lf 1098959680724205588) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188989885118226438) (lf 107212048072720) (lf 1044926379994873894) (lf 1188989885118226438)) (node (lf 16040452239) (lf 963849490866536464) (lf 16040452239) (lf 16040452239)) (node (lf 66526963769431) (lf 9150449853951027707962) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 945864786217418822) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 136352529055784) (lf 891813887195267128) (lf 14161436819)) (node (lf 135801968418967) (lf 864776895999770652) (lf 135801968418967) (lf 135801968418967)) (node (lf 942183) (lf 9150548940839411433544) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8559955857719852957704) (lf 2023615) (lf 2023615))) (node (node (lf 120956816408724) (lf 1008913531397734458) (lf 134155184193652) (lf 120956816408724)) (node (lf 96718788228421268288241696) (lf 981886979388424232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150666052579048063176) (lf 1044909887320743944) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424553) (lf 6789140490831622602772) (lf 3424553) (lf 3424553))) (node (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 8265006130714777223212) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 122606687289382) (lf 17248952557) (lf 17248952557)) (node (lf 3408225) (lf 6789167521225479897124) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624500363) (lf 783715955829489692) (lf 9003056034351061729318) (lf 13624500363)) (node (lf 1080969475363537040) (lf 819740897712603164) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510733439179) (lf 8265123232001670463546) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 122609641013330) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 963877534184423468) (lf 1044956072177893432) (lf 3691175955)) (node (lf 136902151184567) (lf 8265069172313467502620) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 9298122896727891165262) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 747672308961034248) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 1008911880586788928) (lf 1099005867192123496) (lf 1564827)) (node (lf 12027664488512367419398) (lf 981894675969933352) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846250155) (lf 122605479329812) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 9002812830075578630164) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999397) (lf 837748699420753936) (lf 57728185999397) (lf 57728185999397)) (node (lf 131955221397648) (lf 1080958476085788716) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846315731) (lf 1044940128319766570) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 9002839860469435924516) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 1106053) (lf 3178869) (lf 1044925280483246116) (lf 1106053)) (node (lf 10920940896786378424328) (lf 1008885487810969616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50033618231379) (lf 8265123224305089069100) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 122607492366386) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 237585) (lf 878304192388087836) (lf 828755795830571050) (lf 237585)) (node (lf 63225878470707) (lf 85767544438812) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 9298276008120105762874) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 127556906377320) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 1080958479508570156) (lf 1099008063799459896) (lf 1761431)) (node (lf 16711688377) (lf 1134992876326518812) (lf 16711688377) (lf 16711688377)) (node (lf 860261) (lf 1080981565829988436) (lf 860261) (lf 860261)) (node (lf 17249018049) (lf 9002758780282980319240) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 1116999922857476160) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 113255335444520) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104127639725) (lf 129757338566676) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375425) (lf 990893083023835156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 1044925280483475492) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 819734302656217104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973385299) (lf 9298086850338686091310) (lf 5973385299) (lf 5973385299)) (node (lf 8121147479) (lf 891817741928415288) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 1080971123422527516) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 16443138213) (lf 8264916049926136627228) (lf 16443138213) (lf 16443138213)) (node (lf 1135030266232520860) (lf 1116998268757901376) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 1098993765584724050) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101165137297544) (lf 1116988376039227438) (lf 127550328864828) (lf 101165137297544)) (node (lf 9224227823600260169882) (lf 900814488306286632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 9298276023513268551766) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 111059801702408) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1080977171206242382) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 1135030259721961512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 945846088077295652) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 945866982354993172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 878296495001272336) (lf 9002812839971183280166) (lf 13355786375)) (node (lf 25841409253391) (lf 9150449830861283524624) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 13556768828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422740499) (lf 113262784528424) (lf 1098976173398622258) (lf 3422740499)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450662432) (lf 927851480038883400) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 129757942898792) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 9003056051943247773766) (lf 8043618171440365453450)) (node (lf 516155) (lf 1135002771930857512) (lf 516155) (lf 516155)) (node (lf 62129453998121) (lf 122604673794056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 1062964969907830792) (lf 3359007) (lf 3359007))) (node (node (lf 1315106069458231330) (lf 1135026965952036954) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1053962173398212802) (lf 7379535393577343860780) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 1004400584578973734) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211609) (lf 9003056024455457079316) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13490004103) (lf 1008913528579162128) (lf 129755929428006) (lf 13490004103)) (node (lf 16174669997) (lf 1134986279256752144) (lf 16174669997) (lf 16174669997)) (node (lf 66526963769417) (lf 8855337977568157040698) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 120959568175174) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 151738241949714) (lf 878301994438541356) (lf 120959836553272) (lf 151738241949714)) (node (lf 9076653869361651826838) (lf 9150449837458353291292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 9298167929425630068808) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 6789140484234552836104) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 900827140743299136) (lf 1098993765584666706) (lf 221199)) (node (lf 17248559265) (lf 900825483422728232) (lf 17248559265) (lf 17248559265)) (node (lf 1117024664621449416) (lf 1098953083654496264) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440943) (lf 8560027921910960783380) (lf 3440943) (lf 3440943))) (node (node (lf 1035927981531652258) (lf 7600761199080276983824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16174932169) (lf 900814489111822380) (lf 16174932169) (lf 16174932169)) (node (lf 1990771) (lf 1098983323579875366) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 8560054952304818077732) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 891802892078989348) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 6715389541134645952528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12470512453668972429395) (lf 9150666019036560490540) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724918087124272316500) (lf 1004418177570586674) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 900809546141335580) (lf 120957688053802) (lf 1171471)) (node (lf 11289920815357025861650) (lf 1080949679992406044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407790235) (lf 8855337980866691924032) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 15839346783) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 1044943972181000252) (lf 14429642887)) (node (lf 67624059232299) (lf 8265123215508996046876) (lf 67624059232299) (lf 67624059232299)) (node (lf 827429) (lf 1080983764853276756) (lf 827429) (lf 827429)) (node (lf 9482761497348356702400) (lf 801715504489578504) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346525) (lf 109964249694280) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 131948912214056) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 860280998322323492) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506497) (lf 891794094777925652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1062977066414964772) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 7084387473004291375120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 1116988373153251374) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 1004418177973239864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 129754317946930) (lf 1187857)) (node (lf 16443187349) (lf 6862972507520915324956) (lf 16443187349) (lf 16443187349)) (node (lf 1826911) (lf 9150548936441364922432) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 127556167467096) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 15839494204) (lf 3959660571)) (node (lf 33539064438813) (lf 981879282806915112) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 9298276037806919712880) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 1044909887320457224) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 119859854393428) (lf 303139) (lf 303139)) (node (lf 5973286921) (lf 7084333445201925619756) (lf 5973286921) (lf 5973286921)) (node (lf 16175194287) (lf 122606553071652) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 945837291514511380) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 8855337954478412857360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 9150593966940080570422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024345) (lf 127556167467068) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10403094675) (lf 119857706909736) (lf 1099008063396806706) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 837755298235498524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 981894675970031688) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 1099005860212703327) (lf 2105567) (lf 2105567))) (node (node (lf 10478020867438799962132) (lf 864793393975787578) (lf 129756466593874) (lf 10478020867438799962132)) (node (lf 1564859) (lf 100061195714600) (lf 1564859) (lf 1564859)) (node (lf 108807456308923179341512744) (lf 111059801989128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 129751499603976) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 1135030264486920288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 9150422824656682041388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 891817740720455718) (lf 16175194349) (lf 16175194349)) (node (lf 3359067) (lf 747687702123823140) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 1116999919636250640) (lf 9002956955159259398182) (lf 900799099506311300)) (node (lf 12953428113) (lf 9298122862643030704144) (lf 12953428113) (lf 12953428113)) (node (lf 12691900403601495457864) (lf 8265069188806141919290) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1121531563521933496) (lf 129755661197382) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220755) (lf 878307491996762156) (lf 8560235107285029503032) (lf 1220755)) (node (lf 66524816023607) (lf 8265042150715703230492) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 963883575726997582) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 738665111585325064) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 105564055699520) (lf 127558113624152) (lf 1319067)) (node (lf 1728707) (lf 1008911876090232872) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 860280997248581652) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 990883187419037716) (lf 3162419) (lf 3162419))) (node (node (lf 31338833174565) (lf 8264843985735028801552) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174932113) (lf 9150485875051465343020) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 860288695306485802) (lf 7718199347) (lf 7718199347)) (node (lf 3178857) (lf 909824992269975588) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 111061680980004) (lf 1597575)) (node (lf 96218878664843) (lf 8264916043329066860560) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668972421138) (lf 7379562416274619760686) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712114419) (lf 1044940128856637490) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 89620667334684) (lf 129755929460778) (lf 5301739535)) (node (lf 12550824083) (lf 6715389547731715719196) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 8043708263219759530048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619388) (lf 115461539430482) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12416376969) (lf 878307492130979886) (lf 13556711484) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 9298167905236374257692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 1135030259721961556) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 7305739390291907379208) (lf 3260675) (lf 3260675))) (node (node (lf 6510092321) (lf 1080973872671359048) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 1008923970718318632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598572) (lf 828752497765449764) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195205) (lf 120956211658772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 7305676356389798494246) (lf 2617368583)) (node (lf 4094009387) (lf 9297996761853464100880) (lf 4094009387) (lf 4094009387)) (node (lf 7852433429) (lf 7379562420672666271798) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 1044936275599810616) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 100066497314856) (lf 945866984368259122) (lf 9731956873)) (node (lf 134152768077972) (lf 8855220867485170778140) (lf 134152768077972) (lf 134152768077972)) (node (lf 778319) (lf 9150566950839874437184) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 15839518808) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 900819991971561526) (lf 134156257230908) (lf 10537361547)) (node (lf 68723839311917) (lf 1135001672419213352) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 990900778800037896) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 131954482479188) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 6863008545114027376684) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 129755191214116) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 120956211888148) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541129293831) (lf 900827137522073616) (lf 945847186716327974) (lf 22541129293831)) (node (lf 16040452267) (lf 8043708236831480463376) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 864793388674187322) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950812216) (lf 134155384815676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 131952334995496) (lf 1044936275599523896) (lf 14161207443)) (node (lf 135802102669463) (lf 9297996768450533867548) (lf 135802102669463) (lf 135802102669463)) (node (lf 876645) (lf 1135017065582329928) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 666607515668217864) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 107214866645050) (lf 15839346776) (lf 990879889489084564)) (node (lf 70922862567457) (lf 864793387331960872) (lf 70922862567457) (lf 70922862567457)) (node (lf 136905372803301) (lf 74773166751752) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 1062977064535916552) (lf 3162407) (lf 3162407))) (node (node (lf 56628540153895) (lf 1135043458626453624) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920488879339913230) (lf 864785692092792876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 1004418176765280294) (lf 16175177961) (lf 16175177961)) (node (lf 3539291) (lf 8560036937906308562980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624270987) (lf 107212853018652) (lf 1098969576328855590) (lf 13624270987)) (node (lf 105564794618000) (lf 9298239956233342550032) (lf 105564794618000) (lf 105564794618000)) (node (lf 1558297154224275482) (lf 1116994970223018042) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8389615707) (lf 1098987168514957382) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220741) (lf 94568939421740) (lf 1044936275599753272) (lf 1220741)) (node (lf 1515703) (lf 927827290783072284) (lf 1515703) (lf 1515703)) (node (lf 1925315) (lf 1135020364117213262) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 9002749773083725561864) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 981890282822516800) (lf 1099005860212703320) (lf 1826977)) (node (lf 1630279) (lf 927851479636181032) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 1062942980480253972) (lf 3359031) (lf 3359031))) (node (node (lf 57728185999399) (lf 774698303698042896) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079569) (lf 9150512896649229615148) (lf 16175079569) (lf 16175079569)) (node (lf 16443662515) (lf 1004411579963850794) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 990893084097576996) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1098989370759610404) (lf 1335443)) (node (lf 129204227498123) (lf 8264925050528321617936) (lf 129204227498123) (lf 129204227498123)) (node (lf 981902380672499858) (lf 8855337970971087274030) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 1098983324385181746) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745239183) (lf 1008892084880695324) (lf 1062977066817617962) (lf 11745239183)) (node (lf 12416606373) (lf 7600833263271384809500) (lf 12416606373) (lf 12416606373)) (node (lf 139103053766813) (lf 963875879145603136) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1044950569250971730) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416458889) (lf 981880387217866798) (lf 120960372588604) (lf 12416458889)) (node (lf 855786745484361882) (lf 783720896249823272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 8265123247394833252438) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8560117987306438590472) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 113262784577614) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 1080983764853276712) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1004411579561197604) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 891794095985967124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 801731997163995174) (lf 4765048839)) (node (lf 130303739125925) (lf 7896071233846752313360) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 9150449851752004452406) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 1098979471933562936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 107215269134376) (lf 9002956961756329164850) (lf 1319057)) (node (lf 1499191) (lf 7379517370382741323804) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 9298167925027583557696) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 127558113624159) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 129755660353606) (lf 14698111123)) (node (lf 11658900736126696767532) (lf 95663149137960) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 62129454227497) (lf 860285394489851912) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375389) (lf 111059801931784) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 8264961094718503436332) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 1098968476817285156) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424599) (lf 1044956069761974292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152083120300038) (lf 963877532305375248) (lf 129753512640550) (lf 9740205152083120300038)) (node (lf 96218744414351) (lf 981863889644453904) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882121) (lf 9298023806540972556346) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554793) (lf 945864779774967878) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 990900782021263416) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 8265123239698251857992) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1062930885046861832) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759892) (lf 1080966176089964602) (lf 129757942988904) (lf 120957017759892)) (node (lf 11806492703664705601568) (lf 1008908577555300392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 129755190984712) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457321) (lf 738671706776043540) (lf 3457321) (lf 3457321))) (node (node (lf 100617059360903) (lf 6715317483540607893520) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 8855301941074556616748) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 120959098208294) (lf 1974509) (lf 1974509)) (node (lf 3440993) (lf 765702100633337892) (lf 3440993) (lf 3440993)))) (node (node (node (lf 909820593553129611) (lf 878297595318222876) (lf 801734196187250730) (lf 909820593553129611)) (node (lf 131954281660560) (lf 837755296490520604) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 8855446063959214129210) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 13557555288) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 981879287706239020) (lf 129757137535032) (lf 5838921751)) (node (lf 16711622839) (lf 963856087936303132) (lf 16711622839) (lf 16711622839)) (node (lf 1597603) (lf 8265123242996786741326) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 747672310840082440) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 1008913531800387648) (lf 1099008067020685416) (lf 1826971)) (node (lf 12027736546106405347334) (lf 1008916274136809512) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772246187) (lf 120956211945492) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 828743699323617300) (lf 3391803) (lf 3391803))) (node (node (lf 57727112224777) (lf 864770297587630096) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429406352) (lf 1116987273641623596) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 129753781362730) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 111061680750628) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p37534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a663f18374884318042104bcf979e2b9c56a832915554a5e09b8154a52b1bf42c586aaa52712f431c838908a1362e6c5842d1d514a460d2812488430374210528f995e0cac63d528d877a0f641ce528b89621be426391ed06bd4a26098840708ed49a61b6857f0a012f3e9348be106562f3a7b7cf6f029a416a943c4f1002e07aa942c4b9034a1bfc2694323869e0c8a941c16f02f20482940c1a509a549fe0bb8185024149f69358159833205e40ac527b81a6108a93cd26f24e549de14e8023044249d60a08324a4e701140f55271897612f420e526f8a6a14c4371526d842a0c82146c1b5051949ae0cc8120a4d30cbc19a8c5ca4cf2c1463b832b194d49961b780d30841498e341832286d31c041b4526186de108292fc521006a154403087f30e4b1f64392518d8dba1b6c8c6525d820a0b9a92dc1b90a5a079a92cc34d03460da28d5c0950692168c37a91f50b8e1d968d58764a4af02541284325869e0c9292ac34f0d060c92929c57f00fa08b2928c4a10805493e2838550a49b06cc039820ea49716dc2d98500a3bf06cc8ef5249877a0f7c1ce524787620e9489e52458762490e2838374a4831b4c3648670a47f041c227523d82de05e4091523b869e17cc2fb83208f371f643cd523982de05e40945237a37a039a39dc7d90e751f8e3ce873d8f0a1cf23a0c6f90656063c09983470fb61f743f18831104e1f943be87410f1e47840a791810506038417582b6a32f14dc8cb52358a2214b490241e38dae1b540f18260a467118c2635231869a1c340d58368a45f1bd42d1922d8fc248ae40087ff0b8948a637486770d361714913c825104e1fea912c6ed06b9488e25886f5099148863b78736a43f481437d86e2a43b0dac25f84bd0739199e33086670dc5486e130807701560f2a3b7c81f0edd04ae28086150b1d049e09381710255486606e8424859b0d2416647238e461e5a8f3c34523cd485e1b5804b01560e720f4c1b900a2096c0f4521585a2465a14dc023233e0a6c1725213827604dc1e452118f0e483e4188764a41b209c3a0520b834648260838128a40f46ac3d452058cfe19f428052038aee16ea900c1b903d1465e0dc9196a3ff15ec1e583c700361a1428051fd869a0da28fdc5130cca157a8fcc13108f547de2d185c6a3eb168c0e98250a3e7127c35851f18a2215cc2c951ef8962065c8f384c923db1e3c8f5c7e50fc547a61a482ed23cf065c1b051e3820a068c17d8128a3c319ec099831482bf0d3c34585a90dc505760ae816f02bd476e21b80c301d1476628481c6a3ab149401f8380a3a3068409451cf83e2472e8c490a380be421e3a6872390421c8a389c71321ee144487c479f806a0182389c71321c91c762ef83fc8e3302bc13d46738d061b8a337c6730d9619ba389d1db21f61c7438c8f1b0762421c3ca87130f3e13a427291d8a10f140c27484e506ea10ac8ea83cc8e3b1c6478d91db21f6140c00c83b10e3a0dd485190f48e3b1c6478d807d210e4744281879b0e3a1d4c87c85191fea47260ff9188a38346a43ca47198e324704843807d21c9470687c85191fea140c86991e50ea61c743cd90f90e3200648ed90fb0a06439487a85df017a428c1ba839f07460ff41ec90dca14713a4273842b23951ce627484e3076e0e6238cd1db21f613a427291c90e961c4c3d98719004a3e1421b90e521ea47041e64719a3921d4438c8739239e476c87d84eb09d2008c06090a31f0a10dc07350a381821d4c38e879b0e961c4c3d991db21f6140c06880d3214643ac2f6842b08260dd421d91e0a393478c7fa81af239e140c0e381c9239208d484351e5835e08cc0e451e189d2138c1cf83a3073643728eec1990249473e8ee91e1239d478e28c90f8a3c3011482581b10a0607cc0e351dd808e4374016801323b9477e0398212a3bb1d4c38e879b0e961c4c3cf852123b643ec28184e909ce0e8c1c08375087610ac21090eaa39313ac27181f32391476e28b90f8a3b30f2c1e883d921ba14848ebc03506fd475687a847d21d5474e31e811105c9474611a91cfa1f214647fa51cd817a01ba8e5d0eb08fa108a8e4d04b04a607a28e3c011001201ba0e2c1b3046a143c0e251c58232044c0c451c38c7a044422751c188e611f487585eb018a10528dfc0e9237b1d443fb8738a377197c33186e2a3731a0424a51b386da46ca8dbc52d05a601340f551b5823604540c451b38afe01f41e551b18d160c823f7c5010b7617cc37140cd819e03340c447578fde1d5a359c4bf0b720f8a358c6b10d921aca8d7c10505ee04823d2c7d90f4946b636385c7105e46ae41887f8a3531c4c3cf47ef903e1fba3b0c81f0ec1469e08381888f6f1c643db47f18a420dfa38ac7150fe11dc638c87708f431c543d051a58a2a073a3b1c5e30ac11d663ac88210ec5073e0db81cea347207c3ab51a18fc21cc640087308b33042c08780228b2b16642728594a33f04340848022a33b040c0808022a3371a0409d8494a333025405a519780a207aa1afc34506bd1c7e259819509921f6c38f87cf08f5465603a8255045d29765328a6108ba29728c9c199020a04a28c8c13702760f328c7c6d10d9e46360a881530311462e0dc801709e207b279ac3a307620eb479a5189835e07128c3c6d10d92086c1925185809201340c45183884e3ec28c0c19706b9) (ReplayFast.packedGroup 6 0x469e25e91a6a68b1bb49a1c35f0d364d06405878881db03cc0768022a67f1efc221526d832e49b297ad2f50b894c9e37b9326a67b1d543ce533ba342132a99cd20f0e5d4cde10c8580a66b467c173533381320f5a998c18f24d94cbe3468498a65b116c1bc862b01fe110a995c10505c94ca62d092fca64f4c14992d2f70b894c8e37481310cee1a6c984847a8e8b1d144165321826611ea98fc1730302048a98ec52d26370114900528da51a0b3a98cc52d24014c5e376835ea62b04ec24b531382ce4c462d083d4a61f016c05a530d8a6e0e6a985c67708f54c263c2882a8f9b1cf43e6530782ce08d418b45c98db211422e1c5c90d72170a982c18f26071bdc1af53018e661e3a97fc6f906bd49b637c926ca5fb025c1ea52fb812e49da97cc7ff0b8d4bde3c88804a5eb4bb426552f3a4be01ba047c08f01694bc62d085c6a5df0b3c976d1eb10054bae3d4872ea5d3169c12852e38a5a49ca95bc7b70f314abe0c08128a51b1a6c944c80b0fb949e69669277a34202d2936c35f0f1e47ac167525f8082010c0c44005800a1d1a92ec52b24af14442af523582da1fb2919c50b25bd489628892a0a4370e1422851ff8cee20428fcc097016947be0de9276a3d30db4946429b86a20a6a095c517025541de0dc90768f7b189c3de51e586a249728ecc3ab24bd46660dc9278a3030db490d483b89664a2241cc6f1246520de1a291ee906b0d3c971483189764ada413c4b3255d20961a5925690430d4c936481f837248d240bc3452449204625991f8900314348f247e5835e47623ecc6f923d11f561b691fe851306d414441c3835e070a1b0c34506c1093e1a5824e842706cc109421183660842264c19323310b3e25884c883b70d2416741b18362076a0eec1b103b909461a5825085970d24165424d869609320e3c1af038d083e0d9820e839306bc0e4428f836a0a3a145c1b505151e4e1a2918086bb0d141ae435b868a0d6a1acc34506b111de259847688f712cc23d43d5896e0f5223ac4b308e91e463c987908ef71e4c3bd476d8f261db239ac7930e6905b63f2816c8e871f943a147af8fca1eba3c2c7e50fa91cce3f287328f071e143c147558f0a1d52393c7850e4d1dd63c28774800b1f6400247cb8fb21f2a396c7d90e591ffe40087fe8f5b20043d6476990021da23afc8010ebd1ee640b87b88f7f205c3df480b904e20923e8c8270fa11dfe413877e8fd320c43f4471b90621c6a3e7c8310f9d1eee41887ba8f5320c43d4477d90621df23bbc8310eed1fde3fb880a8f931fdc3e447818fee1e02395c8110e551f1e41087c689c3207c2704711903e1c423d9c81f0f651b1e41b86c6906720ec363482f90661b1a3f6c8390d8d1fae41a86c68fd320bc36344e18fd213823a4c7ed09c11d1e3f584e082db1d240b6471b8e8e05b2002c71b00091c5e38b80048e231c440024315868e0c5218bc347062d11e62598478888312d42204443896a110a1e9c4b707a50f5e25b83d6898712c426144c5896213128c1c43323054b660dd92d8a5a312ec96844c7832e131a956c34f255946e625d91b886d30d341b4528189724a02939c1b924e548fe25e923ea4d306ec9345263869e498a93dc36f24f54b9e1809258a42b14dc90a52cd832a488a8f3c6f923cd078e05381e2a4270db490952198c02486239cc0470e7147861a391e0a3630d3c8d8519b893e466a130c35304c10f8e25f83e2844f06ec113422b837608aa114c1bb0451124625d8490879f0db41e743c986da0f221e3c36d078d0b8e1a882e285cf0d4417342e986a20ba220ec36f08390c9e1a7832686430d3c190431f869e0c7a0f5c1b903d5079e0dc81e683db06e40f6422d837608b28cac1bb232910961b78424883f0dbc20f41e5837207921cdc36b0735114e25e845288a312f4228444f897a113a170c35105c10b961a882e4853b06f414e422f837608ba1cec36b07390e661b58398872b0dac1ca439786d60e5a1e5c36d07950f361b683cc88470dbc211444b897a112a226c4bd0899134e25c84d2893312ec24c449589761252249c4bb0925125e25d8496a3230db48c852c386d64b32943c2ff258549c61b79270a4a706ec92944ff89fe4a1a8e1c4bd2385474e1a891d2a36f06e48db5077a32e07ac29683bc83d314dc0f44f6d9eda3dcc2199076a5cb4a64074475d902e1d723e1c7e50f851de640b8778a5c7085418f52e18272055296fc60f25bb0dd43cd880ca5b7030c94d52d984aa01d411552d78e76203296ac1a502514b4e2c185890a014b460a191b8a59f011402883bca59b014429b839ca59706f4341867d05394b2605380a300454b1e00784e9039d4b16278801724014b0e1a88633020a0b92263c4b10df2131a8c3c141230d3ebe2188faea5830cac9584faf885610dc7d7442186de10827b6c431086e3db295fc10725254af60db802724e6138c0e752bb831e0cac95cc12f029d4ade0a1809b03111ef637884b5255e101c3e787d11062209c3ed87bd2466058422052b58a22158a959c1910fce053c3a2c7930e894ac60cb928aa55f04cc33d840708f14ab63418320a557118c22c8caa899712c426552a988c611645cb45a98b5616a428052a786a2041417052a58fbe205640b8814a54712c40c884c6a54314b42af529f8a3209040e7529d9f8610b48b4529b81ce)) (q (ReplayFast.packedGroup 6 0x376415a4d598e9e39bc3a78d691b6e36441a8835303fe079c9f48d6509c613bc31186a91ab1399e28b862309ea163a6c8c74f1b6e370c6c88e752882399a6c8c74f1b6e35a40e387530e4a1e7c9f48d909bb30d3c1a88d9d81a20a726c8cd65288235626b4cdb11b6e50fc1a883531ad236f428b942c9ad337646b48db51b8636741d1843706a20d4c0f384ef1b2137666db943f1b6a510c6e18d9d1b62511c6ca94411b7a192c9fc82011bb1511e6e18d9d1b6a0e8c9f482af1b7a36ac1de84310c923352a22c2ed1895510e6d88db50fe61e6ca218dbd2883145ca205443a88649146ec5443886236aaa20c35106a650b6354942d0c4536461a7835125360304061829d1b2150fe3208dc31b3a36d41828d9527d234e410091d8a87b10dc96d5433a866071aa1dc6491aa950e6a148e58a86f1c44394808ca86b4d642a654338e9a1c549fc5431a6f2071aa17c34f06a20d4c0f28013053a50b627781e69cdf370c1d183b11cdd36de7638db727d2357a6a6cdc306a20d4c0f281e727d200b400884ed1a9235341e583a307a21fc2a15cdc306a20d4c28f852103da01146a44e6fa7d235226ecd3e91a7136de6ec81ff1b6d37666e18e6f1b6e0eac01a8dd90fc950a61a78353284f15fc03e822ea83337648c4508789c6079a71ed3590a9d379e27683ca9b8b14146e24de18f6e1e8a6efc50926b61f926ecd08700c13756195926c9ba71be441b4dcfa10e46226e4c3d1015e16f41fe4dc58bda37326e1c35106a614dc02881ec9b1b36346e18eb90c963aba6e1c6510c9a3b326c6ce311c6a192471e4d6d86a20d4c92d4d3b89da00440f6474f9bbe370c3a78d8d0a1e07243a9879b1a76373c3a78d8d0a1e37146b681830dba376422883a106ea109c2188dd526e2379a69dcdc30e9e363428781c90ea61e6c3928dd3005a011c69d8dd9075e0dd43a78d8d1b8a35b41d784311bce0abc6e481fb00c1374ea0c8de1076a14ac1cc83d91ba5509607a84a4a8470f648d95419a83237546e1874f1b1a3764a10c509084e507e1d6941da6f20722a0cc74f1b1a14246e18dc51ada07243a9879b1bb20eb41ba84311bce17d4a0c541b8a420deaa0cd27b08fa374aa08c047073537166e294190ea61ceca0880e298f30cac19c8c78a833370c3a78d8d282f143c0e454158bb2165291bd2370391373632484350c1d370e6e18dcca82717d43115411829a37326e2c0c5018637546e2940f869e0d44a06c0dd0c020a72a05c5730b1d370e3a78d8d046208cc6e1540988fa12aaa03c23d268d500e28d81cea80308a41138de389ca00240e7474f9bc637243a7834f02ea05f41a8834d1b9a5004a0182b11ada05540a68a9715322a6c177832d179e187455654038e9e3734a008de31b9205d40be8351069a500c6b68155029a2a5c54d940585da29e2a01cde70e9e378c6e486d10dba00a4a028de10cd6192ca0154058e9e4692a01c34f069a03d45e75401846e370a6f1c74f055a0a7c1558dcd1bce37146b6814d0bda030c8ed87370ede0a3c1858dc39bc6370c9a3c34f06a64d1a9ffc0e725ae183a3a7c1cb253e378a395c72b0e9d4ff61d58521006a0e029fdc0e7237a071a9fcc3a30a42493a209c5ef0196104a9fbc1c90c1e4fd63fb8750a7e71dcc39d80e6a7e317b430753ef8bc609fa9f6c5f524f54fae0c1817502454fa61a8835327cf01140f253e58b4617129f1c3470cf21fa299ed33d23114f861b7897512f225c4203914c8bf717fc2fd469b8cf21a6a9cdc1a5020e134c3658450a6c314ec9cd83bc8f8302649b047bb820e048a3d6c0970f821eec3d687db07ae1ae49e853df80c2421c0e353dd828a1a3424a53a18dd64e829edc7050cd9026e04d809d00454f6609b813500d201940115301a6020d829ebc12f0cf20c529eac19f09a54f4e37c93d1832a132a9e7c62b01fe076a9e6c50f06e94f2e2d085c4a79318a40ed53c7a78e440c326917ea78f19243289106a78b150c5d153c38a862eb2978c54525e14f060888452a77f04d40aa53bd81b6035c0c453bb87c60fe29dcc3bb0ac94ede1a7813903114ed609c8324a67f03fc315933f0f154e7607f939c8eff1dfc3c452ff832e4bfa9d9c67b26414e6609c9262a6d71ba40c8934d27324a322b3c7e926d515962b284e30acd4ec609c9376a75f085419253ad8daa12529d5c19126994ea633b869aa74f1eb43f053a5822211429d1c10708a14e8626592890d31309604b809518494a36375928ca73f0dbc1b68492a73b18ac166539b80aa02d29ccc7e10d7e48aa9cbc10724354e5638a8796a7271a2c9c8c21d06494d7e1a7935ea71f009492f8022a71b44ac21b8f94a71714cc1cd424da41e09329c4c10502494e1e0a28322a70b139411553838f7e1f7a9c0c7ff0b854dfe0cc815aa6fb1f443ee537b85f648c29bcd33d06e94dde10a9254a6eb168c8fa87650b894dce09a813700454dc62fa9264a6df062416c8260a6db1f443d5536b8ff217129b4c13924a94d9e36586d30d5d4d961178242a6c718d437153618b4e0f529afc687064617ee2fd86e2a6bb169c127535b8aa24d6638a874ca6af1e3c8f584caa6ab15f411753538d160c929a8c6d3089d4d3e340849b0d5d4c5e19c9316a69b1bac167534b8fc21ffc39887db241e02542d191f7104a07e405a534986724cc29a3c5750451) (q (ReplayFast.packedGroup 6 0x36ec0d9850509c106ce74580b31b0e06bc6dd94891d4652947008e911a8e12ec25f83c70ad206cc3ca8375085613861588ed2836706cc27041af81663a2c7128d871a8e06bca448ea29a8f12f425f85230a42351a0d7cd630a1206bc25d84bf09c215a41e34d63a94a3924284874b231235440fe8d63023a38ea270c4e10bde17ac70e82a91da53a461cf94a11ce60e9c75b4e7d8066473a724c2351c013896a3e80b29bcb08e4a564daf81960a3a059c0b31d213696291803303f207726a8c5092391353628491889a8f39cc9618de4816702cc7428da51d2a351ca448da91d16141c7658d511b821e6421585eb0fee183c3248dae9a8f3b2c11c8e8b0a0e52246a88e570f321fdc7458d4d0f3a1d543f281ff023a351a6a6ce8b0a0e52247248d4d1c49369674280b31cfa369474ac029253d39f6a4484b90976528c74585091aa21e743aa94ac9aa33a2c6a88e7d08563a526a8c4b9097e0dd46a8839f290b02f41fd4d4d8bd635326a8ce7d1aa23a5421592448e23065c37c836123da131a206c711081a1382059d4851d0902c605880b324694cee04b81951ccb4cec05a4ddd897a12fc6ee92c31cc952be25e84bf1bd64b0c73c54ad8a1207223f5c8150fd552ae01f852506fd1c5e3db8716a54b4a9432d54a989ca08b290ec0472439528e35484a29d971aa4a514e8b9d963a2aa42c4b902ee05fc25d9484a94f0bec8fe4ecba8fa3b2aa52c4bb097e0f3e03e857f079d528e25c84bb0945520625e84bb2901528625e84bb097e0e541cb84ed00220f3a96bc0e725ae18429aec09926b9527e0c8949da91e0b3aa4dc46b29331f1c3cb5497830a05dc09154958dee16840c99493a9160d82a48c6f5259a523e97685c6a91b1bdc1ad548ba5f21e329a0d3410d31373e6e78062a91312f425d9482a90f17d4938548582aa1292a41c0d3083d493e2f680c306ea1e543ce87990ede1cf4927548186de4862a3fc027253d51f625d84bf28f715cc1e35479808e0e5a9eac6ff09424f52a3bc06d050151d63468145064951ce26a8374a6871bb433b9342a61b014498654718962182c41c92a50cad51be38186708ce71bf43395221818617b40739221051d51b61d6850728d719440fb8550a8d34ef49305467807e0772a32c2351e19518e2958398a37f08e48df546180020e02a2fc239039151763408490a8b715d42c954598bbe164a8dfc14d237e0722a2bc57307955156324854aa8a708ac2769200a8a315fc1e65359a6b24622a27c4a3027612b2a26c13b0931512e0cc8154a8931bcc91a5447829212aa8ebc5210756475aa21c2d103d5510634186aaa87f041c226543b8da61b2ca1cc6210d5550ce03d807d06494f0631e93c0a85f139427183d9073250b600883caa3b3086c0a0831e8ee3032c14791d90391000e3b884d923121d2c3b0876f00051dc614587710ea2070aa15c5f5051311f493d400385160a2426f80030425493e3fb828f23b60ccc30851d98ede1d2a8c5c0c301c5421e001828e9d0f1d4c39d80e29ceb1e4440e4e6f9576074c53f4e6b8de60d825e8c33917a1397627284f50c45396617582b49c830ccc62b4e098e221cda6fad1a303b936de27784e70ac51536060854c9ae309cc2b04d699ad210c42158e969ad33a942138eb89abf10ac3074d4d8856192c3074d4986a60d3413f479f87561e7a419c5210a9d1d3e2fa926081071d3c6b680828ef713d4117454d818a0d3c1a8940f053a17dc75241b58e460dd2041c74f0a9a020c0da8d688e8f1e943a341b5836a090471c41b5a7d2060c0ba82ab0245020e6b48d4d10664fa46e1835106a607940f3942f005a147c0418e091a7e08048ec82eb030605d4325877b1c3d020e6a48d5f0402020c1a883bd1699020e10081b505d6060c1a78175069a018439087270fea493c177812101ea2d5c540828501061c426afc2411abd35a61a883531ad135261d183b11a9135361a883531a9a35a6843835106a607946acc007039d35361208ec69a7b0d3c1a883531a7708a469d82269067141c2858ecd055a20ca698c23f268d20ce283850b1d9a4fa40c181750ef70ac4090454d8a9a181e283850f1b6915363a78db71ad215349f48dc31cd6356c1d2803506a20d4c1a681e503ce0044276851f0c0e177c13c4607846207243a591a906fe3a1c1e883ca8a9b1d3c6b48db70da21b743038641106619ac28b861d0c2e34c46e1835106a6462c0dc81c728661d3438a854d00aa1dec28f85010ae639622a6cdc306a20d4ca158d490a9a01142de81ed1a6f13b42c74d3183fa07fc9f48d4090671d3c41986411b860d3c1a8835327d207940f3942f002213b428f822f0ef607fc6b28d491a7e34f415783a31aaa0ef469b8d4308660c2c63048338c820d441a993e903ce147c6e18d4d0ef7071ca19874d1a921c541d8924e8c0f1d3c6b481af1ab235340e3874b0ea61d343b787250f361c5473783b1248a10dc2158e5d1cea493c2a786430c8e181c270859d0f3e0bac3a78dc3068634c4a1c8d711bea0a842b68e091c8220cc185877b051e0a2c06381da9ceb0d441a9851f03cd39763028dc31cea148472e940f056939d61d8924f0c961e7c7134e6f9ad235349f48dc31a9250eca194d4d86a20d4c0ff81e503ce4fa400884ed1cde1d2c8d48d4c9cdf0d3c1a9822f1a7a20046a14d91857a) (ReplayFast.packedGroup 6 0x4e1e14c9386aa5f0b94171810d240154b60a0822aaa5713dc2dd5529837206f417155278daa1b34355482f8fa220baa92c5270abd548e293855caa4315bc2c9551fa14635426f5c5b51bd5547614c8322aa371b9c3058656aa33109c7d95517855a1aaaa8ac36f06d623f49e088e6aa27113c225810f073154460de836f0c021402485c90912161402482c903120a1402a87c29505c9543617794acaa17041417f91d0aa130a549955507aa0e302c22d8c02aa0f119c22f8c008d6f1adc22f845717fd1ade5fc8465180519762a185491665196632e86b70cb154162328ca2aa0704ec21155018dd6130aa7fc19113c5042e228810b089553f69d994fba6da1f02a7cc49902f2114aa7bc67702621d1634c8745029d1cfe9f1873ea9eb0ce45535315893e4c52a79c6f1099553c60438a9ca9df0a448e954ed82220ba2a75c0ff08814ace95982cea9d31bc45d454718a8651c2a73c339296951b6377946c8217042c2114f9f9f3e0e8c7dc54e58522498aa71c17905d153762a1819729b9538637a84caa9bf1bd42614bc3952e0ce45e1524782d60f5a79ad2471e69537623394db8dea523c265452581b206221c1c525070553660a2813d0845535e6a883ab006a428aa6ac11105cd37d66fa874aa9a71194305865ca28b3d5c1d29144a8cf1494a3341db8eee076aa68c339102d1e263e88788a99f4ef421154cda9963d3c1d08f3aa9970e941d7913ea8731b543669438987b0bc461e4b5596e20bbc5aa54c9809a07aaa63d02f07623bd2a62c3070ac9530e37894aea983051419354bf80a24802a5cc04d29711d5e2918da50eae153aa5ec35d297739d432d4f598c523a8a79acf351e993cf679e83a31eb152ce5d194b316e11d6608291d083bb1d640ee54b985a607aa775d4b9075e0e8477553cf8f161de49e754b99dde0e9480754b7965252dc59354718dde51c2a5bc379165952d626391ed0f2552ce37c93570f2552c63259178a95f119c952d2a5099552b6314865aa94b0a840aa54a38772011ca3154a1809e47baa38c62928db16fc32d9461902a1ff2704ce0901d1510e1d880331b4a358c02f53ff833605529f4c04707314f7e2f680c3051d4f5e5ba833b15014e9659b8a7906722c929bed201262f004411547718bde1dc214dc4fb0535375e2838dd69d471b9c75147bd88ba1ef28ccd3e9233146061a99180a39f10c48e74e458a4e3912072c50701c919ce1a78672a5cf148ca364839896220e28fac34b23e94b7e19993d6a4ff063c98b5271834a48223c9c6f90f25487601391a4a4331c04973519b8976466a8e7c50b075e0dd2769c47d079936ee2838dba9d9718f49d24eb78a4e14a43714ea388c651c2748c62905993a1e10a94749ce70b3c9d383d69cc3013c1cb4e458ade14442804e3d8a5e0e6271dc6e10db212f408784511c4b012c0c44e1d886e3efa70bc52303b9000e70780831c6a37f470b823306160b040014e0f810607cc0f78e349c0349bc8c281ea9bef12fc05081889bd716c42804ddd8dd217126e8c0970b420f5a6c5c1ab0e1a134a514c07b090a0f3241bc6fb0cd120060ce91fc8c9f1684a484645860a04921c0c455104e4df426240e587460dd201cc53b016600e46c58507035e0e8c07292db1c2903966c581af0746141ca408e1d1d3500f625c84bf290900e640080551b1606bc1d1850706ea1e643e4879d0e7a1e548d480e1017a00e421e803d0546521c96d8e0e807b06140bb81248073362c07081af09ba0e04237846b000200f401c864f0c8a19440728191030a12f40bb8837059e1f7c3f087790e62076c05a8a29147e373617d81249b972e2c22e8b8c9b8f10f46664d8b9b8e038425e84bb1b9610dc6c58deb083e49c400984ef1c49372e0708185097a1b6c25d84371b1637ac1b7921924e249fc17284ef24e5371e216948708663a6a3d2c7a50ea506be29d80b3035e20060709496835f138472284e1100206bc6cf4801900206140bb82ad05620492403ce3d038d06be71d84ef0a7614240d78807047205346c3ce870391201e25e84bb018203142128dca900338ec27894af100e2004270c3b709c1201e25e84bb0bd617b46e592191b8d200629d80b31cc2367ca57850501c220046c3864b03fa071c15c875129021fdc7488dca9003374402294af1cc2367c403876f1c02079428282531bee37746e6880f0eaa200472248078a0a201c7398dcd1bb939ce29d80b29cc3009c94f8e729c7714ec90e8e611b8e520471d8dcb1b0e3a8c6cf80b3054e52bc32585eb018a141c21693fe9d4714ec0598e611b8e52046e58e3b1b0e07f428481c70ea61cec6ee80c50852039a748c42f0c1d398690e8dd1008a061436d82831cc20b940f54e61a43a3744724c2f724e538ee90e8e3a9b8f12f425f8dc689bb148429184dd1bb9389617b81ea9c030afc1688e0b01860a3226ec5210a46380471284dd295d38ee6e880452885137632484d509ba0eb496f4e258a42148c71294871b9538961d68e010a7602cc26a8e1d818a4a6a700c5210a46387470094ae9c3b14ec21a80b29c031484291853b290e372c21480b29baf0eb4a184dc79c164b0c6e34dcb897a12fc6eb92c31cc136ee0fe81c69b0f12f425f8e292586372a6b1d1a30e41351e8d4946089c312f425f9478836700cc9ef40b3816651f40d78e8b1b0e)))) (q (q (ReplayFast.packedGroup 6 0x2b442e295532b655276b0c8feb2aa1149636a95210c420fa4ab080bf0a220ef404f851909d2139c01582bb0a4a048c17b94a0979b2f3437785450b82200c40291eb0f220b3c63f8bdca11b013c924506ba5ee57225efc42922d12f365e68bde97932f5c550832b17913fbe37a949c9fd7400c11a908c9fcf3f9cb148feb00e602343948761249a0c2c7f74febabd207fc821906b06161dc27f0cfeb08563f82968d2d128ad3c0678095c1151954d6ad593692a693c06ae0932716dd3bc67808ef103e63d4aa34c6e10dbe51a2b16c1a706d1414e0fd81f120a558ae0fa8fdaa06f143c81b4ef99df23b9611b8ee4ac5308dc7f34ef9846a3be2b13d02d03f23f5281bc1c72bd200d411a9036abe314c4af8825b034e09e29bcd4170a1e4de2b12c4272045588e2859030ab37406c0fc8fd0a09f3f640fc902e9f073e342158f829faf0bcc1788bb89e070314216929a9df70ef41f4959a85a30af416882ba9dc73f5c77d8ef31dc607dc7734efb9df607f40f78f029df73bec78f4fd7a09e08040fa81fb1fad413e8278fcd03f23fe2827c1ff03e2413ab10c507205d587e2989200ac3b14c412d92009df707cc77d4ddf8a4607cc6ef55b18dc21b7c009804f2b61510e0fc9442ac3710dc21690f2abd307c4af455c38bda1842785cbcd2b853be678581f31df15866b0c8f2f1dd207cc77e5619ac32401c0fc8fceac3307c40ff905cac2f18742b1561588be11944d65613855e048ab08cb6717024c9c541560f8a4e58362888560ac17234c45e94dd11ad582622c8cd8ac0f3c6c7fa81f12095581636a86cd0d5650e430c85a8ac074b045ac560196de2a341958b5eabff323cafecdd319c5555eaab845f08ce2e5aaaecb8325522de25becb8316762d9c5bb8b59169a2df4379834b2ab957ee00f81bd255a051aafcd04b21ee07e478d55f796a62e94a388ba2abeb187441b55f397062de42318b7e9c770e5471e95cd2bca120471d55f184b609e40f395ef85ea0da27f3cfe703f207fc7e54fe79fce07c481d55ed846a427aa32d4651de957ae7f4903d2bd300cc0e350a38d9a1b64adc41c7a146071aaf3d19d02513d2621384311e9145b6af38427086245b2af3d17908564592af2ce3d2b9a004c21155e3886e48caac5c2a30d551806300958aab6756cc57155e18c421472566cacd15b22f4c1978c52abbb1b5436686ab28725772aefc6d50d9a1abaaeec6191bd5576e1f4952aa9171bdca459304ab6731641978bdca4074824abd952b0252049c08180f72492567c293920295a32b44ad983350656576c6e94ad195a2065cae055db85de2eda5e3c0f72b3d2b36566833506562f1a566ca9d06522b32aecc18f2b0d575e36a84a524721262849d093046a4022aeac6e10dbe574e9de841eaba3189ca5e4bcd979a2aa41948ad2ab9f150c2e355cd8db214bca89956a9f6310ac7d848f38daa1b644794c7f8dee0d82589cb13065631faae5c61d05690b2e31482caab931bdc2e255c7a9be4bb697685c2ab8b06f46f555c397be022c57255c18dea4bd2adfd5b315a32b441948aa6ab7b1bdc2e055bb8d9a1b6430e866aab73187433655b78dee1704adad2f726052f3619a832b179956ce19a832b179556c60a38188aa5b4ab4a969262ab5f0dac1de4b17962e0cb419c8ad0962f320c1958b16ab5b08549da55ab8a4a0a72ad4c5b72b4e1864ac855a78daa1b3435594390c32492aad2d5a5065a0ce456a55a5963a0cac64355a3ab2e2922ad0c6cd09a6126cace559f82f2060403f919cab3b15dc1ed83c6aadb1b8436f8579045e55b403a8188a743182c23193a0a6131bb419693b326121a6aacbd59713c60ccc517559b8a5e16eaaccc61905754e1e36a86cd0c321ab49c384a4aaff1bccabf5597865a0ce44f055958ade163aac9c197099556462b7958f8b1a1402ac6c80b0d294a96378862708ba4a92ac5c0dd084549ae07a926aab1303d415e55498522552419155878c520bbca5e4383807e0e0aac2c6eb1ce5560e0ca94c28fdf15e43f743918722014a6d7c5ed1b5d56060788154a9f31b5436c94f8aaff1b9c65f557da1ba0e8c87b54a58272529419142958c320a5415a45258dc21b7c06a8524aa671b543669532aadb01e4ab6557b89e613e42dd557995c631641998cbeaaef0cb456655758a5e0e72ab9c6f10de632eaa5ec6f32979027604e8052a39700d48e55571875a0ebc797556fa24e0ec4795556d8af208baab5c52f072955a60d484d2aac3138cab0556799862b941998c5aaaa3449c801951f1e55553eaa7955108be11646445249a492559629783bcaac7119c22e8c8aaa471444a91556189ca16eaa95c4f12a55557e2bb83caa2830e948a0555d8c5220baaadc007001202b2aacc04b0731491e3138379248e110aaabcba508b62e6aaaac0790311554e97694deaaa3324422b8ca6aa9f32bc6458465193d55369d1954d1a4a116c674554d88ce117466d5539a33a54e401151e185064782aa5c29124c655260bc82e4aa8f192c8b9554580220e62aa1c0fb05d15506a308658aa7f15e411448f38c32180a478c8f311e21402a9ec7af0f1d4e9e1bc93a7099554ee2938560a74f4e9c999553981de0482a84c2f72a1154de20c8602aa6b51d42524817831e0ce440b8e752a3554ce25086aeaa6313bc27a85ba905f12dc9d9867b105d) (q (ReplayFast.packedGroup 6 0x553c5e68d071a4a115c68c4d0788ca117c6834c1f983e2f34aa78c37192218a466dc54528d9307e6748c45183e336c66981d308b24192785cf0b1e6a553c7f38ac715722c641a286f720d6058c9ba4fe788ca117c57f4f0b957e2bac5798af115da18a42a2845928d92d765ae8f0b1e6a553c0c7906b1752117c5cc4f0b96ce2e045e6c18f20d52d765418a911512117c7f38a82958b04c40978b5c8b77149436a86cd179a09942dd94390d561874a928ac5024e1b6415882a91dc64cacad34c4f9e162c4e17682f3189d2b1629285bb0daa1b3435586af0c3206841329517055e090c9c3949d247a1eec05d942728d2126425246df828a12922ddc52504ca2f3437086d50dbe1b342b78ac516260fa4aed85bb2a6255ec722824124de3b8a589cac50a4a16341328bcd2c1e09041fc8ee3258a56ca562c5250b1a2f3413786d905d60c1417b95252b76537c120823d2c3251c49d18ef1270e2b14aa68b13191a32ac22f8cbc9627166c25294751626063cad5cb0115de119458a554d8b361b646e9954d2406558c0c88ae6958b14941378bcd0b1a0c1417b952529be51c4175859b1e6a57fc9168ac51919537e292858d060a5494ad54ac5a0d61bdc2e2818f0ffa2c5456288150a8a5432916c6f5245a537aaddc2652b4d3bc6778962703fe07c483c47ef8daa1b34355861928720994b0f95a7009a1fbaad9c5b90db206e4b0f95a71bd60134a8755a78a62079a3f7c6e10dbe1b3436c952905ca0b9c6f582a70a621fbc12152efa0923c540f88ff2a4071bd497785c4962741ac5894bcd979a1b5436692030d56545ca6ec2b1024d480e5e682410a493bee5a4832b14f92f36292826f015e1b5436686d9179a480ca1c86ab048618742bc82652a4a3bec09382a92a6a4cac9d194dd2b6655965b38b8305de2d32a6ed04f2aae559277dc525240650e436a86cd0d561874a928265048615e477d5203979a1494137859b0ade1634901960f2b7653741fc85b507b6569c30c85011182582c46d55a78daa1b3415a95890d5a5444aeb5203979a0fa429281a1047a0994901506ba0d631faab2d0f71fea3c6c0e390dc979b149413782eb2aca2f3412181bb2b4e57741fc55b3aaae3cd2ad3c8bf1ba623525e6c3050a4a55941fc9471047a1634175826f05ee2f349c3c0f52b4d2f362cd94dd179a4ab49c395c4a9bb230c46e88d9117e537446a4bcd8b361b648278bcd2746555a5e6cbcd1bae57daad8c2912559559629286d50d9a559429391fb0d5615bc13283e90b75559629286d50d9a56c4a1c86ab048618640dd857904ca576cab28500ab631494ad5c2650ade54d41de55a7a47a4ffa5e6cbcd2c0257043888b70a06f2a1c1958b5a8a4b149481b95172c5a4b1c0db95a6aa67149c28a8560a9972f4c6e98beaa09f2d9c6e98b7ea06f486429286d50d9a40dc30e86aaa06f149481b85652b6609e482780bf017616cc2db85b92bbe0fe4a9995a109363d0c2cd95b10aca532caf095cd2b56544495655b1a28e5842ad5ce3d002256c20e3c509075600d40e3553f964a2cd41778b20a06f149481b81b7258e54fcb1695a7ab4e09e2ac5c5152a4940dea9f962d206e413e12b8278a06f54fcb1685252be209e481b8f05116622c4ad34f059e0a3fecad58ef49e0b413cad581ef1e09413e79081f120a140dea9f962d0a4a09e412295f1073e02bca3295532b5640dc7ec803300be1c848d1904f28ce0ed48095037aaa656ac1cf958b076a40daac5c39f2b1556ae0fd81f51fb1554e7fd8235211555467a68eff03e63bbaa9fd53f0a4a545c36a86cd2aa656caa9fc5252aa2095ca9f55518a4a1b5436695512aa7149c8fd86aaaaa3149417595172be255441f9839f015e0914134955328ca562ead5850f046a57aaa8bc6d50d9a545aa9fc6d50d9a15e4a9f958b2a5956ce29295f1178d56ae81794431fb1554e5928dd3166152ce84e82352051413e8178da51fb12f1e5e3907b205e07c47ab4bc7978e3bd40f98f04978f07fc82745258d9a15bc292955303525684ab4952107da1aa427184e909d614642dd82bd04ae2f1c8e8547187be0fe271dcf15209207e486b45258db21494b0795f50d9a554c0d495692a420fb4a59849b09c6139c71d810b28e255be79a8eeb0d6e08e4ab85471aaa6548429283ed09c615bc2dd825704d257c4a5993d52c1e1b542cd956f28e22b32ab7d6192c21554e29283f90b72554690c8278aa6b14bc1ef85baa96715bc28c8592a94356fcad9549d85460abc91e9262a8e34ab419282a124794c0eab8956ea5572dbc54683351661451e5b38b27066a2a0a846d06b26053f9e53e8a9128e22a3a785ccbd05e230ea780cb6f16a60bbc5d24dd7832e06445404bcd9e0252ca568c3b1074a451a41bc5490a8e3462292c6d50d9a0fcc1f4952109ce13a431095610a22146404f80bf2be2095c3568525056a54d41de86d905ce535484645258daa1b34a9086210d5a0fa4ab082572be202fc36c8511106e09a404f82450a3213ac274850307e60e7c2b786e10dbe0bac29282a1019a4ab417b811501ee062451480f5015e1b842cd86d9094a1204418844f004600b45688dd7179e3c2c5e68ef91e922f225e6cfe72c522f345e4818f25553c2eb0092a91ba62daa6ebd6191e163cbc7748f491bad3c2e0e38ffe95a352745e78f0b0dde) (ReplayFast.packedGroup 6 0x4ce405a56d58bda0c2c14556d38c3a19bab68c2fd2d9f18cc338561b8b461bd4a47964a9f07586c7c150ef880e43ba146c0cb05195b362b983ccad9713e42758596ad9306ec0db8242ad8f5a6415a56c58c024fb415a56c38a0e142c8bf56238a0e588a395c1c90e560232b60c5110b1e5afe27684e50abd5af627884e90abd5aee27984eb0abd5ae627c84eb0b1d5ade27b84e90b1d5ad627684e50ab958c60dd9630ad673b2ca4e94beaa3318cc172429385260b8291ad37302a91a4e1a0808d067a1a4c0c992349cdf020c1a783511cdd528e1ec94a2a2cb54647dd842d22c954662199518a95f0bdca5f41db88ce1bc42a482f103a652b4a57881302c2076aa89d58f0d5551f630e95129d8700a48d24e859d0a51f4761442f8a2217642c84415818a10bc2f5841483bb01ccb5984d709aa077410856b3a31237d43a584db0ec208426facdf5231147b6b2591ed18fd5ac618391fcad5f18c422556ad86a616dc37156ab8336056ab4ac1432d295aa603b83caad4f041c0cc8122ad4b0a9c19156a38a2e163ab50c2fd1001205e1778816ad3f05143468322ad3b0c1c92c569b885a3a8290dc63124355a6627584fd0c455a5e2898622ad0f0db428b9686ad2b04fc0115693860a049aa89c6fb060a19b220cc4190c6a544ab20d6410a01114e0c08452ad2305ec24c568f8d021262997c145265d5a3634286890a0159f6285967cad17094ca4e56898052073ab43c5730a015a161528d74ad07173c371568189da164a709c6011c2559f6215967cacff4adc1ba567d86ea4adcb3dc4b3096a17ac207541b896e12d4a0d446b8f9211aab3cc4b3096a0314208567781a6008a146c5ef051959d62408423083e18d49d1538380ca4742221d4e12706110ab39c7052501576e04c95daace3009c022806eacdf0d4431986e2a8a301f4a28566980a259a2b36c5570aa61402b35c6310cd546168c281eca9e30224a7856698a6e0e62b33c63908a1599627684e50ac54fde28693f6acc717f42fc86e2acc318d437185fd08a5597e29681ea8be717cc2f886e2acbb19dc34a530f83264c3a078c0f101f24b22974c19306520d7a719c09925d138c67198e310311596e2d381d310495966317862d0a01563e2c3958eacaf127494043038e0e0c0c40052d38e064b4c31686150cd54c060c99300acab43ac21590faaca704140d28633250e0bfc09282a927b559461828564ac9f0bfc8f2564d8ab651ba980d3010169591e2aa9646ac971bd49e8564987820f8ab23c55924091d962a286ef012a47dc3b291f4ac8b0edcaf856438dde4f443ef87e1102a1ffc32986c38d86171ab20c01b079958fe223804f073558f63188450ac772f4c1798beea97752ec5bc5639872a55acb1bc5330dc558d675b855ca48f117c92356338e0a134ab18c1b904c158be9298260ac5b064c84655418a865504ae756278a8a435a025c04b072d58860c9835eac3f03d40ae56178b4617143b28250ab9f1bbcae755db8b4e1f04aed8250a48f168437785430b8e1ff440187bf248d58460828120a48f1ebc923560f88ae26e2b05c5a1211958262d09324abff17dc14e55f789c613b42c855f5a4620a02af8c04700dd52ee5c88543171d4ffea5d8360813705cc0bd93ff2b0203e404d55ed8af60f1aaf5c5710b2157a61808800abcb068c1b453578de6065c8f3846726ad577e2ab8553240957769ae87c12bb71ebc3b5403980723a2a992c6f7264a0d6aaebc50f085a03149fd54c5a98a0a021dcc52b07721582ae6c51109da15c4333855eab8b08f4a2d549f8dea527aadfc5a10dd219dc2df88030f0a1ebc23d95bb82ce0f52ad9c32d14fd56bea2793ff095932765ac8a8306562d9a62acadb18aa0ccc64e559195022dd41998b5696370cb458d5579962e55e2abfc6f50dd6330aabdc5470b8555ce5c88457173555960d080f527b20552a30d4610ca549d610d9274aabb143cb1055238de255faa87c6ef2ae554262e59522a9bf18dca8753338b4e4ccaa6ac6372a114c563409314a97f18f4a6a549d8a6e52fa9f0c36d27c14dd61a59374a6df0d4c9b75249ab5e4922293c6d50d9a149ca95955d0d553376a4e94df19ca115466e4c4baa9e2c4c17682f308c2312aab0c5b90b5a09e2aaec6212c2d311eab28c4705e20bcc61b5557aaae5572aa6d0f71fea07cc8254c47988e0bb46484e3d87be38f2a95c5cb2c1d545ea8b81fd03ee3f4aa8bd02703de41ca7eac1f703fa3f52826d04d21fa07cc7fb54dfa93a118cb04549d99a2335422e8ccca8e308143ae878aa8db15dc1e35469abda40ba910c30b244150e603c831901b2051a7f0c11703113f2e1c28eca9e171be45b94d259f5e10cc2138fb49a33449c82c81f32005307e022961e982b01ec24581468a4b02f42924b7d847208dc7f04ab3982a30641958ab296bb08dc7e545bb8a1610dc96e86128a6314640e745258baa1b342cd86d90a4a09bc2dd81a904ca0fb4ab095312af654ac5ae853107e65684ab490a327aa54ec24d95e50216479409391d101ee4674acf821b04763b8c5be47ef85de2d3a298c5312b221fba5aec5250b7606a413283ed2a62558413786cd0b361b6417583f3060a0bdca9d95bb2b4255a49c3849b2bca4e8c5ae4b7d96fa3cd4ab8954f183e0cac5b1846516b5307e7f38a9096bb2d747858c1f1e6a))) (q (ReplayFast.packedGroup 6 0x1bd44e9573d8dde1bc44e5573b82720a72b9cc19d06d14db69b6864eae6f220c9e0889aae6b0bec92c571d86da0dbca2e536dae3a098c27484f704d6164a988d31126da2042b91c08710a91ec63d888548c9f193c42a82672caf022447755bfae46259a9f0c46112e125d622689748c9f193c45f539f86e225c293cc49d273d1eb604b8735a622481c9e5464f8f5a193c39a836d2d6e3d0a39ac9830c9e262c37487ad10aa5cc44b585a106d60db41b7805b12ce1cd41de853b2d7a56fc2e3870512f21fecb2b932f101622344a8893586661a6a39ad73107fd193eb98836d06de193c4bc86810922126c1ff464f8f5a260c42a973112d60dac39a805b12ce24d44bf83bd0a76193a49ac855250a1ec625089348e6b11cc4c1973112d6025c1b5927912fe4c443d88735016a063444684a127364f823d6c98310aa5cc44b58097002e003c02a806f0f5a262c93c897f27aa22340c6932d816a4bac988522b86da4c5449ac08711191eb64c1973112d6168425b836b06da0dbc374893512f24cbc4a883470cf248ac3d686c7130e189431393a312e948ae374922a926b260cb98896b0dd2168433b893524561eb249ac983130e1514adf47ad8dd20154b98896b0b4212dc1b7932d29ae1eb44ba82ff126a0d2431586c6ae6316e4b9847ad8dd20dbca6b8975096a01541b685a10f5a25fc25c83bb0c364904338966f0c4a4f2c49a87f90ffe0d249f186c72e67254433b932f12f149e60ca9278a65b1b34382973112fe25ac3d6c195012e49e21bcc379265a116c3d6573186d60db405583e2ae5f05cc130572da2c610ac8b9572b86d60dbca1f572986de535ab93c36f08c2119422b89cd29ae26fab92c5df2e395c8e1b89720a73f04ec9cf5721ac3e2262b8fc36b06da166c2d083e3133d5c761b6915a8d6702ac359571b85225462b8cc93d278226b2b8bc1ff2005587617e863306a20b941718185021a587437153b783324edaaf9d5f32e2a2e942328b8cae2b119c2308b90a7430cb49d0571388ce11846535505aa0a32f2b88c5170b255c3e35386a10dc55c3630f866eae170f64a2b570987d64fa2b83d4e715055c16299863d28215c0e17d92a683b718a40ed570183224acab7fc32d0d355bf60c8928cadf714cc3189410adf315bc2b886e29ce702642d38e72a67b143c99e56f7866a27d2ab3cb7316c60cb45d64c858df619c258dd56715a72c6c569833919092c6e1958b1aadeb03748e15021a04210b47b256f38bea108ab78c07500ee160230dc6d90d9a19c230ac6150c36140299ed33d06e95bbe813864b205552c6a589174ada31c1cb6856d582e604929c6d38d086610c47ce40a386a6028c03d81889737118c22a8b9aa8831c04a20569dad3a3eec2188fc8ad3b10cc21b9178ac9f14cc318839ca5bb137c1474611a5ba1842882d1052d3a593c15690f708663e22b4ec431086e3ee2b27cfc7086645da882c2ab05624412b08c47d0951410e1859042a20b43dc2189104a9e717b414754f19ff219247fe49fb93fe0bbc4fd50878616421c10954318a1e50c2a76c6a92d45535e0838631089d51ae10a8260a893064416754478a5a4c12a0ec60b2209489e0ca94f28b831a5491385c0a60b0414a645299a53203aa926c63d29d93ae623e86009d67068cb084eaf8a4651aa755c03303ea018274bd4f1142539fe1ec8e609cdf15ec24183cc9c970f64b3445578aae5962718c54d04fd1e8eb31842288d711ac3d14e1180ee0f741e44dfb89de139c2ae4dab890657b26bcc48502a212926aac5e30ac934d61ec83989a6317d45dbc47d08452abe28d86228e5b18ccb27469385224a1a306c32b26091536383969c868755c479a434183fe535a162c0af04fd061e1a08e11030e35e475982c51a6237ec1a7817502fa0d4c7258155029a0c2c7378aae8683061c162818302ea0a7c09241879d660b146988dfb1c9608dc1528e110616020c0c1834f030e05d40be8351055638c41608241176d0b161628dab0a9a38442878eb31c963aac396823903921d2c3b7876100e60c2c109877109be3a5c73f828f0bea11f40608422858b36ac2a68e110a1e3acc69a808306863ae42f68e4b056a0aec11c945f0e961d443b0876f0fee1e0434986910c1a1cb42f6830b2daa477c926828f06820cfc16282c70ad615b412380c902965122349d45f0ea61e6c75986931cfe15cc8df8eaf248a04746aa46939d661a4c396d4071bf51a4ea2f87531d561d443c0872d0e961dbc3b082390a9a38442f68d3501060d0c039830b2daa477c926828f058a0b1c2b5856d048e39fc06486932dde511a8dfc5110bae163a2a6d40f1d2e153475c85eb0856143c75986d10dba46fc6ec82a109de19b47258239283a4fdc1cf92b51b1946fea078e970a9a3ae4215850f1af203148df454da81e3a5c2878605055235e42a6842d237f46fc72556ef88563a5c23e8eaaa6c712f49b156ed8bf60a72b75c4e70b1d5ba612c9200adcf11241ce545f8a1a517ab3bc0252ced1b0e377878b0f1a20543ff86c30cb55b960bc8322862b1af418a551d8d0e5472b71c6e90d35069e38381a723f94c5e0f381e509da4c5ab70d2ed25995b7e0bc8154ad431c1cb5056dd8bbe1652b6dd2070f815b6609d849f02b5533e0559663299d555611380752aa95b5e17991e6a673074c04a85a3104a) (q (ReplayFast.packedGroup 6 0xc3427484f106d613fc3b18f34911b177c35496b690b70a4417182e10da65b923d8c5d90b2513fe18684e909e2216c27f888d0ec61ec4461907303ea07c446390268f63230c0ff820103f2412c3d88fd2911b0c3446188b91dfe3d340f981f71dde1ec478d485b90b6223245cc30d09d213c43b1485b861a216c17b830d1172230c27484f11fea07fc3b190f69173230c27484f103f608043b1902690b7230c007929f258e216c45c90f90f630aac15687b1131d231e882898e91730db4100915490b713a427885610ac6099c962872c90a321448ac48558b4616844d49731125121461b6836f0856452a426d1c106e920a60bd971e900b1b4c364866c8c9f1becadc430d86d60ef42f18829061a08240d5870d2d625af2186c85510520fcc1f2836b077a14ec2f1864f2e560c3417592d5024e48e407d8105100a210c0c989a10dee0d141aa836d06de09fc46388cd1172168404b862b0b8e46b440180f50cea05b443b93af09322b12402c10505d6049c176884d01ea021c441430d90520f944d0972b10aa1bdc1a2835507e60dac1de853b0bc6193cb5e827f11de251c42d885f109a168431585c7235a1ff440286750ef21e449ce948d05060c344108850928f064c49dcc7f27021e3242ac36b077a178c46c836b077a178c327882910aa0824b5e88ef128e0bb427f830506da43a4120960691df041417f92d4911b0db479f482986d60ef42f1888d06d60ef42f1882913961be4ac987e70f22479c17592ff2d7a23643ec89470c664cac8c9947d05222b4a414c36b077a14ec2f1864f105223bc1f4826f04ca269410496bd258a235449180990dee47dc3fc920f23ea1cb44a148ef86d60ef42f188ef0dee5cf448bc54d041123be414886711de0d54433836b077a178c29d96bd04fe2354b9889a50b4252542e382eb05da200c402812712861d0c3c880e101ea18cc94388a328fa0a4493f92bb190523be1b583bd0a760afc10489230b46025446a85c70ff2483c8fa91e3128520a61b583bd0bc61bd44149593111b082442ac54d2d7920a61b583bd0a764bb2408c6f52c961684a4747d1850209ec1aa82be8c9f193c1b691568f630dbc7d787ab9f7a10b48b345bf8da61aaa1eac94d2782270a104d39f0f62259c1f4885512fe16fc4c582bf122e0dbc4b585a7013208244bc919b111a06443d584c50fb61ea41ea47ab8b7e262c414817912e221544bf836b06de11544ba420990aa25ac4bf85bf13160afc48b87c129fa1eac3d489510fa21f6c408888d26d20824aee481190221ad4a24485592921ec615f827f0f6225ac1f3939f12cd20a61b6836f2d1d1ec642a87b112fe06542df898b0dfa0afc48b88290b1623bc4bc87c129fa1ea44a887db0d060b3c35586f10c3a261a477c5bf2456262a414d65710a91ec6b9285bf0f62262a2dfd143130616fc15f8917105223bc3ed87a90f8225ac1f395be905324ec348882908e6128a477c93b12fe1baca8082cf27c206544b383f510a920a649d897f2286260c37585bf111a20a41b6836f12f24cbca26813b12a21b4c364897126da0b3c94687dd0662202c47786950c0a182c4c385bf111a0afca25801d09ee08bc2ef85e304860aac335536d831616fc446933382764c8e07a8154a2871a442de9142927725c499183f112754c8e3489143ad6e25c42df888d1fdf0dbc07a916490530db41b786792e6516fe34885bf0bbe5ada2dfc5bf2e463fbc41483ef13053fbe4bf81910dd60afc48b896b059e1f6c3d487c0905316fc4bf81910dd6052434882bf122e0dac1b6836f0b46021c91188551fde1f741f4880b12ce24d44a8932f09520e8c8a145bf86da0dbc2df833312a24cbc414896b010e0fb442a482992f20afc48b94fb23fd16fe2df898307ee5c8a2dfc08710aa16fc1f6896a8b7f0afc48b808710aa168c374836d06de4c8c4bc932f12a25b8c41588290f5e1ffc99985bf07e60e8c4b3494992e20fcc49dc37112cd22fe24d971c8693168490142bf857e099415f826906da23bc13688bf258e193c1a48253203a08d484b464f89d213dc2c9434986da02f4833901d03e23d0a15fc64f26da5d0c49d826b057e48641a48949033a13ec010830101ea098c96382b32bdf5cec0aa4949ae62225445788a706025d2a49dc64f26da5d0c1a497312bde5d24441893b06060c0413589492462251c4a185a111721514a4857498c9e0bd4ba1936d06925cc4ba48895115e09ac453974b8b42377440191eb259a48c445157498c9e0bd41818263258e13ec27486232b115d1e16a81eaabdf5d1c44181a32bdd5d1eb9884a12e8b09ac1ff57438c9e5d0c9b649a186d60dbc25a84b7287e2682ba1c08706915d061b6836f12a64cbc4c95229860248c21a4d73110b60d24433826b10d6098c9639229107e022c4235229908e168427484f706da128424e859710e6218c80e823924510d261a4826b10d50d261a4854d10dd5a8642693c110bd0d261a4883f2e62216c2d088430a8a527a916c16f23f90d26b98885b096e0db41b7819d245a21341a4830310de1bc4314826b10d61684ba087db0fd219d4b50944d10a2218c33b8873294a5ce2ba0c6f109861174b95885ead430db41b786750cf65134431522da45a5a84437522d86d60dbc9e0885f2e62216c22e826b10d61684916573fa91e130ab9ed73d139a) (ReplayFast.packedGroup 6 0x256444d83d309f613a41b6836f0f5a26fc6c581a509a60824b1986e50d921bfc0c789c10922270c31189bd0672182c5ef94f68f5b256444d83d306de1eb44c18427086245a415882a9251a447a4c1c3d306de460a4acc3d32c3d24fe49f899b08b2263a49fc45f2c1d23f6218842721e523360cc88ab82aa11de0bc812487a711dc1e988ab2e561eb2455c45508ba26e23d6c9ad08c627021e9c47709825ca41e989cb135a5c9c4c843d38a9a0824320847709820f4c3d680f5054a4a1c45584551132357c80a48abae52233449f82ed1ba51eb62a682092e5211dc1b787ad135a349430e89c324da0ce4196889b12b2217e0cc92e08f5b5a4c182854d0412190423b84c108aa0eec936866f1abe18748fa4613877619ba050c0a107c511de309885f11561eb44eb847711fa1aa489184e909e2263c22f89b90a9a082419a88f9060a162c2b0866e91fb05241b6836f137612ac19989a08f5b1eb442f48ab87a6109c218843311560ac485f48ab86da0dbc7d3485fae5626b47f7972b135a0fcc1f8885f1306021c44d46138c265cac4df461393ae0f4c007929e87a70dbc47e861313ae0f4c45589b308b227344c986a91a4a11dc6af80f51145264e1b6836f2d6e12b4251855b289a0c1492048ab87a6184c4c943d391fa117422a89d70c2613a427b836f2156163c88283d31155441647e847708ba184c6af50ab91fa177c4eb43d3a3360f4a806d00d1399264e4c98994958b0ce448b49cb88b611544c74993ae4e26ca42bc6f50b422b12309c85711fa450c309485791fa184c1f988bf222a442443191050d52275a309c8fd25f6215c85584e909ee0dac1b689cb13ae022c2c786a90a1e1a4445f899303921d443fb9105131e117c1d08613227544161b6836f080e10c48a850aba156215e1fb885708ae2172855d0ab22094bee47e9115810e1eb2855d3d51122115c44c48fdae5623f2562c7ed23d6512247ec9ad158a26fc47e889b13060fc47f7c3711321260e9ea8fee91fb2b144df89ad11fa0a0c4c1899108ca27049469114958b26b447e828308c62704855889b251a118c56289c0a51b153410483391386187418282b4a15726b423189c111fa0a0c07a8305056523f6b9588fd2156226c94689c3222a4bec1818209065a42dc4ac52fb935a13ec274836f1382188cb0a8463132226fc1f896b722d944564d6836d06de4452946d28d135944562139114a51b03d49ea89bf08c627041b7861d1a4940569469014a567273c22a89baa16f06648b350ab91fa1eb41b6836f08ee42ac959845508b2128c4e689cf265e153485b895ca56742ac47e87ad08ee47d6455928d137626e40cc91f4a16f0cb410450ab91fa1eb485590b6a51b11744d950b786da23f43d688ab262a0f4c22a89c5080e0db41b790b7086610c47d382a9217d48ae2ef914e87a70dac4dc89b3135e116c4c7854d0412065c37c83d30ab60ef41fa83e700aa0b3c42e92fb133d0f4e104819708b6263c4db92230fb61ea43e7922b133e4c4c1e9522b8412065c4db92230fc21cc41b5973107d2246c42e85a3012a4d84a4848ab9146115444c47ada4564f5444c845708b2224445583f307e20f942a6883f114e225410486f70f5948ae91589bb08ae450c4ce522ba456116422f9143131d48ae27d84e906de48ac45589b90c4603d4692522b88ee0db41b7922b095615349978209065a221a915c47724f2067c8a189930cee47d420384750a9a1f3c218820910461bb434a51f58a9a0824196895722cf03d49704fefad6e3fba4c9c9af08ae264a8a1c3f1220b5adc4ebc36b06da0dbc8a7843d227123f647e89d708b2117c4c7910511fa275c22c9122a2130fcc42e510591fa275c855c45d201b11644d949d791fa5cac4eb89bf08c626b24ebd6151322260e1f9808710bd23f6b95900d130627044d690ab122e0ce419a89c311fa1874043830510be19bc1f991669307403423b922904120ce44c18209066a0ce44eb910511f226ec30e866f22860e7c884916789d213c46b85143931e448e1f99109810e2172882c339065605241b6836f220a259499784aaa20b18742138431217f0db41b7915093af26e422b899b07e6021c437498393ae0abc1508305130610c44dc49d786de0c144eb89b91a4a1aa48b250ab86de42aa806d72b06de40346af9015215710cc213843121563e4c1549122a02b26e44d9854d24da08226afc14906da0dbc80a89b90a9a08241958d5f12ad40560a4836d06de11544e6854d04120cac6af895ca01b05241b6836f135a27044df854d04122b1419589591abf4cbc2524ac58a9a082437c8433158a26f4098c1312e012b160c8836d06de4cbc4ac812f2565272e1b5836d06de403421e901488f708e49bc447786d60db41b79109087a44521e9c47b08ee1afc21e83d293434cbc4ab498b831e04c40a749878cee1bb434c498386d60dbc85f843d21691dfe3bf92de92ff228c042886682ff05fc371480f8bbe0a023bac50b0bda0a343ba880f1abd25e631982e292eb04e418f485190a225c6963836d0482455a4b5d10d0746449a20bc4b50966105a4b3c26d25892146428839f061a02f44a8c30d002e003c03749498bbe163a477c36d22b1231e1388208911b5adc8ab485190a20db480b485186da4de48a9885106da22348ab48b98776158227fc0bd061b))))) (q (q (q (ReplayFast.packedGroup 6 0xd1e341929483db18a4177865681430dbc1b683d32295008626280a1136e1bbc01089bb003a255c1e981ed02924da4b9084a113660d1c48d82bf04aa065cb8f95c0868f0524b9084a113660f4c91784c283db028401089bb06de0db400e8957265e22640f689b3094a06448ad89b709d25714901882924a907b601089bb0dfe226405089b7003a255c34184c509d207b435786ad2b8a495495695b102de05ec151893d2e3e0da410482ef179907b601089bb0dfe028400e89570d060f4c27484f703da218c35541ed804226ec1e9836d0d52455a050c3d3134223e426280a1004226ec00e895707a6022c44c813926fe12844d988c902670bcc38840a192160822010c36d07a61a44010820907aa455a010c01d12ae008442a84c50dce02841e9813303da2172099c34507d6267c1b7836d265e26bc33b84b304da246c2d387e910464ea419b827311f10286348888c804300744ab84c50d220dbc1b6932f135e0f4c4d984a32e42357c3ed87cf23fd007605081330042007442a84c50dce226493c89af096619e41a393210f9e1e1441187ed2dfe4ea415f82090662246c47c85a304e226da00ec1330042226426280a10dce00741e989b30e3e0824b9084a3217e1b24af4471fadfe4a24263444187a60db434a916110560f548f584c704110f5627484f7137a165a099c0a1098a182c27d84e9003a188c1e988ee81f719e40cb93a0814300741b5836f02664f044e184c5137602844e387bd139e03ec44640a1803a0084457836b06de04cc9e089c3096a110426283d5068e0f4c93c80a1139e26ac37884c30fb61f9c3f487910b4e24b415f96d711c104ce00e8021115e04cc4e79279138e13144dd894d07aa0f4c9d987d30f7e20ba099c01d098a26ec09989c70f7a1c7a099c4c50de212c4099801d004222bc22083d5068e0f4c05089ab09861f6c3f485a7125a0afc1948850826700744a68021115e110426283d5068e0f4c0999279139e12c437880a11356130c3ed87e70fd21e442d387931259028600e8021115e0db41b7944d0daa0f4c050887303db02244284133803a253401088af1376131409989cf138e07b437786f313aa0afc1f5892d29fa26aa0f6c1ed125a1f0c2d385a313560fac4ea47c3896611041ea834707a61fb43e1882f90de1c7eb9589c283db0f541a39731057e26ac17781ed0f0e0d740c9887304da20bc4ea41ed8f9e4eca099c01d138e04cc259894d004222bc22084c507aa0d1c26086f10e3e1f6c3f3877d0fd20c5c0f687910f270afc177879283db005c278892d03da0924251905a8e3f1bc47a9444186da0dbc33a867b289a271a1afc32b06bd03ee1f883711339007627f801d06de466c45f84c507a603ec451883f0de2065426587e70f22486410496d710ed03ee90c82090656007445f84c507a6021c43394b505e6210a00ec01d00430f4c0458850803b211c33d84b30e3e0d1c2628021003a0afc9ea898310fe53f444a83eb07ca229c44886ef0a86168c8d6402191321284b90401d8e3e4f5426286f3108e1c7c25c830907a6008400e814713060694b95889b080e209c3e987d70f7e1e444378441110603ec1a8818907a60c3442880b925d220fa463c36d06de45342168fa890ab13141b5836f10a920be2d0882e908f211c7f748639342164a423c71f135a24041fb88dc8e3f13141e98fef0e3e27143788847120209cc431819509961f9c3c888c72dae2342423c84711bb0224431484784ea0824194926c8e3f3fbc46e8905041209d446e84c51fde241415f820912161ef413881330cf64b1c48e86f10e3e211a48ed2c5003a0c2427b822f12465cac48e492384160224421898f03a640d411c8b5c921709c447c827501122172482c4c507a6131c3f38791120a5b5c464490587a613143de89a107a61c4495882ef0652545246ecfef11ba0fbc4d294fd1245237627d84e909ee13c443389ad01122412437c40729d5215631386292e3113fe1e984fe898b0f4c27f893f125221bc4dc89cd07a6065426287e10ffe1cc43ed87a90f8226a442a82090df213249f289d307ce266c02d88dc90ab21bc04484f709d213ec278890b137227340ca827113a62154901493f9372273415f86f92e6226a4437808909ee13a427d84f112160f4c0ca84c50fc21ffc9e5893ea17f0db41b78499289e12427a9c3d3098526e67f789b907e20dc44cd4f379e6e0e8c7a950ab87a60c3280ac2f326ad40362a482f12b053fbe1e984e909ee0db442882310b26455a050c36b06da02826afc6f125450f561b5836f0c4e0f525efc19524ed2b169a0927e93af0a4415949cb8b4e4e9a4e0c2ef26ad25c61e989712a99248e1368922937f1ebc3c295bb261522361e9836d111926f6138858e935b0f4c4d0c23110a1264e19992b8931f0dac1b796a087ab18a41ea498386d60dbc31386292e6d256618f832102de1b248fe493f84ce274a3d6d58d0fb90f4eb9583d3127e59cc4c187ad12b2273a3d6c98307a624fcb3989b30f5a0dbcb8e89c5080e10c430e916892b30f4c49f9673130626cc4ac88a306de2b14213911e927f1eb41e9893f131e4a148a1498f930640343d649838f5a115422e89b90f5a11544ac88990f5a115426083d313062b142a682090656263c37d89570c3a1a0c356498fa5661eb24c1c7ad08aa130480a47ad935a) (ReplayFast.packedGroup 6 0x25bc446c5a11799218e1768862910f5b2434d488383020982430c1932c151a6e43e869b27aa1cd639a8087011221e239ac845011620f234dc69b10d20224483469b8e6a219c0de81bb0112216443885a10dd2377440187fb0f0a202c430883d12ea213c198869a90c31ba48ff833b0d362184278884e8e6b219c42288f5121a025c374873490ff0cb4b10487d89f2219c00d83cb04da099427c84eb0b2606dc27981bb07e602f42b0915710fa230445883af28c921f60db81b9178d21ee13383fc90cf02ac2dc96308c1b177c13e430386061834424c4eb09f25162181c303036e06ec306909311c50c0e30688e30606245419483371226219c4954697836e06ec416460d8c1a06dc0dd8697125620b62c582428d2f0c0c48a882d10fa063c0de81bb06721a5c48983210cea4d12416c87b12261a5e3068303122a09cc42481930c1a0c0c48a96c90b1624ac1968679268918360de81b70c1a20b434b887c905b20b443389130c1a0c0c48a89250dee06f40db818f06560aec15a80e105d60d761ae878f0e864aea356c6810d5920b64958303122a20b443e8339031e18340de81b710fe53443c7874305760384441891309e2262c48f488386064aec48a487f8c1a06f40db8e58905b18340de81b70d2f03d415d460d86062454306892b0d2e0ce4196887d10f6244a34bc9250c1a24ac3028303122a1bdc43f887d10f6244c33c8697105a1e44a4681bd036e0bac439487f8c1a24ac3028303122a220c48f887f130d220e1818915124a183449586050dee13c44898679158921fe416879124fd21ee0de81bb12e9183643f887d124a21ec1818915037a06ec9568913116a220c306878d0ffe49b449083f32af6246243fc87f11070c0c13f487f924a21ec0db81b909e606ec12188b50d525aac05e961923f648e243dc6050606245437b81bd036e06ec9568913065621f430e892701ea0acc17582f7122222d431485450caa20743c891e7124212840ae4877837a13ac27990ad215e17642af4303837a06e4181970312210c0e2a681a306020c0c45a487381ea0aca181c92706060bc443589252d76589a435c70b23f90c0e180886b122606f40db82b5243224ac199887d06065a62437c5e30abd0c5618a82cc90d706f40dd831f02de0c84364830123f913c60a284f090cf06f40dd92ac90c724bc306888090bb16cc13048558de64c02428c6d30d9648b4191443988724f4a423c6f12959210e0079564907f16e4aaf430d8b420c32417c1f903fe3f4a414c25304f1208e9548dca8aa3148c28481f30aa11fb631785388fa3031497247ab9f5e34943d5471f88ae455a27fc4a522b513ee00786870d1659b227bc191031e063452144f1837a06ec346832689d306dc0dd82770927177c12143d38932124c34084ac86df003c0c080a5015204a4b3b812486d72e345438b6b29ce2e4a186c6f729250afe288858e81433bf41d29054801f0f4c0078850803b142c1ba400f8462003c2de87d0802f0c1cb9c400f857e003c27f886a801f005c00784f103d60c34057836b21560afc1dd83d310a208c4050801d12e20db6183828086d702bc38f430d91b20afe1e9836d0bbe455a007c01d0c660f4c00b800f05fe1cb415f836b061a59344b3806e857f0afc962436b87a60d54855836b13322144118947686d7007417f836b01420f4c27484f1073e1584abe42098c5621ba050c3d313420dbc05087d109ee08241cf82eb003a005c00784fb11aa0bb44a1872d020a4b14136806f24d625fa27dc3d3002e003c1fb84fa86df4b1c27b82eb003a0f4c41187ed06de22cc17688e70c3a18cc15e954b01ea23ac960887a86df208c96384f705d6007419a832906de0bb443b861d2b110dbe41192c71052208c341836f06da4cbc26087d1258e0bac00e87030c3a1ab4a1282bc9053007449888870c3a1cb407a82d0904713dc0cb82eb003a0f4c411882911c20bb4945894d06520414b8d8964905313dc0cb83d3066e4a2a411c4f705d600741e988b3121e0bb447392b1020a5c6c19688ea8fa313fc3e847ed89ee0f4c95847d38b465b6cae444f7922e0072104c20909ee1c7c1f88fee8e3f0f4c4a844fb80de0c3227bc209003a005c00784f700de230c4ca8917003a0f4c17582ed12724a1c082829124d6254c960889089ef13ec00e855b05d60f4c27484f706da2144337823122ae454c354859689f70f4c4288231061a13ec1e98851046209ea27dc2bf06aa51da104c71f09f60bac00e88c31272068417682090f871c1c8fe44fb85d6007427484f10c6613ec38283f307ee158433844fb89f6007431982eb07a613a4278871f132a4a1c3968197258a0a444a9826d0ac23214945832d13391c7e1e9806d061913ee175801d034e0822262c17123f9110604b8e648873468426443d5880e10e21b9c63305cd02861e9885080431684ae7401d8142008400e84c509f613a41b6836f06e6188c1ea84a3265e42fc4ae89650cea1bc4305844086e73fbc010837306da0dbc915836d0856177c8b043d586da0dbc8a6842b22b90dce010801d06da0dbc38f914d118e0dcc15482b1217240641ea91188f271bc4261471f8d520db41b7914f00421aa41b6842d1f5600841b986a9003a0db415482b1223a42ec80e83d584721dc2050c0a11fde0fc40108371003a5d04203972b1321)) (q (ReplayFast.packedGroup 6 0x3f3c11a90348d3706dc0dc869a904b06dc0dd882504851a6e05e961888f31104181824508f21a6c438c27f10c706dc0dd84928d3709cc34d47d789d613cc1f98d7088f311e42208303048a09dc1fb827888f311e42208303048a1f5c476890d116223a448186ed065a4bfc3c3920f09ae09dc4318e3310e1218e907830310c622769ae887187de23d2431c1bd03720c0c0e988e5120612c412493e30c4a041417448538c4a550a3ebc441036e13ac27c81bb04861f5c412c303048a177c13f47d784e6163a33ac1bd03720d6c97f82eb10c6234a2d2d20d0fba4eaa278c3030372074c39688e489af0c0c122827888f311e40dd890d036e090c23c81bd03760c7c09c88ad121a13ac27c858f04e6021c4384479801e11040de81bb063e04e446488d511662364429830309e2074c09683210cea0c2427e84eb09f213ccb208303113a06f40dc81bb121e238c81c904100e6477c26b85a50ee21cac23c88250eda1f5a487c7610e96505c471c1b703723f42429c441037623240db833911da090c27584f90b1e021c139885291b324cc19c888091ab22f419c88749193110418188d51192074c46c48d5837a06ec18f8139064219d4459893311aa220246cc1bd03760c7c09c83210cea22f443a88d5831e4d12464c1b920b613c40de81bb063e04e425548c5831e4d0a17ec1b709d606e427981bb206a3f7c0f981ef21220bf484248b3837a06e40dd8321063e1b4ca7148a7837a06e4b81486f92ea22b242cc5d921252046b6590928d3706dc27584f90376163c12144418a9a243a17ec2fd0abd0c0e0db84eb09f206ec181869b0882204442c897d04d6098c48188d908821a6c42c897d2bca1a6c2208859060225f2433c54d0abd216634d84410606219c136886501122162433c8110d360c0c4338441134606f40dc89c90b42234c99282eb10c70bb4953894090b3204434d830310ce11044d1890304ca21940c982672c162722408c4410d360c0c433885912b620444be83291206099413383fe90230c0c13488d488830c0c220809f04ca58c4134881110b2218c292888690c7218c19483370a4a258a431c8e9065a14944864811860611041348265102249b4476481190220c0c220826504da06dc27584f90376164ca5948119022110418181b9017a09941368867037a06dc275801b09f213cc431839f0796164c4538bc71e0a157c8fd8641203a45840f88431246617b48224863836e13ac0dc84f30ac25862408c3030882027cb18859b04d2099413688d7116222f442c819711760ca4846444190de1104408854d122120462208841032a2324462928b11791106464886f10c61534220853b0bc64ac4464830310ce214c4b4881113011106464886f10c615340db81b911663b8c17594b510a60654181886712d2238c4c086f52c96168422087e1105e4be2459c8c910de218c2a6830310ce06dc0dc80552a2e52d44298969032a110447186f5130122560fa8fd290c721bc2a6830310b221bc46488950df2564c3f3879110c616f445991e690c706f40db81b923ce1f641758979128a0acc07a8862912b0c0c43788c910ce214c4b48195112a260437a85a125e922561818859037a06dc13385e311da221c30e82b505760474485486f91920c0c43381b7037206ec46a886f112a2444489885312d226140ca86f1244e1f843ff891504ce23b4b148440922b4bc44c0491391aa2254488886f119206dc0dc81970df2132c3f387912a2e479a488c30310b21a6c43388bd11760ffc19482671161225643788d5119206f40dc8895117a236ca5a82eb05de4a9c45b486f89d613cc437489591aa23241818867036e06e44888ee305d652d44298969130a1bc491387e10ffe4bc44c082671129244646a88c90d360c0c43381b703720154a8b94b510a625a44c2819511c6543c22048c58606219c13588c9118a210446b85a1032a5702485c1b7037206ec485490f837a06dc48748c991aa2322487c30124325b1a485d6291df1241617b88f9837a06e495348b3837a06dc0dc82eb05da0acc953894504ce03d445948c98606232434d8867037206ec1ff85af04ce098445988eb82f605cc99148c98d360c0c433926d1192065446a8969012e23ac2008981120a23e402a932c920b5aec1da890112e611544b74901820e58f247cd26d11aa22f4477c1b703725862475d26d11aa238a473c3051309238e0dd830304ce23b4470c5df036e424a46ec54d2d75235618188670d365d12464c30324da214c13588c9108a06dc27584f90376235446cc59121252356936921910a523460db81bb212523261318302918f025c98048c391420cac4ad48c190a6213c195883c917f414488181f31ff522d6ade92f7291922ce42c88af11da222c197894e915f22bc43c832b11d122be19483351109229e0db81bb28c9228e04b88549137064c63f4899a7022062443c8ed13120cc44a7487d920e2604194895e90b306f40dd831f064205ec36a96308d370c0c43e869b04ce221c42c8840912b0224476488790b202244584859802a00341f8806f036e06e42ef85e3178d1a6e34d826310fa219c0de84eb09f206e40dd88870b1e4ab49ea8859112a20f4452888b10ea064c2d0906b05d60bcc17688a912f2220244ac08710d2214c42785a106564c9a42cc859010e224a448c9b5112e) (q (ReplayFast.packedGroup 6 0x13a2105c303037a06ec21792ad109e257c45d88a7125e1d942a68960835710bc0b682490e0257a20b6c303048a05b40d5844104fd06ae220820b048e06f40dd842f255a222c43188ae82db082c12381bd037610bc956816d04ea09cc457888a82db06ac12384eb09e60b0c0b6820b035606f40dd842f255a1f5c457420b835605b410587d70416218c1818247114a168c41e81ab0a7613ac279824d0587219c445424d832656da105c24710f206ac0db84eb09f206ec3d890928357091c10581ab036e06e405e961910e906ae0d588630e6906ae123883d04160c0c45285a3035658b444541ab8416091c0b681b703720d3491881ab10ea0934b0c420b82da082c12383f3112e0dc4447420b837a06ec21792ad048e0c0c12284410416222a123c16d037a06ec21792ad060606e404382c9109e0b0c43482fd048e0d3491881ab049a2104477937b0a9a212c43681d30a8a410c81d424786060b2412382c390c60b0a17ec3030592091446e827e85930b24161827304de0c0c17e88bd09e2235a17ec2c9058609bc21781bd03764ab445d832b11790b26161816d085e1f5c17e849b058605b40dd81b70fae090c139826f085e06f4956801b2bf61a6c17e82c907da2554195896885fb06dc0dc80bd1de10b260b681a9085e12e418181bd036e1aa415a82bb05d604541f982f7017622440c4808303a60dc449b42c382da0b0c04582c907ee135a164c27505920fb447a42c9837a06ec21792ad11d20c0c27584f90b26092c162d4fd11fd0b0e043808b10890936217816d09720c0c1228015003606ec006806f250a0f9408b849b015a57ec0c4424b8dfe4d3a124c303048f091413f420b90e222ba0b6c44102da082c4be824913022094306830282db0924123816d041609340de81bb085e4ab4181834b118612c441286f904962214452830f0b46159c312862928fa22a2125c303065618344af424990c6082a123c20b048e092c124827112660bdc47c89328497091c220897c8493082c123816d037a06ec21792ad0882092c12488c084970c0c12282c4848f19d40dd842f02da06f4956832b120a24ba0b6c20b05fa0c5c0b6824724da24ca123c88104de021c425416d84160c5c41281bd037610bc9568303036e06e40b6926d129e09bc138884f12be22ec99c81d3235607fc7e7416d84160c5c41284b1049a10bc181834b037a06dc0dc81bb10a640fc18882470b46169c12582c906aa4bfc3c7816d058641244168303048a06e44d3830511ae09fcb5d89d107d241742a48996859310bc43192191301091e0de81b910a640fc126831306220c0c1058317104a12c41a58865048e09443b582c902da1bc435a82c304e2239c82442c98ed61da40b682c90d8d091e1058317104a10bc1818095048e162c124920310d10926137824890cb49b418b4859a5fe4844128485384160c5c429926d10dd214e18181d304de21d40438840904b065c0ca8191111609bc41e46b58df21bc437a89810a9a274218bc20b114210bc18181b70376090c2c589c9010e168c432826f264e25f217ec20b0606229c17e897d11420c5c4328273139213c62d19326862f0bf404388a085fb229c105842f060609140db81bb05fa20b413f42fd914e082c139926d04930c0c445898103221832123d6c90417082c12381bd037610bc95688af243223b2123c20b120621e40c881bd037610bc95688e9025e093417e81bd037610bc95688e9036e3fb4189830303723f3c1238249062e239427888a711d913c62588303069606f40dc86f925fe1e3c3c3816d10a61fa218bc31706050bf6105890310f2064417e84f10d6a09d427584f90372164c82f46b5860623b497f8787241e38cc47a83ef09ad13c618186b5037a06e492688fb09e2229c26b44f184ea23b445881ef03e613c4484845d2ba10bf610582fc8d6b239418bc1d311610bf6422808710f1082e1268303041606f40dd842f255a022c442424d88820c0c17e824d111625f40c888630c1a2602126c2fd037610bc0db882d049a0c5c1958875114a0c0c2d188a1032e41ac1768675920a220218bc2fd049a0c0c0db81b9037640d47ef926d1142234c097818f03de07cc1ac87870f1a1df43ff8863062e272435a91f685fb0bf40de81bb085e4ab4181824511da240c13b8279115e1be433a8787241e2272306c5a32405093617e81bd037610bc95688e912b606f40dd842f255a221441281bd037610bc956894f060609cc4af88bb0b460644911949f1ba61f6c0fb824c85fb06f40dd842f255a08c417e8441129e22bc0dd8303037a10bc9568231048a22ec306827885fb022c17e460d837606dc7ef81b9206a07cc42c909085fb183421788a105fa0ca445642fd8606221c1188245037206ec81a827910ea074c17e8880910f08c40de81bb085e4ab41818275111622bc97f8787241e4d74443460d885e183404588ada432222a449c1b70376204611c8fe88c1b08c40de81bb085e4ab41818245036e0d54457860d212511e61228276885f11e42178231036e06ec408488787de224a437c30303a622f2217c42f08f208c422081bd03760cdc19d888712ea222a217c479088206f40dd8989085e0ca419a886f12c510be23c8303046206dc27c81bb11be22b40e9894b1166258c1058fdf03e642442179092915b11e40db81b90376) (ReplayFast.packedGroup 6 0x22d62ec9256916713b498d48b1887a4752457c50d2b8522b62f585ed1b5252046c948a98a86151c548485190a22bd2453ce5727e2381a452c2f3288922862f192a0913b2c0442ccaff08ba2c122d3c45f1a09026604c85a710b1225e22e8d1c912713d427385929123118c951488f8b7212fc1a994ce8b6b1b6436685b50b62222e43f866c910f0bcc2a288b4861f383c1874851aaee2b62262c2f510a2552417286c9098922162ee9682910301e408f8fe090ff187c30b84188c23143c215861090fb51d414e48798c6219b243bc055024d21d6220812290e714442c84871809e3892437c5590aaa1062436c07d0afe08aa434c19925060552433c3eb07da0a02432c0a90045218e17b938890a704ec24f937e909f0664b6f484ba4a6099ca1347478e8e0dfa424c09d0045207634086aa8edb1db440e48458b4226fa420c455256120f629688b88c2b14bcb1b400f801e1852416c00f2b1d20ae00795a88aaf003c2ab4825801e59da40fc00f2a251fe6007968c8faf003cb4a47b1801e48d23b5c00f26e5026e007809a8ed3003cb234765801e577a3b1c00f25a51cd6007965881e3003c0784729801e4cd2363c00f2bcd1ad600796048d37003cacf4697801e54e233ac00f1bd516a60078e448b33003c9ec40ed801e03b22b3c00f24951406007938e89fb003c2d444f9801e47ba278c00f103d13a6007921e8257003c09544d7801e481223cc00f233d1106007919c885f003c2cc4023801e008a20cc00f0a010d5e2d086e90cee26fc4158694869712746c543158f161e1c3bc877d06290c5e2f693f6862713ac2798762862308d481e430f810636d40fb8d9485d3156c164c63128dd05fe0be817e858f1bb443f42c58c524032161c7072c390a6e27784188527065c8f6428d812e4c3a09ac4fd0269093e17c971a849b14ccb7342498a1e588a123c2fb1d65083608193828417009c0e7410982120a4a0eac6f92afd071e007824506064b220d6cc4b19b906ae22d89ca82db07fca8f41638dce534a09ac637053502360ff81c6803f04d4ac0401b8de6543200ac433253100360dd800d048e238400f400d811a22c400f801b07de091c00a81b7037200342f183e700de5862046c42f0d2e007a00dc01f085e06dc0dd882d085e05b427c801b07964c541058303058a23d200fc4410356082c0b6842f06060d2c0de81b9049a0b0c98a801f117a235c45b88cf0b461bdc92682c9096619ec465824911b5007e217816d03560b0c98a824d049e02bc105824702920c0c27e81bd003e06e40dd81ad206a40fc106808d0e521dbc0b1924d084a0a3482b416383560b1c0d6824d08820c0c49989450dee585c0b182e8835b06ac1618247036e3ffc18181d502da06ac0dd842f05864c54126824f088202bc1058247029213f40de801f035a06e40f781f3061e493416484252d7621dc890909101960834a1b430f860624cc4a285a311690b260dc872c858f110426b424d84160c0c163820d049e06ac057824702da05240db81b9049a074c7e7850f0e5509362208247060622f446b85a3049a4c92163c4410356082c123816d085e0c0c1a581bd037206ec81a907f1be6074c16382c1117a235ca4682c30b461bdc3c393150fd219ec467424f88820c0c122823104f10926313856684170c0c122824f0592092413e8249049e082a124c42f02da0924164824f08f20c0a164c1bd037610bc956824f109e091c18181b70486162c4af85a32c5a082c4a7424f860606f40dd842f255a093c4af82c9129e0c3c4ad83ed0fa62552187c1bd037610bc95682c9129e091c93642c9837a06ec21792ad049e091c27584f904de23a42c988d0849f06f40dd842f255a091c1fb827512b649b44a74247849e0c4427c84eb061e16f42c981bd037610bc95688e902da091c0cd830309fa13cc164849f11ee23fca7e88f507d20dc44784311861e16f412784eb09f2164c11b8892861f0c3c18888d7048e05b40de81bb085e4ab400d84f907de09d41e5931511760c0c194896929fa25da188c30f049e091c0b681bd037610bc9568303003613e4474890707de23d41e5931529fa233a187c24f02da091c0cd842f09fa007c27c80bd10920b2424f8423062212841874311849e05b40de81bb085e4ab40db84f310fa241c4da9739121647ec5be430f801e06dc27e84f309d613e4217816d048e066c12788490592127cb20901d017a06e413a85e304723b8c476890305fb0bac6e942c982b646448ad424f848e09bc13982c9049e02f41748981049a0bf46e989c885fb10bc0b681b703720bf2174c16d017a10bc0db826f060606e42d1824d05d20bf625087d71de10ba6835920312f90b0e007842f02da13f427584f909e64644b20849f2d55093e181824704de09cc12789810b460b241268163037a06e416186f526ea24cc92681050e5a0ba44b989850c4a117466d42c3848e09bc0b682c3085d093e181819705fa168c12742fd82da091c139842f27aa2722127c35702c60b240b6842f037606f4956830326ea4f540b183032b921fe4907824f06ae065c0b2834b037a06e44ad8941061e041417486250acd0b260b68247085e09cc137830311ae22f42d1824d20d6065c9ea88d285874f544be424d85d605b40de81b710e5091e0d5824702da10bc0d582498dfa57a2123c303048a)))) (q (q (ReplayFast.packedGroup 6 0x358e285850f2065357e2198fc28dc714b4371469781ee1a5a6a3c6d90d9a19b2699d6f523a52746295966682bf0d3c212815f13a1342636e818308a1336e3698cda99eb1cd43344cdb8b0218da655c68d29810b5e16b8424989700e41ce4c3d90ae4982411c03907350d76411835c9737240c0f241578336055a477c8ef22b5205e314881696fb18dc2124b5d89de49825aad55716ce2e14b838b7e958b1bec33949e585ee4caa4eac4bd03d523d647a84372539274e2b889d18d0e10624e7d3630c7210624e6c3ad074240424e5c3890a7101866b1806093930f9c96149c7a78e52c24e2c7f92a6d270e7e283b11dbd26fe42b89bd8a0249824ddc615073126e64dc8edd074a3e824dcc3b107463b6231bc63b0c6e106224bc7d7092d26de11684f5053926d62bd84249367409c1d1900e935f3bbc1d89026824305cc0c08921024126b600684d7130526ae46a82b693533c541d290d0925b013c49649a79e2a0ebc86949a580ea02b24cac995134a44d43269126934b192c328912a93470e841d6910e934345141d883a31e75267e1d190e2933b1c0c43f899b8e6a19aa4ccc08b011227924cbc08515b1265686d90d70c92434a4c8c9830da632124c7c07b28ad262e8d9915692fb14d4ba3497992fa25e24c4c4af0b21241e79889072265261e0e880830b760b6c4738418930b0f4c25249838c3a260637d86aa92ff1b4c364866a92df25fc4b78ad892ff0cdc19a8af492fb0cdcb7b497993c60cec5244977a7ae0cd419b8a9292eb0a5c01148338b7a20ca4b9c199234d12be39a84ae92e31a8c2f9496f8676324a4b4d00707623ba24b3c11f022e06224b2d5310b51258ea37866f0a2e1cd24b0c76b0311257e068802292bb11048ee495b80f6062224ac7d70929255e9d1893692ab01fc0114953a7ba509a4a8c42f089911a63e48468929f1b74368866c929b01ec03b86669297404c11a9094928b174ca9d448d891a05fa4a1d47106c125063fc8496927f0c74117493d8d02051a27dc34f09f6109249cc933031124dea838bef17d211745f54933828224c609e8022925f55e45668467179d24b6224938a92573cac1d2910c925301ec1e6492786524ac2492c351020a0622491d4750c01248607780f7038d247e0d0809f03111a261df86892d220f8a48ec2f724d5131614884c492371f5c0c443b98bae14441dc49198dfe126c2694917ac2604a248ac44508fe120421280391c79244e5aa82f3187924460d281070249243e2b3890d838e0982485c25310d924261ec92c2920f436415891370c960a9485785ed076248cc218912892070134024818891ff0eec2f180bd298923ee95388f9a97e108247bc02728051f8e21b91db0fc6007247acfb11f8523c603c8188833b067497048ef87960f242bd849489e313c415f48ed8a2213c4af548e98c6219c2438c3b708a100e601c88708c2b00e430a488180722202442c0391109028e01c80a291cf00e4b7c47a380721e8a472c039276d238e01c970e91c300e4aaa48d580725bb245dc0392d5922de01c95d2915b00e4b3048a7807258d242bc0392cc517ce01c85f28fef00e4b1c46e38072461236dc03925e51b3e01c95cc8ce700e4b37466780724712308c0391c0117ee01c8eb68bd300e433945bb807217ea280c039277913a601c850089c300e49b744dd80724d7a25fc03924bd12f601c926e897700e48cc44b98072199a257c03909d110fe01c91ba82bf00e40af443d807246d2066c0390199109601c86e2831300e40c4435d91762e420d7c18f06560d720acc19902b204920bbc2f308c61c42059c7350cd900f601c8871073100e601c839f007900e601c88d5007a0eec745850702ee3a6c78180b282ef00e4a448d7d290e520475e88cf1c2900e601c81af074205da0c2c5e32ca105de46a83bb097212f40bb8cdc807302cc0d783a109ba10f4212818500723a2c21f9481095e370432488ac895f06bc1d0847b1cae06bc07287990fee141c32488a6887f3a2c0d780e50f321f243ce87550742137421e84250072141c7548da90c92578c2dd8de50bd211c4b7e929880733a2ca43803911c636a2212ce8b035e137421f843d074202cc21980e50f3a1e643cb873d0fee1c54212948700720ab49738e2e884b02cc2198e8b0d9e1b6c33484251d52520471080c301cd10962198507097212bc25f86492bc622dc2f485e7084a34cc67a8d1510ae4a62212c433097a12eca408425018203a40a688a6835f184446a84e11d160eb40d7818511c623846cf48e383e650c2470ce8b035e0eb4283818506ea1e5c38a92e71c521e643fb80b3055a39e46e2829f1c15184625f88d5077612e4a4244dd82ee13741d084b9097a184466e44dd9d1602cc28384dd074210cc072929b1a8e1e5246fc1d32bb523761798caa830b10cc05941779d0a061425c81770db612eca3e8305094e03d4092472b829a08e4395403d807a235246dc4ef09ce158246cc45b1a1118461dd88d48bd717ac30848ad915a578a46bc74d0e2a20ca46ace85097212eca12949691a7094c12148d189ce157a0d9c1f10365233e285943c91970bccad24723a79a1c8c46048c9884e0ebc99e48c3884e4cf2460c03303e2018245ec0190459104e1d4841291772e6c5d248b1a59e07aa209c43d1162378420948b98a5a158245bc4dd28a9) (q (ReplayFast.packedGroup 6 0x4ff421d83f507ee21021a1c34303f607d47e743439dd207bc77e40998bc61c0c4ab827504da09cc0a083f5017a3b741fb83ef0bbe17541a18099195619ca1a1c92f06853b7676e8f09200e07ec7974f0983fa08047744edda1ae3fcc0ff8f149b33300c79781f520b9300e10081f71df930066008ff31f9e07dc8034c019dba07f40f7905c92af09d4136827302823f841f783f507ee02f405f85e31b32041409182ab2c32527416a8957224e5c5c7954bff9dae3dac0f88f5e97f72fec5ff8c0b08b230025ffcf3b08aa300a5fdcbff1e122fea7f1c0f701de008a7f0c27504da09cc0a083ef07ea0fdc05e85e31fc124bea4e892e9fc30bfc6ccd3030131350e0418d4303e2366204ccbd317622eec5f5809917c93f7e9088e32926f482449b4fd7834209cc0a083f7166211742338b2d164e01b49044fd188c22caa7d8c273028209b47d88b1e9f870fdc5984fb183a238cc1f78b289f5f3f5c5f082ed17813ea67fa90f703fe3c6a642c1fb03de3bfa420cbd317d62fa44208be68ec71d8c3178c849ea707440f384bd810612f279dc4631e1311745fc4ef997ce2ffc2338bfa9ddb38a40914edda09207cc86b4ed9a00a3cb40ff912c9d7b08d47844eb7846e3f92759c17900fe11e20adc231268e056a754c291063d221615d84210f5517767f98235210916262c485830bba176439a899b0d3a221274dd08f046a4012745c5170c4516667f5823704723f8a0adcd99046a37c2034c7d712510196006806500d216643d8815b023a044c8c686709d0b57bc15d4e799e3a43f40ff8ff68fcb50d43f24e7585222792732d2092aad395e2f986228283177c0a04e45989a0bb465748ad915a599c20c46398c7214e24e5c639139502660e980989c7b003400786aa9c5f2a4453e82ef150138a60278e25820e0e72188c3111fb138860038011270a073a70ac35d2965383e0bc82d31c1d33864b7813919c1383e0d08b9a9c17566c7764811a12608dc4084e0789c613bc3114e01886250c26f5c42f08f237ca6f1c487094d2b5e2208023019a0492565cdeb15ae2b2c1988ae89bc344a411c9028934f479c73a8846835b2d9c9588b7e8283178c0a089a7035934ee5b3871116fd32ae17c897f054e4a1a4d3c7030c660be433841ad82820c140d685e3017a0504a6e866e85af0804a3441ad85ae178c05e826d035a050438183f707ea52cc1828671248218c4700890796f62de422a8b7e85af02fc2f180bd04da0fbc8d981ad02821c0c1fb83f504620c143388d3b0c622dfc5bd915708aa2de20d6c14107ea0fbc05e85e30e060c1433892410dba18c43fb89a082830fd41f7826d0bc609d40a081ad046202fc05e82d7134e46bc11882ab00520a940e784e32a5e1b4ca1d832119c2241a4d3d1af28020aac014885b039e138c70342d785ae044431e89a12cd20b9c14f924c85af08c465589a0835b050405f85e50baa09d42f180bd07ee0fd41f782d7035a0aac14f82ad134d356689b8f9b119e42ba655c395072e138c6ac49a7846248f409187bb270e0c7c73089a1159a4e3466e8c8925623342497d05f1e6207e489941ad846202fc05e81ac87a7436411b908a835b06dc0938129241200a40c18e610d36073c47083d309c6139c07a863f084a1a040d687131e6a311a0d6d55719ba24bc0d689a696ab00241e548e1878e378c1e443d3854a0c8465595ec85af08c40a080bf017602f413683f707de46cca0083d3053e0aac970923d0646498c34682d687a708c4a0091b3069e049c91c9209054a033407a92632a3a49841e982d78952456a0a0c0bd07de0fd41fb826d0176178c13a85d50bca02fc0a082d728ca52cc470966912963b2c1d48cdc91c32f1ca57955685af0d441188de105d60b5c4708925063a10943fb82d516a9381e272937c91c30d44088863d03120c7421242d786a208a4470857d05ad378691c89249a7b409c1008eee828302fc2ea82750bc602f413683f707ea0fbc0a08de11a7a0d3c7038bc72cd2079c29a8b9b134217a409c896f212534f67038d3d001a2f1c01581e5002221d269ec23101ea424c69e8acc9c0f0bac69e904e9bc3383caa994b3035a555a69ed465076251a20a0c0bf0bca175413a85e3017602f413683f707ea0fbc70382eb046205041a78d3d1bc22d565e38e1482830bac1188e0b16aa13b41158011028207940c491a7178e398470ac9a1209d2d561188e0b05d6079c5e38e15063a1a0c01e91a713424e1c5aa4e1585d61094a52904f134224b498189170d5625da705c22909da15f470584249c0f0fbc1fa826d017a02ec2f182750bca02fc7034e0f817e02f49044e07846246cc7038de1069e383c276861504560c7400891a7072d383e10683989a773b8c1878e011a760c745cd4e0b8452238427a81070c7d381e4d08e069c033b8c1878e009c0f311c8744e01897a079a6f9c5290c7d2b5e194833715ad37ae19a833b065e317a6f0c229044e13b4aa24ce199c2324c1988c529bbb1bf43554ce1866e0ca46354ccb8be616ec15d45ff8bfe0ad2610cc6918423384a7e8cca9b9718dc1724dc58c6e4caa6e0c1812da936a68db8122814f05cc0c080a702520494012806e8dc7068c1a691e324721b8a6cfc5810831364e03c822c8d171a2c343886e9afb14442c94d718bf647ea696c6ef0cb51b9e37886e71a59) (ReplayFast.packedGroup 6 0x5584aba487d89ce21f285fc5731451336e3eb84988edb1b6466d455789ea1db206ac0d50aad42e60328fef0b2942b63d187f9084942ae2d58538a1271b743688670939b367c84549b3939a26ca848c7052d9d423e23f915aa07b12f498d4ef99df240f2845cb27296e2cd432e913ca10b4104abe507f964e2fbc2a28beca0bb14249ad9188a0ab15dc1e3448d891a1c82463c6f7118d19ae37d866a97e3003c25349b58e022fc22bbc5771369107e23e841e8aa315442849358a08719cc4ea4e7386a218cc4734d3789c634da456c5950df639cc33445c98b9222b2820c3ad0742438281fcfe1057d3be62a48ef9198140f677c8b709c3b38748be503b8d7e4d124cdc6fb133540e639a864ea06b3f846be484190822f4a6f3c3d91bce4fa2684cd0904e92df61a88b7ca0335a7ca2850138e0a0ffa808c14d1f6d403e2929594a01b161c31b8fef8a4a238a7f5d2610f553fa62b78d7c8ef70c643bd829c9bbb08646ee4fe58c764c6a7f0c4ed09ca15827efc87f1a8d3f5e7dc843722ed04e609c876c9fa31b4c3648668879f0f3ca134fc3a8a25a7ca1343cfad3e0f3a468c4ef11a13ec65ad8b6b065a2e4a629c33918a53e9e00696870d660ffa567cacf160e0cb456e4f3b82ea0552454c8a9163215245474f2fa1a20e8c86b4ef98a8e150c5b94e738a2e1a8c47385929c67138cb404ddd83c210624b2c4f52dd5247621984271f4d1b8e98e86e28fa310b43e8436f82e60dba415c3f12e11077611a81dc8f6300343d846e78b962592278c57109e107b637981ec8d0f003441542998d0e0a62344c6ef0dcd16c62d88688849b041448e404f809e09326e5c00d083112f60e884bc9b3f02f44174d5f8dde4bc2367c0db2ce915be2b786ce8eaf07e43ab46b5801a1ad25eccc1117c122464488bd889fb003427e48a5914a30e41788ca6910301d44404cab85ee4792635c4311abd11e6172952908f131966e581b905c130de3ca8374980f13b4601c01124012f1693284988e5354a439447ef97221fbc5b5494f895e003c4a7488b80d206222abc0d903110a6614c83208aa7154c38185571115169e2d38d1497872a0c5c2833916cd2ed657382f115792ec60778124957f041c9d186dd1159273e55f89ce975f300c8964b65831e561ca5e862716a12afeac8833906562d924e7ca932b662a024abc297063d06be5778ce5191a319437981ae923f449c8018f2b011a443246cc6b1103a1292421d7131922118c6444141828248fa3dcc85106721eb61958c6a89fb13f46cf41d396ce305c0e98c368ecb1d946ee476d80f208ba3b3d71516f2118c5c14763898233743acc46108ce2362390c5010f4517a655f8339186d0fde37c8e7287eb1bac3d682ce87ab2fbc5e982ef177509d64e7842484e74c54603426da60a0684481891f2401093e37e86ae83572fac3888bd282831b4c4e7413380f60f2204cc5f5057501960a0827304da09d404c8065164a0fdc0d083f5020a2cdc0d58a7906562c8c341829129ca04cc12782f7254e05142768583166a3f5ca778fb126362cbc6ee8b2d0ece46bc30287b901c20f5459541ab801a06aa1fbc14104e601947e1827300ca050404c8275164a0fd459b8b21001a2f0c53c832b16460d3c34183f7166a13ee17786f923ce1e3c8f5872087ef0c142c4898287eb068419c832d14f2459c591406587ee01920edc18f06c106ae0828843123901960a0806504e609d40d58be117ba09b45d781a107ea2f4c0ed8bb9017a041417b812887df0ccc5e241ab84e60504032827517ba0fbc0a08273001a09d40d58be30ec614942ec8caa835709cc0a08275001a0fd45e980991e5e2a6c0c8870304da2ebc3758333178a17a42e981ab09f517a63758273028209d400683f517a63cbc54d8191060a1c0c1368baf0ce206ae3188bd90356255a1f7c27304ea05040328bdd07ea2f4c2308bd682670a44a96406587ea3be40998065013209d413981410a4a0fbc3ac8beb29422a9c60585e9031e0bcc37985490c4a4ffa3accef900ca09d41398141017a1c44175875887df0fd477c806503420504139800d04ea09b41f780f5108646bc7d78bb10e222ed46058bbf17ea15240e9801b0eda38ca77cc06504e605041fa892f9df224bc5f58465181524be230846317dd04ce032809904e6050479d8fd1125e05041398099026630427e8c065034202640a08273001a09d442180f5235e3ebc3888c0d065a4b845e54f3b80ca02641398141178624bc608846707ea2102608caab067230425e8c32b17a12f0e00681a1108603d4427812280cb178c00680650ec70c143b14bb197d62ec45dd8be523ce074c7ef40658e0602640a0827307ea01944208f3b1fa20bac17686710c662f0a7e8c711125d3cee0a08273013224bc381845b112218c4182867080cb019478440b781ea21a2032c1a1016e0192797c8431e1303d4b494cab8eca37740c3843e980b1a0c6ee4bf18d0210925eac71118151d8e3b1899092af0fbc5ea492fa9ea3032448caa306723012417d551105e41cc0f8902690832fc419c8a9c8e4322445954099813209cc0a083f716620fd45938fd1028209d4139809925622c9204cc5e3017a02644ab814104e609d439087598eb23eba390c27312ae02f413a826d028202bc78a90d703f20ec4824949d21a200d402e87212352))) (q (ReplayFast.packedGroup 6 0x159416b83e9190a46cc71d426984d2068c36691fc84d309a48f181a30252040cb2f85e30b22049c4e4920b1d8614ec16b826106ba52cc5988b1f1666168ca4f80f514f109a60d185e32416164416b8bf904d221b471dc35d22ad2fe62f181a3024e482c2c88ec30a760b5c1ae8de116622cd44fb8b332c864864595860b166d27ee1ae8de0939305cc957492793f6282a448cde123ea1d9c78045898716014a16bc9271392466c09392391c7609dc852866f0c3649041588ee304a602dc16b8edd064a2b342c48281041a09b482186fb2bed162676e800d0b122b2c5fc42d79c7609dc8528127124e19bc1588ee304a63ea4920861b1392466c91c82d7050208348e882a92086041c19386fb1dba2b2c56694a108b6224216bce3b04ee429409389270cde0ac4771825303a2490430d89c924721c0ca3786730c620aa419382d7215a2fe6a3786311f523b74a50846108b62fe2852ce3b233648e494690a4a15b2f4c5f58bbb17d20bb49e787d8a14b249c71d89c9215a029e0538065126e069a053c2770502029c85250ada336272471d8277001a48e412a825722ce019410691d10342041c69981270d2e01f49dd50a58ba6098271dc54d124d34ce295882298d31bd409849379a8e144ca9d49279a6627240939239126e09dc71d8253214a0ac4152802901ea0c7c29881cf215a4cac8e9943b261a249c49787131e6a58ea493cacb2606265466e8c691922249c67250ada14a049c01481cf126e27248568faf125e1c4a856c127214a24dc71d80290a6209dc1298d33139248ac71283d2a14b48e48cd89371c76429485680651c6609b2856c937101e42966998fa9139224bc49b82771c76094c69982d69c7734cc4e48127247248b477182a501ea4a9c4978e251c7646444b792631599389662388a508c211945898cbc9907464485249379a66272409381a323c604a44358c83243e53242718e252d1224da712c3692bed24de7d482d7126d320e90581a31a6627240939239245a3b8c49b82a501ea486466e876323fa55c4ad586c9065e0cec1918c829a6735544e4c12723d24a24699866f05623b8c17482812a16083483b42e985d22722699ce251a6608348e8810520ed34ce8f48e252512049c14085df1a660a948e24d33a3d209dc712929d03c24a24140825b233617940dc812713924714699863d238642b4154851ca53b38949449197077938969448ee3077a049c01481cf09c638948f4929d0501389610691d107d2389294ec12725123b8c8f48277124200a429882a5254e03d41de82b1245a0e7c03285d504c2508c94e8faf24ed4a76852808b0112458432689f2a51b14b41369166a5134a242969239233609b48f49166a5170ed40295289a3d2049c76192890ab60a0413b809f0ab2493478252898bc6049c7618c851e0947a62a681a30252040c905812725124a2c01480f5243214c40e784e323d212b48ad528b8346478c094810320ee3b8a944c1a3024e3b0c094810323c6597c2f18f050b235afc28883690b214a0e5988711164949e62dc86b3015658ba93bd1031e4207e4828526f8bf61062935c8952c0d497ea5f83951cc214cc173524da8b65484130524b811602244ec523585c6013c1704f4fa2ea3d3c83a8089288548ae91590f8a45b3bfcafc50738d9a243277fd22d20e63bfa913c5b9244d47168e289c8a45b07dc0fa8f4ca0e708040fa9072a45745d41008f4ea35f427411b91289f533ea469ecd3d03fa46ba913c0ab04c118eea5f8181242e18ec1734c07a6a61062114ca4d010a2bba113c253243e09dc2628229180e089a4e4c9c907790b5e16b9552a23f0ef41f3839c8447088c88f521f84a64c5a908c4250c2a18fa903c63705c5467e8cf827a834f475438381a723fa5cbc13d5205aa5e496a8fdc507220547de0a69298a37710c42198f8c8af315e42be843e91f323e4a0650a5a37642928fad0d904723fea8f7c17b04c13f7611b8fdca3db035414e464f8c9e477637d861d0b7d475614091d504ed441ea3a93b5094942969e390a5220d475605d8260a38b0ef48e9919688d31e643248468a37710c488350a5a46617b485251b5a796481c6e851af83f63d328d6d2c307793216b5f8d7c912b321444a51ab8b46527a7fed0531ff90b5e16b9464a343240c98c519f834e09da8ced1c3232e112c2268535299141260f890489e2f0ebc1d08f16a3370d341a98276a3335acc0f2949d03ce043cb335191875e0eb478f518d8b4657028bbc70722ed46162958560912b225477751778e060a028b3c5e3050145762f1866ea29f235414e84e72b2945361f987b987e20a020e9c7b903a5448e4e78b1b2246151413c51459602328c1958c72a1c331fc1b0950f1a5509e68708c5d0666331213bc27700ca09e27d3c5df1a6e3e9c13f5143a8a2443a89ed1572366090a7e8c61d1fa2260a720cc910a8a323a63cd3c517492b3e63c8acf1c8232a2443ccc719aa2de46698c890b42221a89dcb8506722a0a895ccd11ba6322243ed6cd10fa502a66bcc8919ae0ce45755123939e2c6c2a295a498f331e456748078a1207cc2918806a23f071c42e5119971a312461588df19e544563eb8132a21f13b4939885c9563168c2d08ab0a21b035427c510996d649b45c6510588663d7a879c54524cd4386ad28ae6a1b71a8c34e8b7ca1a3) (q (ReplayFast.packedGroup 6 0x48c413b84fb05020de42ca88930dfe134c35089d5249a138c31f90b886f3029c91884fb050227240d292390b2206248a6927107da0de227dc0a70bbe48e42c881a513920624918914d24e20fac1bcce6106f2249409384fb1342311a27dd1f5054a0ac464190f886f3029c8a68d5485d359a492f42d7a462203a136d30d10b5029e16b827705d247440808105034208341bc80a70b22272409384fb04da139c28c80f7056a4b2c886426d85d201940538591139248e4926859309da09b227dc2e923a20414106806506f2029c2c889c90d461a7428b89d52499050613a81410cfa1a0493d4379814e0ba4032859485d30b5c174828086d318dc193c1e123c90ba62ef80a685af029c435813183460da42ca40a7816e029c193861b06f213ec093866f05520834158924105d2164416b9239064604c48ea90430df6273c4088b3114f24cc45924131a472049c05383270cde0de4154924106464744083937124a6126409886fb094a1aba098c379014e0c9c27d92392482049c33791d1020e4dc4154832324a6126417482d701c2273c2d28b3114f22cbc0ea81308b4b0de427d82d72472049c05383270cde0aa49208323139e4744083937124a6126417482b11bc216945468b6f174e23145ce45a5a3a2041c09380e1172a11549368b6a89f715341934379864e0ba45cb432785d2029c16b832706f213ec140956123a206848ea8105232e0fa473285a522cd13ee19382e9014e0b5c91c81a323fa0da4364832509f639942d28b3514f22c9c59b8b230cba0ccc89345a585ae321227dc3272472068c8fe86c9064a0da4905837905ae049c07083e909f627dc5988a79166e2c8c0ca85a5132513ee1ae91ae86f30c9c17480a705ae049c3728281041a47440d081070e7e0de47328c8521150de60828379102213ea39fd2c321a24752372c2e905ae049c07092390346478c90591fd06d204a437286c9064a1cfc64280a705ae049c1bc8e148e7f2cc459a8b33165229e45908b37164612c42d081910c521cfc4c948919c520ef2193c00d05d216444e482d7024e48e419389c10502558410691d103420fa408281071c7622424e0c327001a0ba4053859113920b5c09392390346482c8fe81290d9a040c4e08e651c76378459a8b270cba45d271dc029039e1a5c271807d10460f8a4e0d20b064e029c16b83bd07b238ea193c2e9014e0b5c19389c1050220a413b91d1034209140838e611cca3d3c84549c185d2029c16b81270346482c0948e651cc2422c6f082b10052073c79a8713138e2e0a193c2e9014e0b5c093832705024744082810706f227ec27d432785d2029c16b81270346482c0948379064e2cc459a8b33165229e459685a103221174ae043798052073c1de84e31c510c9e90582d713f50ba605b80a705ae049c91c89c106f219bc92082e905620aa4193854d102229e45928b2716460cac981437986f2270403282d7215a3216af991ae9383029c0939239138219bc154866f28de18c49b892410646494c24c84fe93830de4435827704a6091403282d7024e270495394bf2aae0a946f090ac93830b5c4e080a705ae57cc7a74bf9925a0f8a1bcc3e700ca029c2c882d7024e3214337861b24821c0ca3782b10ce618c484782e906f21fdc5fc42e9814e51bc318862f0c3600344e482e9223e0984003801104ee068c363508f990a029ca3786310c5e019484781990252040c88f83faa11f321403283fb024e029c337946f0c624dc431792412472447c8d98011093219bca37863126e212944774c85824e03d405389c905ae049c43582770b5e3214130908f054a4714af99669235e459e79a8b26a11f321416b8065102242b2642c86b04ee091405382d7024e094c642908f054a4a9caf98f4f1381423e642886b04ee094c16b8891297e497caab8de1296e44fa448c891138132162f2886b04ee16bc053859105ae049c91c91b3077a03bc71d8c85211d42b64fb808714f113ee5988b35164a29e427d8b20a11f109491f908f0f4532162228985930a456a4e0cb31166a2c9459089c1164d21ae0d1886a8693451c0d64269820e3b2cb3381ea814f029c2f182690a222e5ca85820d2cbe2724926919e814f0d242f18269024e3b0c29d859113920b5c91c8c85215a542c10691d10342597c08383e9126e34cc05382610e0e20045fc8b31166629e48d58b1ea15b2724140827b034616e4094944704c1321664291d1020e178c29d82d7215a2cc45968b3316522cac37a85a108aa5cfa856c12706923b0c4084bf9a966241ca5994650752252a5e2c1bb04421a5a1a4d2390b2232140d08bf9069234cc2f18269126e083409389c903762f141f1807d0d2d2f162f1834907f12e565cc8a8918d22e521a4c12701ea09a42c885550ab248e409382d70bc62fe464283e90a9a09dc12b8579100a46cc0dd8bc5069212bc8528b308693375c8d981bb178a12bc8528b3306922ca2852c97722392f1627a8bc509fd15e60dd857910fd32162f18269172f1534140445b88b62e5c22b8b8c88b7116c2308b8a97f3178c083920b23a20a022c8c175030604a21bccb3116422cb44fb8b2706f22ca2134c1271d8614ec4e482d70bc62344b5d826904ee0a0410691d1020a041cb2f859104c216a470a8b31166a2c945908b2d032e0bbc95245918bc609a414091d1020e) (ReplayFast.packedGroup 6 0x222e44580bd08052f1691391970d65222e00683b7017a0c0413f811700d6047c033835307fe222c359492392465032445c57307ba222a5ddc5732302028c41f4bb58c2a106244bcd0b112e345a04cc6010132108a18dc07d063608ba5d7ca73010e2c5251aca35065627ca568c2911cea1b4c190493d83ce12f434181d10106079c0f28b9b097a0044009893c932f2b4479e48bd8afa0c6c45e88d491fb1fe424c48a5932e38ba3f7c8a50fdd23be47788fd12dd2e56540808713fd2b1e0428997976a0bcc1768ac692df285c0438aa68453265c93682288353177c0d443fb80ca0fea26ec2770baa098210ec4dd043a25ba599c51505792cbe1df84a49647135c35540538882014a589c63723c929b65b38b83169a2e14541881716f123c603a88f094d70484130496f89ba301a1cbc395072e13b4a16484192de21024ccc9991d2d29761ee8188932f265c51c4a13ad3e128a1c8c10f072117fe2ff8540939b3b6c21b8f50872302a41c8499d94221c4450b4975804602941e0807e92e70604759493780ee0622483c5bb0be60ada47ed2b111b923be044808b13de4ac44f148dd9536021c50847f7a4aa51d409944ff8da614e2197c32f190d0cc619d833115a909e693a8975064106b693a8321052e0c94011817902f6014a0d4c279035a178c032800d013e099c1389199293a13fc46e81a91e6a311c08291932472049c07794d5025249840d288ef1a7a07341528dc507f616c425287f71e9523be5b38b7f256244eca728c9c8fef08048b741a991ba178c0d6809f04ce13fc138827903a2020c91c89c90fee06a246ed0f90bc606b404f8267293a421427f919904f207440419239139233743fbc1a5124a2e6a27fc7030c3649043398f5284f306b42f1809f077a099ca4e4225a32243dc1d88f1a835b178c032809f04e2089438190930cde49043388631024e0ac477181ad07e20fac3fb82791e6a049c91c80f509fd23160438a8889ff1c0c2f186710c5e4904006809f2e1a26747e89391139e55c213cc8c5140106b62f1866f0e0619c4318812726e248e43179241212609e446e81ad1e6a1fdc1ec88230932066427f41ad835a3f4407a8bc291bb178c33781270562027c1f3913c918b021c07a8a8284f3116c9b883bd07ce447c0088039033223bc7e884ac844b027c13885e3044a0fc413c9271247227240d283eb124a04a46238e611e6a553c1bc87ef07ef1194ab94379914a0bb41798457189909e687c919124ee2e0c5bc927108b22dea112c09f04e2178c03288c5024e02dc1128eff07ee0fec13c92a711ba3cd4152837891bb0f648ab4379816e0de213cc06504e209e21fbc8c50bc6089477f809f04e202dc093806507ce09e495382a5227909e67178087124d089604f82710b22272491c826703520ef41f38377044a0d748d394bf03163c043f7846316e62d141fb8b88844b027c138812704ce06a405b92391dc608ec46e82a5254e0c7c112827891bb049c77182b1016e48e404f92bf039a0a9439f831f095a19f45d748c5813e09c42f1806521f248e44e4859124ee0d744b98867112a2a340438a06912b374c2318b7290cf2dac6e98b8c90af073428e473f801a135c94a471f91fa5952372c8570839069e52e81a714d6116453946979c4a57ca22dc45b120d19f6567957908c6029a10ec21d0831150615a8d9d05790de644a92a716fe2d9c54182912c0506a6af98e252d6633743b1954f03520bcc22b8d1484f306a45898cbd05e611646514225844a117422a926724da329a112c225161a32bc6ea8c7a844b0bcc2318c9e8353237469141a788c6115453640a7ab4a09e204fc0a706f2027c38282250e7d027e2a0867d0aca0de40d380a7233648c4afa82770352027c9389239024e04a449285310b2a1bfc43395691cc21a8430888c48a6300a429845418bbe0de638f854106f2069c053919b24e248e409389c9034a24943728281126e1c14337861b24820fb415886110d2e475249bc6e5139248e405381a5124a069c49b89c19f5e54fa49bc5410dca0a0405381a5025249c438f8379034e0fb4730908520fe440a462cee3139a2c9c59a845f16591d5e2a38c0e8e3f029c1f995f50a83029c1bc83f10e12069c8cd92712472049c4e481a5124a0fac2ea923104ee150433792410562184413086979dc646cc34b8b268a83029c0d3837907e206944e49239124a04a41f592711cc248c42a08c470d6e3cd22a0c0a7034e0de41f881a5139248e4492812907d649c4730923104ee091403285bd1e4242145938bef14262f4c5dd8be90de6064c88183610a821d5c9e74379814e069c8cd867d0dca178c14081a9017649c491c8127124a08346998ec32cbe53341bc4697965a1c7c59543799e0a2c9a0d3c1a7014e0de438286970e7f19bc91885df050255a435485948d2f029c0d382258a221764918828107e63f842c941a7834e0de433781272126029c0d28705212248e492086110252040c338862f1392186c00686e504ee098434b822510fd069e33e8379014e178c46d8937139248e40d289250252040cb2f8591024e033476196730a9a467c0d3828107da3c148d9873f178a0a7415a473f8a9a10fc34f8f0921491b9691880a68cfb029c918914c8b4b022c04489e889f711fc2124379a472164405381a513920624081892524e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ce4178a6c80770dc401d4141990232f41958b14807708f495686a70b0e163407780f501c2159400682410a0606bc638849b07fa51ec132852518420b3422c803b0282322c5bd8aed18c60cacb0c403b8106181c01d843103663592166c1870f460b32281cdd3108620bc5b344fb806e0f5c22844a18576248c3d5409b895a513c0a9809a87c307440418fef11c6096c13f43d783a2020c17b919707ae133c2508d3703d6079c024890304ca096c85f83e089431334267919703a2020c2c386a1094224f4308826504b6096451483e187c60ff21ebc1d10106100c13281e71c1e14d41eb409b813606221ebc40307f202fc6fb8fef289d0e261228df4870f10c42139150859b452c215915884930ffc0cdc38707c20f644aa403784925b04124803708a221f411e8241059a34dc4b283bd001a0e2c1c480f500560aec3d587b10ed6180420d819f0336221a1c4d215233a370ca4e825929720aec8c7806324f5092601b845110fa09049ea86a10d4e092492b852911764e1c13f4249877a0924166c0f5110909261c2938707fd00de11e8241006e0aec3d582f7124500de228887d047a090411880372d820e7c00683bd12ca34dc25584ad099e0fcc1f2827f04924994961839d242e0044130883f0ace140c01d81c90ea61c9464988c11e923cfa124c353071603dc08a89211235018e8cb82d5233a07a427d403785420384228887d047a0904118858d0b0e1a84353803700c6234492b92651ad217ea031c6a70d420a841cf800d077a06c417b80f701de045408d806307e6246413f9483121a23cc2b34063894a018c5dd841f2e1609fc6b4883083f310c42138ea480c734f401d80af0492072403189751b3d018e3a9872506ba018c79f41b1a32e07a45be403788a21a9c35085870b1a003401b92572a4a14ac6844037801a161c22886a70b1a301c1cf887d048208c417583bd06ee0e241c2882d0bce2714252947b07e609fc122835311c6166c0f480370077405c218901e806f07e41248c9323121d3438a87530e4a1d2c3b791a311823d046ef8e170a46000401d80370a9e06c437786290b8a1ff440187790e861ebc16683d7051e2da495d8a8499274194218906883f320bc649843103f1324e124897588623d140d99068910f128c1ff839112e9026e04d80f104fd21666548d1b19ee21845334451ac3e11423c0d303110d1146228887d001a08f41208781054200ac0d282f710ea134c0918019230e1bfc34d829d09ce502a3c0c4511b16216443e823d048208c419081a509a61bfc5678780910f0fb41f9888686430c8418f86c9190f05bc2694c85990e2a1a638c3ed178b489c13f4af7921a09fa3e9cadd16061f4c57b49d199a6322457585a3179923d676c933d200921662288d8b10b122569e18baa90b308f41208859112a0a8447a8291110a0be444c925d1d95225642c8451047a0694b3984d30d920c8444a88999c5e448c8b7843122f92256b3996c08f5b1eb46494859a50a11423b3cbc504fd1d0644c8d2c8b934c3479a44518b920c0443e823d048208c417582f7060a587c3c084510542248c9f5923d0e822b3c4e88325112a1b4c91f889710b20ce43b34741ac3e003411e858d0b0e49548dc9267228a543c44a845d0ee2340c57f8c9f18e21d04a244771820e113c3a8c6cb19091146118824110fa17243c0961f060a0c0411e82eb08a22b3c4e883090bfa0c84369923f0ea2374c3b3cca708ba327a3a8d02522c64304287877088a3090415d823110fa17243c0961f060a0c04006823d05d61a442c68587255a499c8a2875108ba114457f8c9f065631c2228c115060a0bdc17584510ece4a4c92b8c7b9de2219a3b3c3052ca23bc43b349d199462c0419c8d16912b1c447db814d15b91e068928f2d200a0ebc9bc45c9ac3e08f471d8e2f0602090411885c90bfa55e417582f7060a248c33e80a722e6182c3a845c9860221f411e824104621a442c6858713a238ec2fe8e2f001a0bac17b83051c4a248c08a875108aa118c44a85c918f62c341958cae8ea3426481291730e224304a2f830b0ea21e0419f49d18b0e163411e8e3b0bfa38bc180887d001a0904b0082f7060a389408a85c924ca13bc4688ef1232e079c1de8265080517262288ef113a222d2228c1d1232e020c22886cb0b9117f6a3a86010bf938eeb968431084e45a2717d125086244c22fec321063e17f4a6c4e2585ee23d415d4e158a8a170a6eac00d05320c7c2b391ee9b3b328c8a28d132c1233ca487c299052e243a69ec27f178a0ffa685d22707fd321636986d904e923d6150892311e9320e96781e4982b169c66e488b81b630520fccef7206207e47ed487d90fa222c08f8c830d521a8c2694c8390fa0c14733487d823a222c11e824119060aec05e922905ee047c8e3827f06a60ff40558bc501aa5b3448c887c9907047c08e888b00aa08f4120823105d60e7c035806700da1ec417b92290576248c3d583e5190a2464a3d88c726f2320c7ff4c87810e2812641d3791905231e56e8b0313d2231c57b4c85911648a4036811d047a0bdc12082bb12461eac13f811f00d6019c3d8839f022e08c469b92731776321456793791ffd32160068e8704f212ac36484d28dcb1074a9886e4990705347b04c4d8ade0afa603c6d30db21b7413a49298ae624a22d3c7590b4d) (ReplayFast.packedGroup 6 0x17ae1208037057a08fc2f588df006e0ad41488899110617aa44cd6c1095a226456790d491bf17ac11f8037056a0a44118839f11065b04256889910a22b3c80281fd11bd0da62c3858d06d220b22f5c27f18a608fc01b82310bd62594b6084ad0a8208542fe90ed21ea3fdca1090fc8bd70d4c629823f006e0ad41cf800d0d22161c2c68b7d047a248c2f58771034e021c44e4c5384fe1fbc11f803716fa259425685411c7608542fe4b7d86a60ad406892cb047a248c71d86a7220e2354463c5b907fd21860ca94fe8493003412483bc8bd73fd487d85eb21d521661de83e50739184688090f50c9243f211fc8c7006e18440068859057a073411f940b1881216600686111a6e2594b60803718a61b4462a806b00ce03bc011918716fa49ec2558e3b07ca2b3c4ca886110b2329c9848c7698ab06941f2889098a74a041f286112d820694120803712ca34dc00682bd1b2203dc07784ab1122019c5bec7d70cce071c13f4891912204a2518d40b0d35184630888c7806e48c2308c58d006e4a1437f858709360f941e386a1001a08f41208c41056a03dc07796c50d364b5402a806704f209fc1a98b7d11aa166c518871f118e021c3084a318fde22945188c53010e268a629c087124e313617982f114493106948812700d61a6a5bec1050c6e2df412d82e6910700dc2c68587001a18dc11e8241052a20b413f856703c2220c1734a37ab46565c51b832b13e930e609b807e910f465c3598886986b06940914c27834a1eea51ac25f03c9268e51a8a4692d7268c4b54c21aada0f8a5e6d47507992eee669854519a92e4e3618c7e96d3444c1d28f32914f1a743518d70885f1a7435188a681f303e4217809a81e303c44ba405380a6008a315c6bf2405110e315844295db021c53d4ac9883a1eaa559c6ef0b892ac65488a6d810e282a52fc2a12d3d297626688e70b1d083e185820e94630e1c88b49d1986a31041958ac8938b259469b85172d0e56541f143d78d3a1a8c30c83d692834994a4184ef128125d60bd817302a921866788a5f19422184687485197262e345b59349150d1eb6a3a91d907991d062a18740861321443d68c5306120ccc4284955991e33ac19c8af0927b16842d18c5515620ce4613491b86ee3742479d0072006192480548dfa6f2401a457c3e52359221ea4e81e52b4e01241f1487d83ca496c967472b8e5626e200fc01f1d091a2634486eb0dea34ba432c0a510c920c647395350849143628681c927ea22ba3c0c0d511a9169e36685388a531a6c0914457829a3d9a01bc305006d1146968947a8643169c3b181b388ca115c69140378a520e7c2b280370fa6145c151887d047a0abc0ae84512606362c19081b328262b3c891918322dd114601b82af0a5221f41758301073e159416693030fa6057428b8605047a1144311870f1cae48ec2cd80a70cfa550458d4451873e159416687d30a2e00342c3869d0c321a8c228882d017e02ec292861504ea3cd42d389bd230514a601b87810a511f4e3548e668367003411e86a90d3a1864351882d2ad212f40d947819cce18e635492848a5300dc157887d05d618e41808e670aca145c00682410b0e1a7430c86a308a220b405f8525097a436c2948cdd105e34ea31cc0371cce0abc43e800d0d3a1864351882d27d617ec30a83bc8a53145c00686a90c321a8c228900f07f205744168265127a0e3c31c4451801a08f434e86190d4600ec1ebc4bd10590b360c383af075a356a14ccaf308b22bb20e9ca2914b906b69ea83fe833f3d24213843120de07c481141518a22461204dc15302a2062201bc301006d018e29488e2806f1144031803704fe08f41fe83d7244d00de031965104ca018c01b845110fa08f4175809b270e12aca3a8acf2606274460e409b84ca018c01b845110fa003411e824105d616342c386a10d4e14940e98cf507ae4e1c16683ed09361e0400682eb035a026c1a7829904ea484204dc19f15661f4c0c7832b013631d20d6c00d05d6342441892ad035a0a840154831833e2acc93389d10fa63cd4683818f01350b36252886728ea586441791450363374c421419f9942306462b94fd1929026e83585a30b42308a031c06308a221f411e8241106209fc1a981b11a6e31341de809b033e0f9407a8eec813709fc1a9800d007652e48cb809b05a106c6418827f06a6018c228887d001a08f42c685870d421a9c9ea81b10bf622d433082cc83630ef40d8803a9063018c43e93868c2328f45e68a6280c700dc228887d047a090430884ad095613341f983e528ea09fc5678353189a32141de961900c64b0a308c03708a20bac35086a70c2209fc1a988310bf60c1445a483185d6114401b861104fe0d4c35386a10b0e163443e800d047a09041de81b10c2a489c01d882d099e0a64714812301ee03bc486859b1062586464248318ed6021c5818add032641aa3b5ca3d13d20cac5184611801a08f413283f307d2074c252886728ea3674281cdd309f7306461c88df19290f8651e8a67067227a2166c3e10075074e1a8858d201906ce63883fc806f0c1401b403b9a1609fa01bc4fb006e114443e823d04820bac17b84a1054203d401d8565047a090425684ab18e251d41fe826503664c0c4e780a708ca20ba0d9c5650366074cb0c8b8116ce58245bb41d38aca074c891843120f9)) (q (ReplayFast.packedGroup 6 0x34121818900f2008c1c88fc322b60fb4266809d03ce569c29a857c813b019404e841f07262c8c255814508424c0c0538acf224611948ba44218612447220fc3952ad614cc2be43919a1e3f0c443839116a101c6032803700da0e1c05d96512aba06841328231015e1eec091802b02020034121844100fa01c420f83ed1cc214a4210915b099a342a210d157203a24749bc441f834210821c3c0652ca20c041828037034206dc0e582ad053e0aac1c387bb024600648ec823b0d36155c395841f0f5620dc608472b8d62334a2abc06522664e3441b45298e564c0a1c3c1b7055621d2036c2f707d20fcc0368065006e08c40d082650a5202ec00682432366108415080cd022a0abc07b818900f2008c43383bd070e0e2c2ab4867a4b60ed404e4387873e320c8ad80af095a1a441c34557a90649940a2855688431eec091923d02022614210874f057514a60d0826506020bdc1828065006e0bac0db81cb055a0aac43a87bb263e006411d85290a061eac45b8d0b08fa1ac4387450390ce140c88c450d801a21d21c3cd63192a40748ab9161070e14325b4c00907962612591c00d0a3a2c8a5a7cd2d17cd26de08a89b693532fa422c8bee8eeb00cc0da44439926407207fcb8d17162e3c5a78dd701fe110a279cb9116f1123e1608b4883eb2dfc59d8b811bae46320bfc3db00f6123c0bf40a196d213cc05089a903ea0b043ba8f28927f310c1768c888afb01e40bf857d127d31e677c82e718f134e64548a8315e615145784cd3a24638745674c6980ca00da5ddccd119a62bac6348cce89e73c3c1d290a88573108415c44eb89e613ac2b04837a97620dc5dd4d2d9912334c5758cc7066a5822423ca8316ee2e045b39147108d34ae34e86a32421348e6448c4315d6576466a4b9197162e445c79247170d34868cb8524811b442c7949001011a448268dc07b0795123e24783cc9a1f01941fc452580ca486429291d49a1726f4a988c3c83570f540d549b780561a6a18cc07901aa0c644db4d09828a514240bc0d5063223521b5c2610a4a2f1c40b836a8fa31f448784d07820639fc1cd84f30d3533d6802905b0e463cb25b2cacd24c6210259cc187075e0c5a0dac1b500b9252e4a583a129651b0e361926d15022ce48d58b708eaf2dfc5b28ce48cbb33d483f865d0ead23d62f588f499f712140994b5180ca455c8af8b512aad325680e9045192739f47a143179a7e359418b8d38990f4c3413092272ad5304684f8fc522fe4884865472b8e563baa4f2c76d13c922ce95388b318c92db664a904c963b1944aa3433798220cdc19a8b1c96a32d446e98c868d872a345a18b6f19262e8a173c2e70e222d421a4c5430d850cc619883492556375c3888b6d16e63be49524b519df23902173cb6516a20b9a5b2c5490a8a338a198c34906622d94a878f0a86630d245b28dd7296a3be41988b7296cb2e945468b6f1746150c5b24cf7801a547492a93931a6e106263cc71118f13286408921f178d2cb659a8b2d19424a0a67acb350cba2c9a650c45d1661327e86a912321f9325681681ef20f1324e2d1948a990f555c643854516a1321e6718d2108be34aa5a8c54719c9211e0c7960a8663132c95287df16a22054423432f86620cbc58e4c0d8dd6132a27fc6ab09fe2c8a5aac4e309da2d540e74bcb954e30341998bca976b239c5da4b2587e21652590c30105012bfe5608add15fe2c0499f87d8902f2c945908a79166e205c59a4c77860200ec4074c5581ea12b2620c03b0b29274e25884b5096e33ea4d2c06710e922ee00787351175253e2138f628b4f1b2c2d349319c0e504c47e4639863e476449845a9a47a512a12fc25f1349161676b8f9903fe3d7a01dc03b06d3177c01b417382e6060449081248077177c1b4823d047e399caf283d70c7200ea1b4c369001a16142a6827f06a608f42d485170c3a5a8c69b9595281615c469e843f18823154490910e8b5300342c2854d04fe0d4c120823d057a0ad43378d4701de14442aa894f095e274c69e4369801a16142a6827f0e5a077c12c94d506d2594c31989e5048216a41548c768b530ffc15e866f01ee257c2d483c3057d12be2c384ae929f15cc4a7940a93a7163c3828e73229e51d49a989d30956321a645c7050ce132167d8910899030eec0934c77824e0edc7d345858b0a258e2ec896298eb118c22c8b0a81e3003407843d783720f5a3fbd1b30fed1dee03c877a98e30edc6f34a35809228d218dc57f06351a26260868891d31c1447449b5869a26d24afc1bd12bd261e0de8986903f003440f4c638df638f2627cc4f1e01271e17589c693a7274c9da4c578bd6089c77845eb8bd63adc74d4c539dca3ba2625d3eb126d08fe11f859512e74864140489992e60b922eecc4b0bb90a4e54d8aa715520a4c4ed45a9801a16a444c4c4b84723f72603c08714292df62189624889311240c448bd917a109249bd23d077a1eec62546ad8dfe126c35648df925224dcb6645eb84723a6a11fc037047e066405b958901ea009c03387b085cf34ac3888cc084f301ac033802284931b2c603423f806e17ac11f86c924b108fe17396c112ca34dc12082b5057a034411e85eb04c608fc00680f7034647f436582792472092213cc2bd01ee044c033931b04f10b9e90c85ea84f309e4173854091330ffc441c3b507c5) (q (ReplayFast.packedGroup 6 0x8c436e839f07e60ed49d193eb0342060c09482ab0542061c0418065015e358c04e8641014210c43ba83168143020c6b28e7d1b790276155808303a21b5c1a786d1069a23441ae92651a86067c3558ace80f302f40368183034204a403c8c690306245c16686d7069e1b441a686ab0612394a03cc1a100da060c09493eb055608c40418065015e0e7c01b8607048650a4221406d817a01b2038c6830dfe1aaa036c06d013e06840368129020a482491c812713920834032807100f2236c7f08d332cbe15944de80f709d61b1c04e83ed2ce6028405d823d0a2240fc67b86a90a8102ee78280ba8247067c93540bb84ca09bc09380bb0c3a0aa412191d9079e023205dd4cd22da2de2050c2b1039a1cd49ed409d824e03dc1378065041a27240d08129020a597c13283130d8e0c4c2b28fe10a760fe42da83e300fa0f0404e82430a2240e481f409d894a190407082a505624a7c8ec864f1c762b3c5dd80a10d8501e6038806d00f20fb40d092090252398409380f704de0834080810500ca09940f2809d017608f4006869b28f615cc48c94752d4625942a040bb83ca3b8c09380f7017619bcb3992411fa20aa43a784ab001a090c7e18cda813b0ac494f866f01760274aa7812306f23c5a091cc4724ed02ee279809d07ee2dec22c8b82813b3cd462390f880f301b40d0826f00e2019403c820d034204a4904810504ca0794771845b024e03dc1378065001a1b1c04e823d1a0e3cd40fa409d848601f48ab4079824e03dc0948105241227240db82a505624a7c11d86c723b21a6c33783f90782129445b86b11c761fbc64f407180da0fcc1f4807100f2049c07b826f034204a4082820d2cbe0e7c904923900ca099404e85550ab2003436380bb047a1b9c2578a30817700343278243095a46cc10d821f128221fc71d8acf19e902760d08265024e03dc4e48129020a482491c80652d7623444de8df3013a08f4b6086e711c6114434d409d848646cc4c2407980e20fa41f9806d024e09bc10681a102520414904923900ca41dc44883bd24923b8c27184ed09de14cc13280790cde51f492082a92d460c8c1219427011b273c88e407986ba44f411e858f19ee34ac2a0407187d20fcc036820d1392068409481052412049c03281b7054a0ac401486c720ee09bc94f91d904ca01c429d80790c9e12b4046809d0176048c27d911902972b3c93641239c5e55e458d8455127a527c07fcac305da2b7a05dc4ad21fd02764e786c2811b12b48b8407980524a7c15888d1137a01e48b687ee80e304a40829209139222441de866f09de0ddc4de8079114a1fbc627807106ba118c22a928f1b3101c677f807080f31c7c2814071a2da03fa036c0bd00ca01c4b288301017601c40368079013a0fb40468305034204540c480cd05d60194091930305ee245c0a7814b035e0a6411c94c70b2a224c4c7891908462df441b901a85331974186846517ae2ff4550829917e50c365f08c0f15562fdc14cc18f061906c69cd86cf287d06be4d78d9f04720dc4595414f80ca053c35b82391366531c7198394829f019479a89af072e08e432e91548247068408a8189025a03841758065108e0bdc091814b2c322b3442087f7029e08e4705414f953a2fb45e9888d17c9052e8cb919d0d9e4e6a091c065108e2d3c0a5954f0532048c19a89a8829701940578d9f10524c342cc891f0cba2fbc54e8bed17a6052c5c94123831e0d643c78743029d0236b4981a10f7601c404e83ed0246398403c806d2ade068409187bb1cc2040491e82eb00ca02bc4238b4f110a0a8c3a78b65011a247c2148584813b0c1404e41ab8c2a0e6a04ec0bb034201b40388079013a04540c482f701c20bac0d59303035e24bc11c83af075a3bca0d7cf35135e465c11c8d9f250506ae82781ab125e413c62b81b1094a05140d741ab80ca06ac2cc88291b3d027617581a10f76048c082969300ca027419883210b92367a198c06519ba06ac6cf82e71052409c11a909a80f301c403681a100ca0aac3dd8123247a01e41f68e612d260aac17582ad053e0cc49818f351372265c0a684351fce2c12198cb4f16ca4e3203cc2ab0246041491e87bb2d260aac17582ad053e01e4981809d0662541caa78763066a56aa198c2e71e9a3f5c7dc83a5029a2bfa04ec35d066101e68278cdd16ca0b9c7eb8d2280e301b40d0806507e60fa404e83b51fd20c1418096bb2d7e02ec03882ab022a03dc07781891a360dac408882900f221221b5d15b22ae1294240943f17f501c603283052d7e2344b5d8fe903421eec091923d137a46dc1b5802b10ea01c4080830104ee26dc292890d078e12b49d6436b96d2469204ec3e907e601b417581a100ca0ef417b8301232e02ec13b8387013a0454157818906d61654449924d0a4a139403c822d028a53642528e3b18f50dae07780f7060209dc1228303077a0bdc8cb830505d60dac03c802307160e445968bfb1b3d0e4665089fa86d70abc28e82a1060209dc1de82f7232e0c141cf82eb1baa20446908c5506d619f471788f4813b09dc1228303077a1eec091923d126e00ac080810309de38cc2978023137a02721c3c2ab0f7648f449b84ef16aa38cc4de8984813b4754038c07d130901b605e806500da594418082f7060a00dc17581a104ca0e1c05d80710542045415780f701de) (ReplayFast.packedGroup 6 0x1ff686787350fef14c415a42fb8a1207fc6a883ab11ad0136a4e90b5009a43342988ff105f608c43d78f1303724c6c27193e709da1cac6e247c38a12235c8c447af8a121dfe0ff83ab0eeb00d4a0c42fb837209dc3ba8f1326364f9c27184ed05f637123bac04d219a14c47f8949d216a1ba46a883410e9a02bc38a804d219a14c47f881ff0a12527485a827b075620ca0f3c1051165013698c804d0a5a079c70f90cf0bb222d4a8c80371fd10be617c95188ed301cc85e890b21051ba629886e88ec7009c8e64135836e07340e58217026a3772298d0cf04821d8c29882b68ec70cd4867475988fa51423a1c433075e4a6239ad47f0e571ba47f88729823a3df486390b1029a1c662199417237a03aa374cff1047242c2373c7a51aa11ade1ec83bc8ca72d5c3888b5e8b7f1b2c2df43cf801a0f3a0d6c06d0d6e145428885e30a26549c37383ef0ca606b2373c6b70ab2178c9ea86e180da100a0d6d1f304865144b9c827f0d6606b2329c5e31a92090cb5f93d50ca647cca2883ff07c61acc8ca944104fd1b76036803a8d6f178c07a815d0dca16a405e86e10d86549c9dc86fb0dba260c35b86d30d0601bcb288cab135516a607a85a88dcb05f479d46e18076053a36ec6fb001a14b46b688b9135a135c40f803b0c5a3fba361c6a50d3e18742fd855e8d7f08ec57b46b7801a1da44c1469b8d4a1a7c2f9926e8ca70abc0ae86a50d3e35c2085c10b159117e601981f12831172e64386b28b930fcc01d4599ae7216622e3c5d72069166e0c08bf885af01b419082d68a3b219428e872885af01b42cd85df05ae100a2cdc5df00da145c288866f047d1666036880e8b0b41347ea8b6c8adf53c4328864d2061155e036827a8a53498471d4525817a027a28ec6d92e0a0f8a281c433129d13fe37e85130d3a160c2e5897124dd13ee01395f089e7322cb86873489d7068c3e1444391ee027a1fdc5d71af90fe6269870907f90b1e1fd83f882ef2a840bb8aa7058e2aa41f8837115390b1e16385bd085301b414042c795420b1c35c86bf24322ab422187fb10161a543058428858f10a427986ef154205dc553806d13b6171c40187af06e22a741f29329153d0a4e1a4889a82ef01b44ed819502ee118c22a846115562a8c54e86311202041c90d8377153e025c1498aad2b0a168455483052c990a4e318947c82ef01b44ed819505262aa40bb8aad181a1f6c3f0920f0e620b1c275806d13b62a5404a8a9714f2596c05a8a9f00b60f9c54e44eb85262aa4275826b153513ae1638a9700da276c0ca8177155a30343f387910fb229e2163c06d13b606540bb8aad181a1f9c3c884eb09f62aac31982c689f713ac54d806d13b606540bb8aad181a1f9c3c896d714f113ae1498aa903461c2ca53417785262aa437e84eb02ee5cd454d417789d629e426387110fb60bcc3e78177155513ae53c8a9724322a6c176871085270a4c555806d13b60654a7087e70f2229e4b6b84eb15350a4e03689db032a53843f387910fb61f3c2de84c109f62a5c2a68a9b280a0a4a27dc63302ee15341634177a50e05dc56286830d022a8454c8aa50c02209ca6b8aa2858f2a6c03689db155a0b1c73a8a98880f1ba49e5417782ee175403683fd0b7201b42ea827a82ef1b642038aa907e22a9c0bb8aab2c9a0bac1838dd3153505de2038aa907e205dc5534407954201b428e8aa70b7a13fc37784fb153e276c36c85030a4a101a281c5bd09fe1bbc27d8a9f00da276c36c85030a4b4e8c1bb91b48a3b16f40bb84fe880f13fc551845909f61b843669281034a126cad08aa5080e452c372825d2ba9140e2de84ff0b362ab430585030ffa2aca281c5bd09fe2a8c22c86ef0c4e2054279865289ff2aac554850309fe2a82281caa915561b3436c806d13b619c417583071536226c3c787af0a06374c553450380da276c2cd83e525fa2a7a27fc53b00da276c27f83e5153e0eec04f82eb060e525454d44ff80da276c29d859b0db22a9c0ca94db08aa2a8c1da93a289f716b42dc871900da276a0bbcaa109d62a6c0bb8a7889e7151453c44eb80da068c4ed819509d62aa43859219155a47f417582fb152e3d6455044eb80da13ac90c8aac89d7276c3758195059e1f843ff844394f23854214c54d155510862b99710883f107c37a94e8883f2e8c3778ba487ef15bc4c443ef876a15921e7c76913010e6e2b78872872f351ca924393974e2d7c54683918efe49fa1c3c231013d0de6876842721e90dae29583b51a690d662808d308677498493280d7024906ce60a8cdd0eb206ca19bc22d0456071c472433580da0c82198c3bb2ca101be005801300dd02b602080ac862f0ebc18b43239506021c50043218bbe0da4590431787423ce2189c2d503cd0c3662982391d790b9e5b8871117450b367a181ff20390a662a38d2e84374044892420d866e331419d8ae683eb2f545f041af87de2f8a0d0c4450a6617e431f419faa4e13fa0c1c0ed0249053e2b28fe109d61444a95903f0e6a238a036c0bd00d902ee9cc8a1281430b9c63c8d3a80db4e1c036409d82022ec203cc2e11fca4caa036c079233601b203cc0bd00f208c403681870306068403280af02524fac15582a1006e245c6b1809d0aca190405d84311aca0ebc05040bb81060c5c59c8774813b01940d0806d030601e40948917006e)))) (q (q (ReplayFast.packedGroup 6 0x4604078813d1792458421a915681930c0421482770b5e047c01381cf09ca0bdc95e8335055a0aac0db80c900ce0fc43d8837f121a04f446c8aca86ff466c96c891e866f09dc2d7806d004e466c0e784e5257a48741cf91c700de1b6c4868d9313560cdc602837f011225e21bfcbd922c2455c324915e867f02f4198433d855a0a7c90e82ab004e0cd40368d5906630e7caf8896a8193019401381cf09ca0bdc95e8335055a473418080412336259c26e8d93180a3382063c519048202c62b9945880bb0cd4155829f00da01744d58faa80bb0aac19a837f0662270c76f82ad1f8a0a7c0f4805d2d3a007202ec1e90a0a3ddc0398f9b046e3dec1858d851b061e543ce87970ec21dbc4d487270e2a083ca7984db0ada15ac1228001018e032419e827f0b7a152c02e86470c8602c219ecf9b1ef63ddc18581e90f2a1dbc6d78fb3046e3eac3ce878306aa0cf419f81490d2250247e0441380da31da1bfc331055a0aac0f4829f28fe3eec7bd8fc50bda19241d6969d24650cc619a83051aaa178c18282ab06fe0cc476f437f855614549508f710abe14ac28f96bf055a0a7c7bd8fa3073e00fc0f48fbb2d3a473c20987951f6646a41bf83d11f560f1c23e8fc0935b02f48e38c7093575144b4f823b24a526a63b0876f0bda421a169c2d31735236637e88d8932313bca6a81ea931f106426b88e70d5d262601a83a906fd261e06185ed25ad261624f86009307133435284ac92cb1754201448d82fa1232424c00d1091172e05585ca88870ab4221404980925ba22cdc6d90b35255e0529648827b04f44ab425f8092097a3bdc0d90ef521860cb806d10c1243e8f390e0837b06f44874899aa5222624add6b913890876006821c891b05bc24647ada3621eb20ddc1bb1bb9253e33b8474928301b44fb45c98b922c9249ec055016d11765e0845d17791fae3f586549273492c85648ff847a23b616b95c491af0d0c97748bb8df622ec4cd48c1806e16523fac81102b608dc6c74399889e113429983988eff1dfc37886f319191dfe67286f919211ca67f182bc8a9f490430d858083d33f240f48519048223b42c985731f5907a6036877f1dc21ca43bf8ee11ed223b47c680371c66153c0f48fc68eff23b43bf87f508061fd447f8fc711da16549ea893913311dfe4768775806e0af21d5c0bd007507a67c688c10a1207a4118823d1aa23e747bc874b00e61d841d5877f1f490eaea4e9215048a083c02641e98a1223040f48fa50756235c3ba4939875a3ef2476c5df1f911dd60ff8774842307eca0c41e9ad163de4a4e824511da3b840f48fc7046a01cc6a885df0e961d841088569126f0b5c2c948ed83d23f1c0288537126e1fd498d8f6904a607ac7bc82350bbe02f432e96d1050107a66c488ff0bb223b491281e9123b12e404f47f5926e3da447f8fc7017a3f2463b8f8d123a1fd43aa8dba923b24dc7b488ff1f8e02f47e48c771f1a07f47de865127f2247249bc027253e3f2248fc881045a019c08f8117127124761db8fa491ff178c9dc83bb11b602f40378fbd11fe0ee47e448ff9f4a24041d092611f6a34946e348c19f923dcc46b850911823ef247ac509076217e246bc2391f3923060f8803328320e7c1d983a91f8e07747d2455d8ae611f4769959d0032108c3d184e70d4e176ca054453a9f251341f186d308a5018e28895090aba018c69b48b5a3a6261ca5f404ba61a489c0258c86916748c420142e3a5860b8a448c3bd19a9043608682e0911b1c0c33644ff80da09fa26ec4dd050109ce9ea8272885f145c27f842e910b01b41fe48779b26055243ac19910e74a5c0cc800d28964efc13c923c8a07140c8104867801a13a4363444988921092432c1f30aa308e482f41b983e6154206ac1b901aa0b644ad8022909324cc92a484783d613bc8f648339c0e0ad231bd43b0c6d20a62f1851511710c4e36986cb097a0c4a3fec86b04f50f3e01d83ce8fef1bcc17993fe879f18741e789908f5f19fc9b24751a482186c821444b8ea2112a110c01900120884486474d829a05da395c571087d1ca617588768dd306a42b241dd8bb20542026c04d208e14c47f881dd03de07c40f990a71e26433447f82310e5113ae1e883fc83bb433c27580af03b913ae3a690cd09d63c4c37487530e4a017c85e90b52e1600441b541dd809a411c39590830a623fc43a690cd09d63c4c01981dd048a177c3d790a7006e09ea3d7c04d208e1d3486684eb1e261ba43a98725218e1cd61d78eaa89d7177c374874b2346013482383bb017a1cd49dc8151216a519c12284eb04fd1d36374874d0e2a1d4c392804d208e14c47f887af1e261cd485392e7218d1ebe1d888c08e571ba43a591a3009a411c298823d0f5e43343fb90a70e563c4c6d290bd048a21b23fbc5311cb11ebe2ba823d07f51ba62988ff10dd2070a2a7c5110bc631dc2b042c388fa1eaa02fc035074a017a026c2c30a9e4334296804d04ce099486783f780765832161c04d1c3e06e412d854f219a14b416190cf0bb214441fb88b485871da478990cf0a9e433497180bd0a5a176445a828111da0b0a3b4c055013d153e3fb804d0a9e099c01b90ce8a9f14c47f887fd1e2607fc284804d04a6420c12d82451c3e1da411a91890e961d343b087150422433c26d83b10a9e16f43d78595216a465c16a88e32191) (q (ReplayFast.packedGroup 6 0x1dc600188bc81f3000c07c476f8006297204dc00301351d0e00187708e6f000c3c04735800620c20e9c00303a51cae00189068e4b000c61e4579800615e2390c00313791c5600188ac8aef000c2bb46f780064152372c0030e4109d600182748db7000c72b46d78006332a368c00315ad1b3e00188228d13000c4dd466780062752323c0031735191600189708c87000c48a46158006240a01ec003007900e600180388c0f000c30a45fb800622022f9c00311cd17b600187a28b77000c47145b3800623522d2c003116d165e00185f28b23000c36d456f8006469a2b6c0030ccd15ae00185fa8aa7000c2dd450180061402274c00309d112fe00184be8973000c25c443f800610fa066c0030199109600184248313000c0c4454b84b6307a298c003137d137e6db969689ab0a0c30280e105750bfe02691fc845f000c478822e84fb01b413e41558a9a18cc39682ff00da10a4b2684d502aa59c409341558006135431982ff08521c0c73a81050e5a0034168861d28de17642a981550aee06bc88e44d58c660bfc2148703250e0aa433641af959606ba247c0f5119906be0bb8bd1035d10f62d98fde882b000c48e44138aea01b401d859687ef000c08c84e88737186431084188713000c4788ad686a7000c0cc896086a3509c610434f886210cc0f4434d83321ec2187c0030879084e00186a90a26084a15dc2bb009a0ada160c92b07420ebc792403f807e3e6a145c3a5239508ce00185d7029d00fe01f8f9102a30b5c058403f800600fc7cc823104823d7c0a88ed71aa21d4c3cd92451f223e5c2ef85730aba53b47c9842b03d1054601f8f9904823d7c2ef80bd006e00ec7bf81fd1f2a23341d6832280bf021c541403f8a2217640a88231006e09047bf8f5f0a1e017c05e83b9107a4ee41fb854d1f1e3dac28f827f007e07bc1c4405f82a209047af850f0bb200dc7bf82310a223b5c0fd91890ea61c94119852d11720fdc1da80af00be3e3a119ced71ed61cd47ca41518bb208cc0a8809e846702f45cb93b8842753b4b6095950e5505460018ed7082614442ec88b9006e05441cd8f8f114e4e341d28b79009a2ffa107c06d133107e611b90a083b315243fb41878b4a301c0bb417d8ade5bbc7fa417587764a2a0adc26507f905560cc8644810716bc46340738a1208d48c44003800601542c881550bbe00dc8cd400382aa501c0ba84d50006466c1b48231280e0c3c6ca8e351a8237bc7118d4d0e961d848d4876f0bbe02f401d8073281e38b40c383ad118501ce03980831c0a0c2c10782131c56137c14583fd03b20f441ec8e2707461fc2001c17509aa056c7278dfd1b6a08cc00184d502ea36d4175830f281e3a740be95d71b0105f6a078187055237640fc8ecd1b1a179c9fb400385d6000a0adc17509aa0bac187860702aa056c0418523030e4b9c32883ad0fe641743cd8db11b420dd42ef8573086253b46de415b82b61fd20bac1550482466a0aad19b069a13540ba817d06a608ec15882a7055a055471c8ec70582394c70c830b01060d3c1a881f7091d0b0604183511be237b46b78def058205340fb8a7c86a70d3c1a9841504850d361a78353069a1056a138e8c869b135436886d70d56020c1a7834d04863b1c72984151c7207dc4e780f50dc91416036833689ab0d4c1a6806d27dd056e0df823902b6394a239cd6d23410a7e34f86a50979076e296920481d317ec33840e78dee076a03dca7f15162a243de8a8c80bb053482f404d81ce0174026850b086e261c02e804d01ce10dc06193f3053e039c19a807b082a145402e804d09aa0e7c21b850b01864f7c19980e90e7620349f8864108e6158a26ac4370a16493a239c52b2999105619a805d00f6013420a829f01ce0ab4b61814d018610dc972922113420ec48af9423213d0a3e80c925281cf0a7c02e8415009a030c19a82ad055645e4b4e83af2536039c26c84d50e6e46a43b7828f061642848b091b328460f444c49148853f105419a829f055a0aac89483af1ab11056026807b066a01741568f5b1e621414786814d23b61cdc7aa87b31e8651443ac8473082a3d1a282c2ad066a01ec7ad805d086e01349108f30809b0a7c19a90c5053e0ab4026850b00ba01ec19a829f1e221d0c0a690ae89b722545c24435829a44b21bfc9e913c227b44f989ef0f7a27aa19ec1930c521fda19bc27f04c208ec14041b780da57c436786da827b1a2416740f1831e39aa064c43718d645ca03dc0c9027a0a7c19b87ad004e0cd402e82ad055606dc078837f023e0cf403b807b12cd0dfe2198186867b1eac19e8023008e12fc367815d11150cf63d58501067a11f4708433d98d645c219bc23b019103c619a833d066e04f4013805d053e0ab415590af119e03c4a51833e867b0cdc013833500ba0a7c19e9081213a05343f1839f074247340239094867b0cdc19a805d053e009c0a69221218a142c05e9299073e0e84af890b2866f032414f8335046201741568531018644dc850830b029a03a439b87610ede4b748ef413d866a0ab48b080c904760cd402e829f223a42ec0619097061653cc3b9814d0e76476a078cd5922220e8489440c9867a009c0e784e505ee4af419a805d053e0ab40db806d06020c1408b811f233610a419b80c901e24b64440822d06fe23944cc40f1885209dc2d784dd121a) (ReplayFast.packedGroup 6 0x173400e87950f3a1d843aa945f1b4614642c9945b0ad237e411b91df04e60c2c0bb8e0d029a5a122e6c07308623a021dcc43108d105460448a7281d71734a90406382a20a2403984b51d0603ac72d82d71d0210c42348e890bae50541dc80632a4223b435086a71a9e12e47238df910f20ebc11b8be881d70544039828901d635d474182d71d0210c423483a11d1259f42eb941500c639ec44995210d421a9c25c887924c903ae0a8828900e603ac21b8e8108d312d4258846881d710dc74485d707f65ad43208e8101d6391a0a8c28902a1183e1d68eac85130904144446da382506a234c3ad08d20072144c07300da1c5c118828908da39342189379075e0eb41d08d451ca2390ca518e4688db01cc0368717051211b42ef877488db517c3a587b308da1c9cb3d860e8e4f10ac307ce990aba3a02236c43128be1d4c3e5879b007608c425a84b126f2473c1d6846d0c8219344468d5d023a38da144c4b50962366c28585df006e36b46cb84310c9a03ac6b5846d0f8a1f1c3d988092cf6183c6d18da70bce0a22075c4b50962053423687cd01d51c5e741803b046201cc2ef83fd07b236cc734871726f20e84756471788623ab2373c70510f109ce25984b104e501ce03988ad1b7d01ce0398e031da208462ef88fe80e73a4c0398d6704223b4411a87170a2250bc76789971cee1b9ca0d4717846a3a4c0398d671da21c5c73b869b0f4e1d542ef80b1038a00dc0fd8e3e8e2f01cc6b382111da2392cb8583d91bd20044a3188f51d9d053eb3c80c50e2d01ce749879f1b7e053c1088e4b2946508c6f48ecf1c0607cc03987531d761e6c1d6872727991e7ea3f8ed0829f3b440a7947f1b7d053e76882110f3e3b3c05e85d7112a35540a796728f3f39dc1d1941b23521e549e68e931d761c9e76884270f3d08467688e930422359c05e803b02a108461088ecf1d2622b46df8ed103fe1c9c73b94231c063aec11a88c90f3f3a9c2ae8ec48e4f084476788ad1b7e07fc1cf941b0f4e1c9c3cf42119d2622b46df839f1da20eec1da85d723e2359c73b8231006e143c01a82111c7d22ce25b84b100ca0fc41f3803b17e922b67688519048202c474948ab808e0edc3b1469b896e12d401a83a506f9149eb328db7001a5a5c28985270d35229e1f4803a858b0b145ee4643a47e4e8c0d287050c8659ca44ac3bb080522362ec80629103001c00889a490f7226ca9e8dd081e703cc439c19901ea21ca42fd23104fd205e00681c7042e205a1b4c1150226027a117c305119903ce9ea819900da16a4079811d045e0da418082f7060a01bc21487090baa16cc15d8e5d1c0e25d443b927309b90da62d480f3023a217a117c0f306d208ba418c4b92cc908be2d48831045e009c12180f3023a1274a28823102923eac80e87198e32455a117c0f3009a03cc1b488310b5201b40cc85912be2473402080f3023a4b8408b849d27aa090ca288351060a220472e887b045d220617b824305761dec133888486a31acc1a840f38b52066444081810082049407991cc910306642d4883110ce211c4554867801a001c008810301362572418c00d1062219c003801101ea2572433c5a9033201b41fc883103060564423c00d01e6044c1a94183833200340c08041014a060a418c5a9023a0572411c3171e69205e2208188862f0eb418b47f585d602da3ecc10710e24822376c3e5076a0edc62546eb8fea0c143fa854d04ee01b49f786ea8c5b236c316888c8dd7306440b8c310dda01b450e8193167e1f6460e87f5104618cc60982ed06c209fc3c78733051a308c1f586eb1855208e03687f528de09fa40bc7f52da609dc3fa87d90c9f1874a3e864f100a4a54317960c8fb301b43fa8e310fea01b450e855b07e230ac40b8c31108e1bae0368a1d032a1bac16787e70f221fd4381827118320bf43388633167e1f6460948178fea156c0368817176600ec7e8481780da022450e47f58fea306444088228feb208c3fa881707e230aa40bcdd305d6208c40b886b1831208e41184fe902f205c6174823a45230ac6168c2f167e151403696e1143907660c981d88feb208c3fa806d143a219c44248238fea30bc60c86f300da28746118097183a205c980805b167d1fd66178c1d1046119c61583eb00da09fc6178c1d1046119c61583eb08be30a44188c2f183a30b42a1806d143a15940448bb30fea00dc8af4831820e06941ec83dd03620622411cc1d185e01b450e882318561bc49e887e10ffe20c4616957b167d20c64118c2b00da287461786f127a21f9c3c88831110301b450e886784e2211e0448bb290633064b6b8b3e9047208c1f58c2c9047208c9148c18904701b450e8c1d185e0a4c40bc2f3167d1bde21286810ded199e30a8666885f003421747f3a6ce14e43f9480d96e61c445d247f78bbe0ff411e8bc50feb09c44594457917e115c81781f71fb1115e0f781fd20f506de22b90068007000c0db42d380060b4a074c00301d11fce001898e8fc7000c4b347bd800647b23d8c003108d1576001855c8893000c22447ad8006219a06ac00301a910be001842e80c7000c03147a3800625323cbc00311e11a6e001869a8d87000c361444b8006112a3a8c0030ea106ae00181aa86b3000c1ac414f8006053a3c1c003102d0c6600183188f03000c5da44af800612ba3b9c00311bd))) (q (ReplayFast.packedGroup 6 0xfcc07c8e70825712cc66780a9019602ec00e84b5093611f44c68417199900f605d80cb0152133c00e839f075a00f44d68e6d0256126c1c18e70825702ec1cf80cb0152133c1d6803d135a39b400e959d057e39c2065c0cb017602a400e83f107e63b0407cc03b0841032e06580bb096e03e47568ebf075a0e8c73483d9198d03e605d801d1d821764006812a81973ab405284331afd02ee7418e811d1e02a405d80cb0936007425b85c901f205a466340f98152032c24d85c9003a145c05284cf07d623043b780e58b360492065c0a9003a12dc25984b501763a3c28b86a91a0633c407c8e670c621dba05dc0a5017635d2054c0e5019612cc25880a902c9039625984b101963432054c4b3096202a40658b0f096e33fc1f4842e81c30e14a1f40cb81c202a42588087019601940ab83e7149a0dc453040cb81c2021c06580a5003a12c4036840308da09d46c2847d2d362982070c0a9096e12c457e80e513de0fa407040e5896202a425b8afd113e12d458580cb014a0074057808104e6100c13a839f08da0e1423e8d851d4239c4b4d814f01ca00d476483bb1ac109ce05484b1096e2bf41f380e0819702a425880cb00ca055c1f3829b010e09cc577429b815201940ab83e709622934139cec10c1e175c75f4157896e12c457e808714b1032e0658231003a3a0c2108ec0819701b406540e195de0dc458040cb815212c4201896f00763b02054c0a502ba032c00e80e10d5202a400e80e10196029422880f90d5256bc20140f98d52145c03285db0b5a176436d83210591038606580e102ae03e210fc23111ed06c62f2842482af02942588e8f1b0a0f6423e8e712d3633441d08eb481f312cc2588cdf06e23432070c0cb014a12cc25883e907ce038413a8d8528a237fc25193691a1a31f472a969b08660c2c70940e181960f9c1f48275093e032c1f3839f07b211f4052801d0c0a1b1436086bb09623614738969b01ca344c2e08d168197029425b84b3096233fc06582c701c211f424f8cf301f25a6c6c240f9893a0072070c2c7096e12c42598cff02760294760815704e60ffa065c4b1096e02946ba8cf3017710cc74040a5803a12dc25880cb01c23a0c74782a90a2e1aa470684ad0176391c05282c718de104c1858df8814b03840658e83003a3a3c354944f095a06c4052845101530fa41f38c40814b003428b80a511fa0e3c22940a58d52145c00689310c6217d423f8675014a10fc15780f9084a51bc38a807f043e0daa052c0a9014a03b20d8c0e1096612c468680e1096212cc25a8d1f003a4fb425b8cff287e0e140b2c37119bd038625b84b300da03cc19980e114ae021c57d40e180da032c07083f104e9038600e833300da003407981a501c217d493280d3020e112448c8e071d160ac448b93e903620fdc3cb8243030e0dc44cc40e1803a032c19981a501c2059424d844b0536041c224943f0c461ce448b4165a65e03cca2e849102ca1b4c91f44498c62190a199c33307d6032c00e8e831d1e126c28b859529da1f4c3b78e81056256541188571087e18c46d18e8926e2508473d433387d603cc0d2806d019600749f6851929ae48fc36584d30fa63a3a13ac01d1d1e11b47414169875a0ebc74483831a9d032e06582751d81059600e86050d8212dc0b481650d7612d457c8cfd066631b213ac01d0ae60dac28b82750bea49949f68489001a09243c093a284eb00742b9836b0196112413a83e7114e10821b5c5170d46176c2c74275803a032c22483db06d611442b9851708d61a74006827488a312d4258872719b111262b9851708a225221b5c573003a145c1f583ed2d46108401b800d0dfe1a743228419097a1fda065c01d01960dac1f584490d5215ccb514449803a032c15883d9285636e47388ea11d6a109c1d0847b1ca90dae065801d285612cc25a84b106d6347c6828727077e33641f394ed0bdd0dae06583d9003a50aca1f40cb8e2e0074a1580cb287e112a065c44b1b5633ec06584cf099a0dac708959d0891032e00e82c7076a032c354849d8ae609ccb51436b99f636ac26784cd093600e434485c906d6032a199c3330e89032e7508e1b1d6a3b240658427256e0ee2225c4b7096612d467c89d319de12741b8844b19911c9e25a84b106e2341238bc2a9003917be75084271d6910be0438a708257144c2b9842f2816198c095869d0ad5173629685938bae583215fc6a9057d158e2b585628a3312cc25a8b09010e29a2236c6a91881112e25b84b507e60f9457c808714a9105e22596af1cb9032e2f780cb082d11ae00e851708d3177ca05442f8ae610bc8df43b9875a490a1d4c3ad0a0e59fcb3c43a3874603921c1c5170bae0eecaca82be81cb11b407242bf8bae137c15f8571087d00f61cf83af074235746a583d90a5633ec01e4289817a57c211bc0bd2ce101ce25b84b50705018e25b84b509620ea401a846b06f9007611b806300e63ad421883b91d923a3c00e82891ce100760398431096a12c41d0949b00390a2625b94a307b235841d78cc6846f018c11b8e711d6a0e7c031807308620ee400e8ec90f2a0eec8d4869b1ac108de03183b5051208dc764428980c601cc2188eb4846f01cc03184691d69018e1448063046e09cc2b9893684e712dc258806511660f9c1f8808914b108de2ef807300c60e7c14485951c8e) (q (ReplayFast.packedGroup 6 0x21fc30e830b238e04642748fe30a9a0c740f193ee863b0c743478487092d12be05e83050bc63f848e3806f001a02cc4028d470a2a19cc97184af023213a418282b502f61e0c2a6826127dd12be182800d0bc63f8459980b2803b174c00e44a38e06404a24ec7a31fc5125eb398402892302f403744898b5e16ac2d68c032abd11fe21292410af219b223dd3af042a47ba1f9c5df07fa0fcc1ff44798bba08c41e9947f013d0ece1d9915688ef01b43fe446ba36615fc0e944458eda2262217c79704850fb630d87ec87bf177c22b41a18db206841f143a580da48c44358402874744cc11c902e8707011c1c14387868601b4093840f0b210d0e0138029024d0d0614f8e0685f707ec0df834305d63b742968f310bb24894278960d0dba0e8c20a42d7837e0d0c8248f1485170eb47579395077108fe033806b126500de01b828082b7021c044817681d701b40ad803b01d6177c354925108061ab4120823f0e3e2bac0438a4a847f180415a415b81d6166410786a902b619bc2ef8525047d0776036925082b717640ad416d90c213dc571415b88a21a9c350856b0b2503ae35386a1073e05b407585110ac503ae075839f015e41042c586e10d421aa43538607103e133c0ad8635282207720adc58b0d4e1a842dd873507be056a0eec92d025103ae35386a10d5207749ea82d7210a03ac30385bb013e42141cf941127d211141f6871f030d07762ef839f0dc105b60ee839f0d4e1a84288856b001a1aa40b68d47095d0776354866e82db1aa42e3866e826b077c09a40b1a60a4b52057d0f90e2602bc05890e4815f02bc78d80bd21f2177c0b6839f07fa077484283d921c9077638980af1e3605b41cf90f9107a1fda0e1c7050ea105b60b6871321f200ec87a90e507fa133c266857328160f6c85f83dd123247f4a7686a127aa5144372871f064a318457590d3065632220b6c40308d643e2057c76921f21b7405790f721f2176438988b9209601540b6926b070e3fd428781c30e9646a40ee90dd074a0a2c21794aa82db05b487c40afa1f202bc0b6c2410ed102be02a809f1fea02bc825823108d635443a591a921ca392c86e834105f637248eb40afa1ca0ec401981d10e2643e40588241046211ac7fa816d015e1fda1c3c055070d11ae01d846b21f111b63ea8133079251b4b78818881b7036ca81446b8dba1492229c56b0c0e0ef2228c06d07e600ec236845118ee19bc44a809e841b08345ec43f387e631dc1f9803b24621ee2228c46d047d09264bb93a482bf272c124815e869b249c626834c86db156c1b6444b812a02d497587c088930a0410c827e887f4f1c8ab434d9416291c1768a2c846b211c1a64213817a145401391cd11721594a9d80410a9a0cda0f4cf871f1607a476a843f0bae11247ae82351f0a0ebc10991bb26f111267c581e90482027a21fcf891f0210fc2838f8b03d23b547c3857329da1124922879d0eaa031c7ae8235239111267c38f8b0aba3e0a21fc5df1f1510de05e80270a2a178c90e83bb107a54ec9dc806f0a9a1afa217c0af09d508d67ae82351f1507a62ef947f1f0e3e04217857329da07a211ac23501a23dd2217c60505790e7632f857700390b8e8e9839d0a660b8a216c32d24d9105e006842d0cd6105c2df442d801a17643b244238c3a1ac2210c5cf0d69106634f86a50849105e2c1896288270854140440f82de11da0f3d21d013d0346068806d047a579440740d1847a5b7205dc06d2bca0a02024c049008a0fa497192732432098c95e82bd1c0e1c1c3a84049808a02ec07a8049081d02ee08e8113008a02ec068807903c9034608e80bb04c648640d1854d23fa1b2c9959273257a20ca05dc045004a473408e8113034601b400680d112be0a943d18797132215348fe86cb0d92125c211844f0bd610445fd91528093011401291cd023a044c0d1806d00920964271853503ca079c05d8797054a1ff4208c03b0485103e012800d0ada48643eb84aa87d3068c0828dcc875301b40068107241248fc0928047238e20921d1c6cd0db217cc6be4395860a153c43f438f8c66178ca3743898b660aea1c2c5d508490e0e02083e286fb3d9421b902a86f704641c4436baa46196a056c3dd01590d660d2892486670b1c2d884a4864349e413d430b8a2615ac2b04303897a480215fc3cd22ad09d61548975109e23942fb82a904ea0a7414dc19910c509d60058013069909ce16d853503d6004c2d9416987be0e520b2c06d12e5055e01c964e829f091418185668257090c26e40c5818a361a000c0010fd503e6000871a819700043f440c98c32188433a40bb92be11e2054d2e31b51029630a81ea80e704141a9406398d603247db403da6a2125200ec5130b2e1062000c0a5029e00f400e80011af610b4b3c83a30f6a3ac43d0869b00e6355c6ed8eb507761732000c01d029e00f425b84b3096a109c1d080630822103c00084d9109a0df2031c14f007a0e8400e8427096e12d43da87b70f421e64a39837a803b053c01e801d0176032c05484cf01f202946bb8e990866018c1d183a11aa63a7c1dd85130255053e05d80cb0152133c26680a507b233ec6d580390c0e1bb4344403d803a02ec06580a9099e03e40528d731cc600f472f8433075239b207cc47d1c220d6201ec0a51ae610cc01e80bb01520074289812b07e2) (ReplayFast.packedGroup 6 0xeec05c40fb971e0d6c54780f31746066407a841f16e20b9c5d583ab04de03ec9708b6087570d6c1178a8e85cf107c5b883ab173e01b4504835b151e03cc5d18195171e0a0413f81ad27622d84173826f0df618746e9838105d659ac5cc42e786b62a3c20f80f5171e03cc5d1846305ce0bac466441f883e48645d5441f971e0d6c54780f317460eac5cf806d141206542a6826f10721f74405841f0c1659721d5c35b151e0dae0cc933286b701b40438a0886b30854568415981ea056219ecd1505e62e32194c3ab00ce0464089842f1fc50c561e183fe85fb324419c8af285974ac41c942c598ea2c5422a8b0c85731d3c15c4155896a027c0aa917700ce0a6430d817304c10a669718750850f01e49f342858bc602e211fc66f04dd081e75481ae840b14b413f828104a6121a0fac509246d075e036828103ea05dc0798c0901ea48640eb815c83eb01b40438a1883db19e44c992df09aa1a620ecc00d047d075e26084ad289e05aa0e0d23913920d620b3d27f0f1247fa0a8c06d127104b610b841081fb011426e40e381e603d4a25813b196604b465180e3197e123c17582f7060a30ec65e88730c5232342c1951b10361e1498540e381e6328c07a815d01c60aec4c287aa81c703d4079815d16de18743548cbd10e6323429385830a9245d2050c29919d901664a99450803f0034440401b85ee0c1418082eb01e601b402c801b250607d400f80a1142e286c4d38a0e81431c44605833d177d007e5088bb9058a2f8200dd0b700b20bdc17580f300da03f400f86f30142038c3c588150e22281c51585490035038e8f3835b065228ca050c01f01fa016417b830105d6064c73587870efa1e2c40a871101ea03cc050862903da0764302865306522e34a8d8ba710a60aec8f08b9c8143064c73587870efa1e2c3ae871118662d4c194854900b6076442a82070d7a4c1a00fc0fd00b20bdc182804d06020bac03680e3003e2d2c02d8a24803f01b4079801f13fe290c2a486f102a1007e314839f01ea03cc0cc805b16de1bc49e89583032a1f7c05088150cae18145b58f5916ea1bf421086d7003d038e07e805905ee013418082eb01ea03cc0cc816716de30ec2a4862901c608143ad875f0eee2064165865906d60a0c3029599003d038e07e830101e60bdc0b38c3b16de152462c806d01ea06640e880e3050a25d426e850b0629038e079816706020bdc61d8b6f12f60bf4143839f030a075c0e882eb01fa152402c81c1073e03d40a485990ad215d43a4873d01c63f122ccc04d00da08b48e3882e862b01641cf83148a171ef427a8876850f03cc0b3830105ee30ec5b780fd0a92316402c839f01ea06642f3828712ea1ef418ac185218507062a481c1040e1d7c40c850b0cb10bf6180806d03a223ac26e416b81ea512a0b3c0fd00b20bdc18082eb00da1bc404489ff144a15240a8d4ad103647ac3c940fd80b20c1418080f300da03f40448a4681fb0bac388815080b30bdc182830105d616642cd805908c2119c180830505fa329a02cc06d01e60544079846500b2328a048c28501fa3a4202cc46501ea066402a806d25c203cc0a486f314c226c46248c7310aa016419492e902ce05ac0488315007e0a14704459b873e03d407981990f7606ca2ccc39f01e624ba0fad2830a9207d22c9c0f510ea164a2cac5f70f79164e1388588807700ec1d2458f80da104205cc0b90ac9162e03683fe832f065c0ca8a468b1303cc37045839086541229ad3c7138e02ba0f1c601057502e61dd81e2815b02e405642738d9609ca0c1c183139108be07a822e821f043c2c442d382f20b4a074c62f01d112360bd8534888f05ec24640d781ae111a297c5d708a105a6297816883cf01340f34577817a59122b8c51525410c660bd83188ad72c644f98b15259a1f6c3e78ad527662c420cfc00d033d159e48289e48ac70d544874561801a18da2a7c00d1fc504d6026813482ff15dc0bf4079820a01e229ac16f0f0514960068638863305bc18c451985220b82287c26727cd141e4c8862289d71ef415d4447888e2d74b1f44d9a82206a225bc15b1436022c4f9426f84de2e9407984b6899340ec846426f80da09ba259c21d047f08fc91c426f956213642648ba9096609bc1318a0b168a134e0ca860c89672dcc259926d216e559a264c065141606542598bad269a1f84398827116e613ac1338b45127a1322259c4b304c62dcc263c4f11ba512ce26084c700da06645a284d304fe177cb6c84b317422d8ca7e8b8907ce57ca269cb4514160654138860d1751131e0368a0b0a0e592c26384d31751141e0368a0b0a0e2d1404a81950fc21cc405a80550a1e2dcc138922f1751143e3fa87108a0f1304131880d09e30bac24744d980da136450544eb85d613ac6e98b7289d70194505827109b3022459a44d384e22dca25bca9100da29b225ac3bb013d016602c8093260112ce9cc8275180912c6276857711f912be77a82391e6100e61ec82c719f636ac26784cd00721a2224bc0af086607a2145c5070515121e121841125690c763b9945104850a5614a882c84db53bc136430b842a090a0f1c0bd03c6178c382840283c702f418285e300de12bc30f953b11721cb40f18dc1063a084c13f82810616098218ec30507490c2e15982150b65078e2f188db017a01bc257800d1fc2))))) (q (q (q (ReplayFast.packedGroup 6 0xeb48af41b987e211cc0d283eb0bbe06e43b184bf19f643a20dcc3a90bc64214220826700ca0fc423991c707d648c438485df00aa06e42a390e908ae0f24241903c8a8f09bc5bb8b67114628020dcc3a9210a110411885df0c8242449f38ffb220606e4828444180ca0fc48e383eb08e6069491885df21d209dc1e5817308810216452808506990ea61f881a507d620aca3c85330751150e0fe915e888313b467d810103b510b6006844087ef27fc9368a068473266425b89390472237480a896e8473056c045823913de119c4774037853e4c6a00bcce300da00dc57890b7002e319c2168cea806f0c140368355029249b44aa861d006d0e460368087149d0b4e169857d03110c1e183923086bf063c1af427d85d2023c13e42e9988e0ba417581c107210ba603691c7188e0ba40ef854f07220694431439180da023c20142e980da023c20180f3011e01b462382eb23ca1b641fb92a70506041428c85650722051c17443f780de009c0e38336872306944318c4685d30c2460083908537151c5ac424d81ea0a6a047c065011e150c175848f010e2a0c1798af2811f311c082800d0bbe0194175808f034a0fac1748ecb0382471c037929107ee553c1fc8cfb22ad023e0328a39191a06543bf8c91011e558c26587e10e62311c0438ad9049a015405a80950112157c60b408f988e1dfc646806514720654175884309961f8439885692782023c0438ad8811f53540cc824d01b6015404789248ad352fc0328a39293a02242afc26717a50e465418b59170a0e445b34547970a0e44541454394020bcc52841b3957e06ca1d8cf370762450229cc087114914b628487e4894310c4238448180320024486821705010f560d980ae85a30f54a6541f1821607c41be8f6d0a5a07fc1a782d124b6094c250410b83e23db408585371c91042e0f8810b1ed90d3e1a78fd6821701144be87ab00c60bdc9f3927304b213bc08584810fc514be2f180b883e30df40f981f1069e3f5c2f180b90a5b0d3c4e6437d869e0df20f7c1ef1e0d14a664e937717850fd631583f48a4f0e7c01c88228a2b12944da84ac8a231634af0447fab6a170a21ac31d05990fee2a1854704dd0b36166915e85f31fe424a42e585ca319417c93671cb90f4621a8fbe846717441ed8884817f02fc2678402838b0344297823281a343fc873857301a21b741fd806d017a177c0638c411cf2203cb9c893881a301b487390ff0bbe034428891f111721fda068d0e700da43fc2ef83fd07b20f4406380d1017a39e486f90fd21123fdc78e91d70f4a071205ec0bd21fe0fcc28a90ff21ce15cc23f84031b1608445e2857308fe100c6c5804504fe10440d29285081e34dc08045158bbe43fa23fc6dd07ce24da208c119004a047400687a307ba1b420a3c025023a01b48e6804524320a043fb806d023a00948e680452432051c140827f023216440bd806f2a4e16fc35f890d19560ad410a87370dfe100a0a3c06d004a57c408c806f239a011407a82a924320a04208869f04fe20840a3849b0805104630e85650c42186490c806d001a09fc0a7890d047a08649b385390735051e0378591238e051a142c21d0b6509eeb158ffc84cb095c3b841db8afe2172066c0ab1105007600e815d056210dc093401d803a05740668285024d033600e8285003a0574289809f0dd2197c06688b904ce0aa40ed40cd803a057409385e3139248e40368513013e251413280cd04fd09960ae83a4819b01b41308403034a033407b8816803b099413d801c87ff2fec8b8401da4320072132c27b04ca01b4006851301de03dc20885e307fe157c140827f0a560ca40e3821700a5104628988a087ff01b428985e32a4a2bda1ced059084e415a13dc06d001a05742aa855b0cc60eec4e4827b073a15e4441841104c202c41ff441180da156c718427b8ab601b4718815d0aaa156c331865f04f601b4131841084f701b413d815504ae11fa208c27f04ae1042132cc8102bb144c33285e304ca19942f185650bc61994289855f055e057495f833522e2199428985e30abe381c0369285034e021c162c2c5113911ce3849280868f178cb5f401d801a0072132c8d10d86188a00ec5131c0e397400e855e840b064c0c789f081a714a471d80d300c506b628881ad0a2a1394102931900224d92102c5150a22234a0d6c52d0d0614442728c63068e1ac4a2080710a2a06b41028265017e1b7c239450b85ea13aa117c22f14c2021c58044d58d164902263c4ab2ce512d6182861d082b5b4c85188050c9e02e420a442f80da298c217808716050eaeb6983bb075510be0798d13085e131c6524487820e486a217c42f0b262ff2217c06d0112298a0cec0f503391086210842380da28f2210c4210982038c21144218bc614ec2104423810e2b72210cca32dc2329220fc24304f5104e1808276803b178400e4037806e20144c04037806e583429695e50fee0a0201bd5e5001a0a0413f85870b1a266c34e88ba802f123c20f8413002e00da20fc41324a2108a209c6fb0bbe47742f1861d0cd10f3e209922681b305ec0b780cd01b20aea11ac06700d608d21d5c06d060a0f3c04f407d81ea5a9a03ac07500fa0f8a1adcdd3151908a642082292995040612c89250149037e08080de85cf504491c86ce836301b42018965036107e60fc91368173) (q (ReplayFast.packedGroup 6 0x1b415881cd09f6051c39f85df0bc616fc855415f84be3cb405b8f2b02be08447748433086200fc1588f3282bf3c540af80391e56194498183b905161e6477e87c908e211bc260843b04723c9c3378909112108e625686a91e6108460df8239095e08441864239837e057c11c825f1db908e6796815f1e564c0c4618f271e521574798415f84b60ed411c8ee904be3c5417d824d02bd096e00e8f330bc608e4774806d04be3c5417d825b0499097e19a8f3084b70ff41ec8f26849b3cac1608e00847f08ec5e242399e6209040f3422384a60c4c13f82f506c60d9451a95a705a5057e00e8f328117056c04589ee80cb177c11f823900ca0f9c340869f2bda456a032c5df0dfa1abc11c823f0886188404f8125091e1ad41148065001a007413b83e7094a0934035806702e61f5c26e856d23660acc66d88f901ba0ae4111815e849b177c35a86fd084a1abc22186210c32027c00684bb008a0b6c14f82270566127427e4239847e110c310809f024a123c2ef86b504521bf4032800d002624bc05785e304fa270413b824d084a5c1411c89b2849b1b4c19384d6847f027c092848f0bbe2362116c4b72496056c04582f313c508ae37e83e70ded06e612681b904530c0443541b98372087e56c806d010e28e20dcc2f7091e06e4036821f0452021c577422987d608a210fc105043e2932114c105058e087e0d28125025106e66e9835505d60e3c047411181e6021c57a40db8a12402204dc01d11d1005e00b80f301b5005e04d854d0136005c647409b81b633a404d842f00da03cc5278ce3032a118c10f81112e7206e46758f59188904460888ce2843f33a40dc8c4505e203ea0dcc09b037104463888c8e81370bac1808c8f0136036e1c88af0813703ccafe405181ea49f201dc06d00a2177c13f83350075014611e86dd066a01b4006826304b2096c04d8051008a471c39483d70a2e044429b9411232e09b406d41118bbe256a04dc06d0dba1c72028c6dd0bbe0cd400680510d66100c04d940b07ae1ab437f82b51252154c92a882d03c2150204dc33509c6145c2c682bd056a026c16c94c881371b7419a866f1046082c1748b672276026c06840518dba0cd400680510a6e465c986826d02220a5431e80db0a2e0af4006844f0416273c0768c3907825b1206dc63d066a474c08894df0bbe22d4201870509a2113c270821f01b6273a10fc3352826082a098c33500da031c36e87f6818f01b419a85df02620a0205fc325063e0a9c4bf40398072435c19a9132807300e417591330bbe44b488d857329da031c15e4039a26602fc1758e951dba44b419a8039056a177c35485172816446a05fc0bf225900e61529007043e50c41cf911b007225aa10fc2a9226a10ac8908eb9223502fe89985df2236114405f806d07e615cc08981d28417265411f41e596fe2d9c5e1926c8373066407a93888307099c03c4159925e02ba07ec0450ab61c0c3a840bd829a3cba009c0fd0bc602f4118806510d6004c0828373011e04ac2ef808482571d8c10580110082139442d822d09b9004e2f1800f0bbe004c013812a8027178c00785df002604ae43585e3017a023c042cde1075a0e8a009c86b0bc602f4032801301ea0ac43378084802708c4009819925c225d40e788f709ce13aa009c86b0bc602f411885df00ca04ac10f8763041617542f28013057616cc602897904925c34563412b90d6178c05e8231041622ac4b5970d011d03f6118806501fa011412991c728a503f62ef8237102102f623c80fd004e04ac11881250bbe01948e381cf11ee47342728e21045a09ac60282290bc602f4842412b833203d4118806508f203f410591c725c252a207ec5df23e902f62ef806509f647d203ac5e3001d0166012837a801f049438182c70bbe003c8ad83d9120245ec05e806500ea01bc133827112ca51bc337924122e218cc25d80fd26e20ac402c824281fb2404392845b230624fc0fb83a720c1003e032812500de2594163946f059219bcb7d80fd1a62123c007407590d601d207ec6410bbe16f41c1915f21d21d8c80e81fd0a5a147c291852109b21acc98d906280eb04940328965058e0034a3796fb01fa01d40ac812b0d660f8c115818306de0cca095d253216e04aa0acc66f28de17c4920870301d20b242ef917122b649a4485851b07be116a07ed46f2df6490438180e90cde0b24092806512ca0b1c2ef800d01fa37041f181b922e205640f2825f077e21fa12fd46f0cde17c4164841c83cb460c0c341b9a8de5bec09280650e0625941638dc107c604ac433875109b904ae252847d001f490438180e90cde003425285b1001e12b207ec00d01ea00949b880fd0706456c2c08cdb17e103f620883dd01f904960dc83f1246206940798125046e0e1c158915d0a1e0a94953412580ca0fc40d283a900de17542f181b92462177c0f2825f025604140928025121a090c13b412b8372178c1f581e508e603cc9188709001a177c287866f248203a40958cfb072904ae91883f10372178c03283a903ca097c0d2806f238e00342ef84e91b8204aa287c0650a720d3212fc1a524621c242ef8045239a1d44012808f081e37044a589250a1e27020f2c06507e206941f58547008a097c12991cd03ca2494012840e8a8f01941f883eb236603cc2f185df08ae0c8c2ef898b0883) (ReplayFast.packedGroup 6 0xb6e575808705b505a60b483d9125a16ec8b687ef21d105ee44280cf034a03dc1d080f324e212ac0bd8169261a069406780f7074248c424084fe82f70f0435984fc828f033c0d280f70742044c2b28145a4e20694079870505ce19bc6a385e3110a255c25a84aa8227069406780f7074203cc93881130e0a0b9c30e84ab028a06a4442414587aa255a089c2b1019e069407b83a102261aa4279411383520e940d2812906d2090c10b84fe819f069401283a3023a04940898025034a03cc06783e3250222141a88147239a011420e828902f605121a8c11d246105162558145090a0d4427584ae87c705ec08e80f30d961b3438687050a56133429983e3082201148f280d10a7314e41a64533804a15da295c12511090b9e173852b0a6619c22a3c01b091d14de48083b7184d025e04b93108a5b001c00881a50741105e1cf85e30dc1105691384fe87571874182841707561052289d18322e106ae2198d18808f06ac4b58047260506ae1cf81ab12d506c619a81b08a232bb41c744fb839a1442125c335049503362dc80cc89631a0c41040ad80ee02b2139c6d904e5093e2ef824e81d70cd4075446d8b9214721d9c57308d90c7634e87ae83631b7427d413b8c5a36da09cc5130d8504de27284b0817302e41dd85a88173006c05c85a8818b162400dc305018a006c07a944b027603cc28e819925c24efc16385ad05ee0c0417585e507125bcc8b2912a818b03d4a258137027603cc28e804d109e25d40cc92e1058e0bdc0a482310486099c18e93550272221c0d8966503421474aae91571f56457c80e95f3018a07cc83643858bca0e121d4c3b31e8506360c8818d06dd088e07b802a8077177c01d842882db0ea40b6403b848200ea0b6c861044605b2290c5210a39148e2a684fe8a430cd491843ed874a10a21ebc3ed07ad04c65ef964a807700ec098451f8c222c748be864d22dd14762ef80bb0dc113ce2ef8e668177177c27986dd0bbe0cd405d400d8b6e003221ec26109fd097e0a68c008447064c12f400d801a10f2036c06d0445022e036808a84f3003413c422d80da08b21fbc06d07ed1206036848080b3003402c420580da081217cc00d05f10c56036831486530034194422f80da08ba1e7c06d079d135600684d4883f01b420f419780da065a096c06d02591426036856a873700341cd4053801a014a0aac06d02a912c600684b0888b0034222449d801a127225bc06d096d128e03684a289670034259416d80da05b227ec06d10bd02ce00680b2889301b4224436d80da0db2190c06d064113ee03687f6807b003401e4073801a01ca064c00d019113de0369176830f01b40c34353801a0d4a041c06d010503b600680ec86ff01b41bf44f380da310226ec06d09b90fe603683f889d7003428e44e9801a13ca191c06d064513860069206892b003424a44d980da268a26bc06d175d13460068742895f01b43b3419b801a066a1f0c06d07c111c6036876a88df01b4925445b80da2e52228c06d11b90d36036834c889f0034589444380da267221dc06d146d10de0069114883b01b48e34403801a1db2034c00d00d1100600686d087fb00346f543f3801a37121ebc00d10fd0f5600685b4877f003443743a980da13da1d3c00d0fad0e8e036859087430034363439580da556a1c8c00d09ad008e0068022871f01b44fc438780da27621bdc06d13fd0dce0368a1486df01b450b435580da284219bc06d14350cce0368a2e866301b44fe432780da277218fc06d143d0c4e0368a02861b01b452d42fb80da295a170c06d14750b6e0368a4a85b301b451c42d380da294a168c06d14010b2e0368a04859301b453342c180da289a14ac06d14c9069e03681a6851701b4522428580da281a140c06d13d909fe0368a2284fb01b4506427b80da278a136c06d13bd097e03689ee84b701b453a424d80da29da11fc06d144108e60368a3e846f01b4521421380da291a108c06d13d507be03689e6836701b44fa41ad80da29ba0cfc06d149105660368a40825700e4100815e8233273c16540bd803a06b204dcee3003a026c79181ef1ded026e829827a80df026c373406590ca0e8a021c31f035d003e7cf83a1075a3e82001c06d000608dc0268387074a06940078281047e1002007c003009a0e1c0d283a5119a003c11b8043054e4a9c28d8443047610dc026806d00de471c27d947f004e08dc00685e50baa1cac31187f30d3e019404780af07aa06cc4a88bb70b0101960368331210a1a5c452814d1f3d010e001804d070e069446683a5081e17542f2804d002610dc007806d09f608dc021812b02ee270416880bd03d1010e026872b057610dc0078027239a010c036806f09f651fc11b81cd033e01947659667050901960268027239a010c036806f046e3fac1ea87ef011e14645678330801f003c2f18212801f01340368027239a010411b861b001e0cda001c159023a0e9408c806d004e08dc15882a5039a47340208065066e09fc11f86d90daa053c301800307f2100a032c43702b208ec08e8125046e01b408982a505c213ec1588065074a03d4013866f0a1e04741d2811901ea044c84283d5089a17f4001830921a9056608e83a500da044c11b82b1243a19bc14082a50026049417089c102b1019608e83a500da0844158921d0cde01941404211846e))) (q (ReplayFast.packedGroup 6 0x3c04291b30b5e03441e584ed0af60b9c418882281a316bc00791b30012006448685e32cd2208a045c2c701e6083a042c1a901160fc42f18037236601d42ef848f00ce02141db80d102a20f7c13483ff00ea022c1f88085006e178c247839f00ce127408691b301a205441ef848900d610dc2ef955d1b5603f40fe81332c22059c38583e90975059e4e08207028f4004781803e82670acc92a8273045503f6045807507e2021403383b7006e178c24791b301a205441ef82690bbe2fec8ba40d1891e05dc1f8818d00aa177c07e815501a104362ef8ffb092e4de2068c45701a1022e01b800f2366022a068c9411652112c58f4047808e116c043835a8117177c0e24085806e46cc2494037809a46cc0428037078e57b41e4946d02660c9400c81a90f46123c09282710bbe034408687032da617b4256808b0a262b3a086c271024a034424784a5049e397428f80631a2234746538167160903461dd800e819f06d48bd40378352178c04285df04ce003c1cf80ad006e47ec06780d119f611f42b681e9029a1f42067c5df21b100de0428271236651d413385e3019e17942478037021a0a9c0c18538821b123c09285df103a12b40454037891e177c01b881d0a6a029a01bc48f004e0a9c28d81470d02093c01b85390212138408683c50045051e247843b014e273c17982f1050e4a9c1d440cf891e04942ef866f2da60ac4256808b159e45c42198fc08117177c89740858352238447b8027091e073c27283cb002212740c382c300c501d62ef80751022021404582310352023e2f188f70cdd021603a8229011611e42478084811701d42ef804d102101d6118886d04d601d48d983e70462494ca28868d07d60e143128013060a08c400d820f08de05b425b85492986022a03ad1b307ce003c1188074810b08c4116407585d6027a023c37b1ba60a12009c1a9001f177c2de8055083a000c0238013001e43a40688ffb049631c4737910321c60b6c3e181b908ae179425d400f8452011c03a80130a8e003c0038003083a023c042845104ce17942f1845b0bbe0f7ca4e8303019e150c80e40cf8bbe39bc8bd81fd1365021602a8547008e04940098075011e021420e8003001e001c01280cf05e6119c0a886f902da132c3f3879104ce051c1a6838706be275c198414788722bb2067c0cf02ee021c19b40cf84de049406789d704ce178c9f383de819f09bc06786fd082e0f7c13382bd063a0c0a067d5a524d902160238075024a151c00780250006021462780cf05e6275cb0040cf93ae0502042c047024a01d42a384d705e60fdc02ec0871519011e2ef805d22ae178c8af83ad0a8e003c02e85e30006009402382c7060206e444385df203a457c175904f03e63eac8ab80850546030e8228551018610cc0fa408585d6413c0f8912a80bb011c16383dd0fc60c042a3800f000e000c2f2808502fe25f402e4047822e0c042a3800f000e000c20e85df0e120fac94085e3019e099c0e48cfb02f646cc1e4849b08fa0c941cc81af008e051a0e4c5df0bc6457c8ab83ad019e099c2a3820e819f178c2a3800f0bbe000c384928107d600941ca84130fc608c467d901d22ae033c2ef8fab08664de2067c5df0882455a020c0930169003e2f18229239a010400782c705120e0c0e480850ada212c06780750bbe000caae8045083a10b428c850f210a07a424b904f04be4a620e4d1cd0082000c022805c819f003c16391cd00820e0c02280030fc60c0402e80859a12212a02ec5df04861372007d1cd0082000c2ef8709024a033c3f185d5010a104c007824305760bdc246400f824a02142098231239a01043f183eb0e124a0467d8003019e177c022828900ba0cfc4d9800f029a1c6202ec0030bbe55742de82a3203a3eac8af81c9100e1d4c822873b00ba462a042c003019e0a24133820f0bbe0cfc042874d001d0e0e2d68382875f25a40af81ff00710ea60438abc8747038c57142e385c6465a1bcc565106e00e21a8c5930a290bee0f7816705f50b9eb34955904c108f611e809e85b7267c881424b8a5e03aa119c557045209da0e9c1d30a39080624e90e883a7035c48841c58486027a075cf2101a203acb6e82411e42034407596dd0462074c79180af08623b9c9bc83ad038a3c7a0e9cf1d1e42145c07584691e3106d67aa820101a103b630a80ec806b051405d839f03a608cc157824b076a0aac89c80351ac640748b08431239e06d43ce80890eaa505a125c0bb22c20e7c260915f0c92473ca4c84a08467051405d811d1e85074e05d9156828b033c06b814503a60cd40c2811283a7035c08a8145019e05ec19a81a50466074c8b883af1ea908ceb398527046612e20e9c5272cca05a20bdc1a50d9215ec94081699452074cb548188828b035c08a80cf034a03cc180804d02d206140a24169866a4474897846b028f090c1074145809a0cd40a28309159a32741258434828b0abc026833514be01c44208435178504a66aa882282270ea48af40d781ee033c93881a501e62724094923903820e84089967308e64a1494083f91b161b340a280af01ae3c741d7837905b5035e2d280d712ad05163f78c47028a208c36780d71c0e38ea0a2cdfb09be034a089c0cf0352033c0d280f70742044c0a281c1025249c40798885028e05ec90c8919290605a44118c470e3e) (q (ReplayFast.packedGroup 6 0x123c1588dc104de146c11d8129003a08b46ea8687029e029c2fa80390fde07dc1ce406391ee0166031804d021a48c4042818702a2018c0868233243a0134033804900b2125c1a781f71ed9016602681a3013a05cc013836905fe01648394085809a123a031c063009a184c43980bb077614d458280870529018e026823b040e018c3d589230575018e43982070f5602ec08288fb2522152c0e683e902521eac47d81e100c608ec15b94d51d72021425642078476047403382a50176073424e8567051e04a40b982071a8e00dcb2f822c840f019c013811d051e04a40b9856d074e1274152852501ea02ec103915b0a5e12ac2df95270dfe111c88e843f22da499a103c067051e127405d82a5039a159c1038046851f019c24e80bb023a48c4af28c5522b508fe118810c8143044411f8549014109f610c885c82230b4c139811119cd09d6122812884e71304061424986020e92059c0b3091e0eac5498137810e09f2059c48f016604dc54040b3891e02cc9a4845a816702cc5b78137891e02cc0b6869101f6132412489cf0252076426a93ae8167123c1f280b3150a021c18940b38e0a04dc27a84e70c2e02ca09bc2710d2259cc24784ab0e0a069419d827504e619c49ed8137077605e448b4275877e13a2139c62f0db2123c22d80fb0b421a4438284e504ea09ca145c087150109d612484b3139d09ce07d962d264e0e1a138c1a50c621f62135c3fb01f5003e007837880db003c0364017801e005a134c00f09010816007820484cf003c18a425f801e10ba12dc00f079d03ee00780fa8143003c0504251801e14220ebc00f03ad093e0078448849b003c1f7424b801e15c211fc00f09b504f6007813c845b003c282422b801e0e5a09cc00f027108a60078756841f003c69c420d801e1972103c00f095d07d6007856283bb003c89141db801e236a0eac00f11a1072600788a8838b003c56941b9801e07520dac00f2a6506be007958a8353003c58d418d801e244a0c1c00f28ed05fe007870e82f7003c64c4171801e0a2a0b5c00f15c9059e0078cc082cb003c65d415b801e316a0aac00f1969054e007825a829b003c1264141801e08fa099c00f156d04960078cac821f003c44240fd801e330a076c00f1a01013e00786a901fa013c076849b28a23844130841f009a03b4918800f01fa013c076849b1c22514421e40ed801e043c076858b07ba0f64370801d0fc60ef2087c00f02660494087858b07b21b8400e83bd06520aca099c00f024a043c076858b07ba0f6400e804f01fa1064354861d04ea04cc154814102a61d642bf815502e211340ad80af225215847dd814d1149056e22b835c82ab062416e859482a7003c20a414184c6509c1214133824a03b49bb95e50253003c27f4125801e10a4007858b07b2013caf2800f05460c8414792ac8227003c0b2410f801e03b42c583d9009e1a7c08796a50641043e007858b009e08ec913921909fd03b6007816f02f211ac35486a50b1628a402783dd03b608cc121810f009a200427f404f801e1a9434f84bd073603f42cb84190c3a013c24f827503ba4f54708858b0786044c07682b305aa49cc03e863e81db35e40a980ec82270134158823510d1013e352869f097a0e6c087804f07ca044c026800300e9044e352869f097a0e6c087804f01fa165c3548419287649a41218112809f003c267849b0c3a1aa407e841928764a84352869f097a0e6c44283b305be013c93983bc8227003c35486a50d3e12f407e841928760e6c087861d25420f940898527041d044e0078e4907d9043e0078b2f0b150436007842881fb003c1ed959d0936162a068c00f0a45030e00786e0815b003c9dc850c810b0e442c08dca808f003c2c540438a3648ec31182a7255900de182866e8037043c1ae4013894e1612007c0370026003c056801a8027006c2ef80130bc603448af8037009a0c14021901d03e60bdc83393e704ce096411a84b6808721cc1f8839f006e0bdc180804d0bc6004c2ef85bd0bca034408e804722be44748ad901d0546201c0428e4927ce12ec14f826704a6378c02140858026177c7d58037009a4074061808481a3006c01b80ad809a178c00985df0599011e04285e30026177c8af864922c1006e01b830105d6006c1f88873008d023e0a28c268037178c2ef800f0026044c01b801b064502162ef801322ad01d606b8126806f06a401b8267091e0494114816d001e0f9c1dd80550026177c874915f22ae456c328806b00ce01d413781fd03ee407411d911d010a21240a084d9184a02d43978731241e1f8416786b90df2094460d4085895251d40534075ada612b201bc22904ee003c1dd848f0026177c03a8253006e4474b69808f07be092203ac229001e0eec247801302aa177c874915f22ae44743288bcf041a076492a40378bbe43a48af91570ca212da009c03707ce004c182803707d60f9c03a80d1010a00dc1f385e301a20f640078317006e0f9c1f5807505d602b2042c2eb0109034601b83e707b20f74026800f0bbe099c2f281290372088c1218fc310960c6c14b8f532866014a056c3010036056c22140858602532a01bd1b3006e177c1218084811701ac0338437015a1f8a042c08500ea022c1f8830101fa03441b740fd85d6374c1aa80d182b6484c0b5408b81160344209808481a3) (ReplayFast.packedGroup 6 0x122c20d939b0ade0ed41c5807722e245ec7aa83cb004619240ff8e5d005240ca01ec107034a50fc1c5854f01ee00f41e28168803f041c95f81a507ca309c00f808b00d6028c011841b0dda50fa071c011006a01e408380f3001611b405680e50a5e457c2a280c881ab021c0b54035a9ae59cc138853708fa00d203fc08715d1004606a807f034a1c14005846d015a004407f80e30206000c29784bf060a1d4422b410381fe04a40869653034a1c14005846d01ca0604081853120ee1264116827d0d0a0efc16640ff82f204fc0a1827901cb30d401a92d481c7002c23680d50252097436a86d900fe069424c81890e42040c07284e70bea49241158421006a5a72008c00b08da0354094810d00fe1c141f296732ca60694242847d090646cc33380e30db2097441f818900220394924801d22da1082072c52f022e322a071c42504c2055c07180030b1d038e1de86611391035606a80f300160f9437780ad0a8a043409480e301be170c3fd880b126a3a1c043833281c71bbc2a28ae915be2b6c56e86271abe1164305946081bf021c0cf40d581e603260b580c7810e05c204bc677012d02b606380ad1501031e043837a815b21cc05640b5866a074a030c061080d02b6139837b01c60a2a053c605006d02964698128812b055412f81250702056a044c17f0db5021611f8301074a08fa03dc64100f501c6180810c800f001c0428070800f001c118810d009a48c2042c231044d001e28e8085102208c40868007232e000c8f14085ad16001e0038231008e1acc1194009808a009413c91cc800f002411880c71216001c1568810800f0214118810d0012242c038851b28060a9c00395e51c0e39741f981ea80e308c403840858462031c48588110462043427b8094801308c404481e7011208c4026810d24b208c4044810d0012013448580c707a607e40e784e509c6021411982590d960d9c05281df01aa4caa052c231021a1c0427b8367018e242c0f580a5002228a41e69475225e45ec325832e801308c4044823304b20434001890b000e002401480a706ce02b40f582bb09da2f343d840ad8462091c08640a7811208c4086809583460bfa042c085011308c44858071818e2042030c8451005015e920801d1009010602b8040800b10343ca837508161024002404f804e03aa006c2450465002e942800d0016126c0a283e5006a384467d830e801b002c9428145099e48c4030869f0562027407b813900e21eb4008804f24120032038c04f2471018601995270b7e002c0a2923100c20a94001932b0a5a272483b822c80c3002c01986ff0d5601c40a292310bfe0704027c329030500ce00580bb028900666d2803300c1002e044800b00320a8c08984b1243204a200cc1130112002c942815d009e013400c8231066a557480e9157283e457a00cc08900164a1419a804d0486459424d96f3099e14048ca9219049d002e942849b012a4a1404482f724320c1419a849b099e1bfc9ea80710d56549c1c4867f001600641e680ad057e44748af91610c92499a044c089024e000c15e409583c61eaa044c619250a1a7c91884cf011202744318127003e000c03582b309f204a2044d285009e133c08780c901ca1062006c6ff08a62162001c00d000501ee2a4826a808708ec021407982ce01fc65e81970dea01ec662836b15ce4eac3ed87dd0efa4834405807918ba029c0f6407980f2059c60d807b198a01fc65e836b15ce48bc9d5407b80f6214c573407f81e62b9c03dc087042501e61098e8701122f82031c5a32921009e1cf802700b202ec1dd93cd0f3a1d548818de521b1016600680bb1ff5009e24b80bb00ce0802006c39f0176016400682ad0562125c86c81e9003a47ec8fb400d80c6016428d82ad01760034320818705623704013840f00f24a9c492810526560fcc09a81a50806099c13c80df05ca013ca09402780b20074031823b004e0ab41588dc1030e019c2078525037648c413195e503460a1c20091fd0ade01fc04a86c900b20ac4156848f00ce0034320851b004e0edc2d382671b9617d42568495016a086c07f807b160102560dd8059055a068c8fe86c90562103c03180271b8208ec033840100fe15bc0c38263050e57949188525091e007400686410a3602541db85a704ce372c2fa84ad034e125410d837e812b01641568063091e06ec91882632bca068c013806705623704200840f047601fc04a8046816b19441e882c4812b06540c38059055a0a1c00e800d0c8201541e084a9027a1f8439880b5012a1bac288846301fd06ee02c82ad001a19042478538830f0a9c02c400d80b20a9c00640ffa0e207dc8b7400d830e016415882ad004e018c006823b00ce1534137848f04c60a1c4ac801d2462146c07f84ef0bea0be41288f6f03ee0f420c3c00d00b20ab40d191fd0d9a1b2c031923106a103fe02c82ad001a1534af28aae801b016401380630a360ab405d800d00f24a1c95394d503764cac2228623009e4d9a006c05905620ab424780670a36003497188b1257e03fc13788a51c8a1fbc2838341250a086c22a8c4e81ff018c02c82b1055a103c43e883525c622c495f84ed00ce123c1d580b3053213a402c80bb1306061c8979579087645c4043845501fd061e567912e801b016415682b11b82061c094800d0459061e02c82ad00c6)))) (q (q (ReplayFast.packedGroup 6 0x8bc9a4851d21fe0bb43488ac10d26052a031c51d21fe018c00284f1067a4d2454382f31609018e6aa851d21fe068c8fe86cb00fe47940318b8d1a2a0bc4624407f803a001c12582bd01ea1b8c1318373010e05da031c0bb21fe097c29d807f04c61bac03182cb05820bc414a407f83aa068c00e81e704660af42a0892106d207640c4407d84be345cb0d82c880f706d411d882904c101d60a280c280431214a1c4001873e0044010808f00220e7c0108003000203cc00592290252043400280752b4a085405a824280eb00441cf8021000209bc6aa833f004a244419a800e80430e7c0088145004100f611d82531dc5008603c8005021a04a4000801101e6002c0108335007a569410a805b809a090a01ec021000209bc1cf8d55007a01341d7403d80f2008419a800104de0e7c007c003021a3554007803f00ee06aa010c079000a0434094800104de0044079800b073e355401095a506b23a1c10a85fd007a016c19c8d271a3a314469482ed21dd016e5868b05114a43bc588403d873e028419c81c88043000400880f3073e355401c83fb0392021c0a94001802248a403d801101e6002c1cf8d5502520434002805b00ea00840008387032600f44e78359114a24ea01ec19308fd0006010839f1aaa004402d807b007200141798129021a01d4379834500f603cc005803d00fa10ec1ac8e8704da0a04314867700fe058404086550002204c2d0877703de4f240e8825a8103182c1f0407f8c52001417986f3068a250c63f81d10f0e096c06585a105f501f61798946807b001417980f3001606cc1498465160d00861cf8d55002204a402d8075000a1bcc03d80f30016063c01e833900fa0bcc4a180e703a21e343ff8021010e10ec12d830c80fb001419c800b026d01d600286f300f603cc00580fb040a0bcc1b089430f161e3c0e888150e6601d4146807f00fa03b203fc00504b6071401c407585e6002c03e814c80b70014379807b002203cc005807501f6081402d82f306c205343c5881500fb058c12f4075800a004403a82eb00fa015403d80f300160e7c0a28c2700fe0d2407882110c4e1d0203fc45f035a084419c818f08fd01f602a8005034a03cc1cf805b0526117c0a287bb118901d602a8011073e01d201ec07b007901e61cf824880c32cdc1318b468083022c15e403d873e355401c40178b2608ca008c39f0185001604a8011032a02f40dc800500f200f412f846108aa005c092848702f60b3c3f0873123f2015403e80d4807b02540088195017a01e4020803d00fd010604a80bd000a01e40208ca908aa09cc658807d0c62041c438404180f202540088195007b5b841fa853b014d00460028095002208e422a8422802301e404a8005007a0b640088487008d00f62308422800b02f4002803d0022129c28e9170800b02540dc8011007a001426187e10ffe1f7440587db0f9e067c0ac8677047e0d5405180790a3a1714ae386950252168429d860505c2455ca2893b3244e0ccc46995ad009a25fa002c0a3007a0254b2587db0f9e001465c93b3216e317a002c0a3012a018401e8011047e00145ed964b0fc21ffc2038c972b8e14ec28e915728a2090c00186b6800b02b405180952c961f843ff8093032a1cc40208061240616742cf83f52c961f6c3e7839f0102253c002842b12d9028e01e80fd02aa02540b88195269a1f6c3e793b3216e056a049c53f0b8500f600880c30126015404a81b900221474439816d007a132c3f087ff010e05ac574840715b6571c29d86b722ad00f601e827a8127025406f80ad00220324094806110e60e7c0dc933b032a14740b58adb15d22224b2581310fc2024c3ff85c324060fd429f853d0b3a028c1ec913f0fe21d1c8d48609186d037e04a81b9033e04a403c8095047e0d5474383330cf205c4a8087dd2b8e202c29d80a70d290326043803d833e08fc1aa8171029202549b5803d0875031e4698ee2817b0eac03c40958022025400883a280f3004403c83a3002201e404ac087046d01e604a86f500c202b405e80790426065c6538cb7259a1f6c9a587a90f9e306c0638105019232bc4138c5d01be326c05588e510762b9a06fd2cd0fb61ea499440c984263f2c765891b1935031e0568095017a329c0cb86f5042601e465b92cd2696306c3ed87cf0f521f7c3df8c3f019232bc06393291935031e03c8cb700c202ac9cb80e1018e1b2c0d0888f0cee19eca28816f198a495462e40c988aa0822063c0e1080a11d205ec0bd015a025421184630a8a571a05ec095015a1514b7040a38a3a1acc1db8f42812f02f44504095812a031c0b5806101ea01f4083806b00ce25d41a94095818e05ac008816502e2065411f81d7012e04a49d888530129025e0b381250c4e031c0b5825f002205940b8819501fa3a8c07a819905d64e240c6408babfe0aca03bc0030149018600880c2807b3a1c0944011802203cc10f80f306e22b740438422806b0434a358128802303cc01a8011001602b41f280c9007a01846628cb70426025c64d406181be38544018785010e47fc0ac403d82d62ba456d806115c100d6005801101e6131a014c1f10579007e2ac83bf029e4cda008c011257e0694005846d015a007c90480030a5e01ac0338457074e0404094401f802200d403c81a507ca002c23680ad01c6007c08e803d08fa) (q (ReplayFast.packedGroup 6 0x48f441a826f037e088c12182170a1a062c0d28e6b008e1e2c3c380790ef200ba01dc029037e0ad415982430012022c13188d304aa095c10b8219085a4b54044839b01de153c1c6805280634b3c171402f8bf20d1413794191b9e00bc0188193279203e45a4812f14f900de004803b006e03aa03cc00907b23d0a034c39f00e900ee00481fd03f63d5a01bc1ff220500a601b801d00d200240df803b00f20cd41508029010208c40038085047e0e7c1b682f506c60d9403f81d504aa095c18c82650a16062411080a6810300dc00e8079054206fc01d8029011a0c1403cc037003a06fc0348009013e48e40408079003e025203cc01d00f23552040c037003a002404f81c10a3a030c00f80810b7e025c6554081806e00ec034801d037e0af4004809f04c60a440e080c3003e147407a88d3001206fc16b867d24d500ee01b801d00d206fc01d83350542358c18082f7060a02e4002810d03aa0c2ca06829d0f5603045ad8a8727f60cac01f403b806e00740348009037e00ec04f92390102355404ac1d501760c2c2a0408184c60074059807980ae04ec9d78540807700dc00e81bf057a03d414180090522027c8f181c1000a01e41a3803b012e273c040403b8a3a52fc655835d0ac200ea03cc005075602cc03c88510726118414d407987561534b29803a806f002401b8231047e0c0404f4037806e01c40df803705420a8c03c8029060a0236000937880f301a41318005006e06fc15182a105d6002407d82f7060a16a4000808d0f562de41658a87077a0ddc90a887b00f22e1c195825b16b5023606e80991d0e503201bc009013e002401b82a9024d020e0028efb012a580201dc119000900de0348009037e0af43378001006e123c07b923926f200ec01e8fa9124610c4213871f03fa45aa01dc66f0002098c002803b04de082c42b8529077a465c041940d1df60bbc38f4083842a06f201bc1bf00d20024148848f0382147442b80c70cde00041318009037e082c64e83bd11a600da03fc009037e0c44391946480f300240df9619267901a60348301025101a60348129046614840df82430ef601e492d805d001206fc782407980d204a41198009037e068c3238ee300b901a6094800923c5017e0048126809f075400f81da806f18ec13e844e804b0b44062805e8013013c07a8037004a002403480670142060c05d849d124248642b683a70956456a034c04f023a00dc1d2810c806f013c08e80cb009e06fc194852f009e00240a28037000202c48274037823a00dc094404f809e0c04086804f001201e4045806700d60c0417b8335037e0edc0348047001603cc2c791b3042a0232034c0ab0d661f8c1d3914300d101e60278305018a0024057404f809e01e400481831b82103c05d839f037e068c2b7809d28620ae48b2404f80fe48c402a8079009e002407981a510c602cc29c407f80f2002404780b3011614bc1cf8055009e02ec1378083008e08c40df807f0ca202d203fc08b0176234c047800500aa013c059826f05de022c27880bb00fe096c13c912902123bea03cc0c9001203340428079164d033608680c9818603cc2978009037e0194057c001064501960d282bd0e0a594c30f840f013a015c30d804101d20872022c305003d0026297800900ca033406b8065008a032411f94170ea61e6c00481a5015e043424b840f26f20ee425f80012206070c0d8400980ca011405780c9047e1474a0b87530f36002424b83b92205002628e8065019a124420e81bf0012115a022c065019204a408680cd016200dc24881bf00ae103c9d780d1008a070c28e88d281a31cb4020403789221074012892100120a2401b827d07ad0336064810d00ca08fc02a839f00ce013c36e81fd0a5e02d424e915e80cb0cd406481bf021a090c1828001019204a408e833504a6033415d801d00c903360648305000206fc08e823f0546042c9bc40cb811e0e92064c301245203241d2808f009211da064c3010a4214bc0df8456817b04a4469810c80cb01949bc80b503e63dc4219907480cb06fc03240b5a6f23f142199174816304a400082e8815b098c00b408f8006023c19483e8814f00ac1fe40a3848a0062045c08b0251028613b808b846601762c99229002e03ec02e808b09a60e1a045d22900ba005c0c8860d01f50176142859300b9005e00b808a812b0bbc38840178252005c068827f0466164c0438ab8802f04a404a8141010e005c0994095812a151411981290b26028418f80871569028609485932dc20c9c0c892ed244502569148128812706ac01f408f8006068c8fe809d074a09e419491870081022e094808b1686023c53d800b168e03ec183826f00020d2c59d8b410dd6182c1ab83e51679023e043838e811704a4375838f032a03ec2a6921904de2d1c30583f4803f153400f8128810349b41c9401f8776027c1318057003e20840458c81003a0eac002853b091e31540408e2f162e10ecb7081a881170eec04f801d056a08ec6a38555016229aa00fc3bb013e00746a38057190215542ac808b0176033400f84a30aa5022e04f82631a8e015c05d82a511a6090c23d824f236654441f2808b024602ca045c3ab190a235c05b8ace8103052c117407f84d204a2031c54f024d014600e869100c61534002807f10a214bc028407f80fe562400180b680ff) (ReplayFast.packedGroup 6 0x2fac000c009001e0e940048017000200546aa800f00320904002801d001600bc881401d800a005c000801500123554001800f016e0064120811121b20c2419c82fd19ae010c107941c802f0054001800f016e006411d824100120eac2a68275003a01b400b90d9061248e405f401d802a153413a80190006003c004806d002e089200cc00f001200641d280b08033007400a81cb0006003c05b823b001215341d5800504ea01b400b801f0032079200fc11105da04ac2f48ad10611007600a8003001e0024000801d01ae5a4a00ec009002a000c11d80010a9a09d4007806d002e4c0c00283ab016e007c1768021003a274419c832d1575008600a800300024a1c1529692803f002400a80030476000413a93030756003c05b89cf003b00dc2fe84a729ae012c1d84015802a002403a4019834a1c141d0861b0a5a1d4402f4015801e00742a68275003214740048047024e103c2488077002a034200ec00f00120e940048001001e0af400e8019000a02c401780328033003c004800b245203cc13a8005057a0074032800100b6044401980290672083a007c335001e0614004c0190776006400e8021015a006400492310b2657940d19209009e007c29d84ad01a6014444b807c804300641dd80090032007c010824b035e08b413a806c8043002413a806d0032049c07b858f006200b4031842d02e900261808019077609d4004802100320aac07780f7007601641da80528043002415586dd0179002600c80b90012011400c400980320574026800903aa1b746b1800505d60e7c17b931f247a0aec12f8021031606940fa878b0f1e1d748f58023002a0a74060803508e24b348a24035a53600fa011c53b03a2025c0118850804302a400a87bc803300d400c80030651006600c802124621b740d180ad00ba47f436586cd06a2033a01ac021006a023c00c4035824e008636e800e8033006436e800f0cde0084158802100321b74007866f0c0a02cc19482a9077a026c94391968043006436e800f2da6123c02b8127081e000c13a82b3006a008403488f88043000c1cf8021007a2b3a00cc6dd00310176122805c802f01ec00b406d8242005a034c8d3002d0026004837c80bf09a400b405b85d2005a02cc12d002d0126024801680ab00240be404b8096005a023c173002d00f600485028077248400b40379d0e005a01ad3af002d00ce0048ff88063085c00b402d84a6005a015c009205d00a60048ff2804b002481340238012080a00dc0092051006600c8003077a003c91c89c9024e0d0c11d848f0036001409482b1054a03bc41a8023033600c491a822d189e549c012926c8033003c00d81290032002419482b30b1e234c10b82790212037428187ee804b001446589ce803304a4122839f11a60064004800f024e03bc07b9239025205cc24788d30b1e3b8c13e8015042e09bc4e7854f00a605f41c6839a8037002400d823b0396003c02c81290242049c91c83bd01de066c0238023a4e214b445792490459006e004800f1ff204a402c80eb073e163c469803d00363f3200cd619003100560868129042a0c9436a8034801f00240269029001e0c0400a830504de0004094800501f6047408682f700aa0134175802300ee03145a682d10326226c3c5878f0ef21ccc8fc8b7704b632745ac8091001200e406d803f220a4a6a011c00f0602005408f8129009a0434096806b00ce008c1828001023a090c4398219042a09543f1850101b200844e7800b0c4213441ae4021801200e406d8146802b04340078015001201347779027048601b47e9801b060a000200dc0a30251005600a800f0036008418295f28043006c157800b01ea00240268305000209bc5e188f2803700940268243025201b410b82550042153c1d5801a804b002c02682430252008600482af009a085418280f504de273c4794015821a16a4094800f060a09bc00082f7009a0914002824311a6085410b80150032020cb008463206d0066004803902be00647e74015834a00ac286400f80e20c04004802500520c14000804d05d6047400281292aba016c10a82550fc60054019800f00420a8c01680370a06222c80e4037a1e6097a010c00905761ac4010901c806708d4079802f9ba608a2007c04d004a0c14000811d2aba00a4094805b002a09543f182150bf6003c0ee82a30059005600481b7204e00547b3400f8002036413c8309001d00b6004803f1fda024c96d402985ee013446993e6804b013402d806d178d00260128335005200240df8521017608f409482b50a3a00cc28b8469066a13cc087806f0b9500960168025005206fc00e82b4805b0094004809f005e00dc07a80f700d2022c0df82430012009491c82312aba00a41318835042e018c016941902be273c64e95cb09f600ea01bc025006d00be02f802580e2009418281bf048601b40178d550052057415d81bf048601b400483010236045411180ef02521e5c01181c702e900be00481bf178d009600481bf004a00bc07b80ef060a0c040c28129021a02940968921049a014a017c025022a046c00481bf2aba01a4017823101ee03bc1808243014a04a43cb825500a6153ca11802d28323d0a017c02501ea0542012c029004a057415d402585d600240df955d05ee0c141808001047e0014094810d004a16a41de80290012))) (q (ReplayFast.packedGroup 3 0x68c04e8047001a00240058279004e004420783e90ade004c0078014802700bc2a282f1005a0092008c019008e007c00180f50ada01240a18012801f006400f81a3013a000c1f4808700520674020400b803e000c010801d0049002600c801f000600bc000801700c209bc0ca80550c0a0fd2002c019003e00bc000800f008e00340088009000a1514013806b00ce0bc400584c500e6008c01c400d8a9a0062000c001001900be00081d6805b000422e4029800205da011c00117950086000820c803f000404f401d800224ba00cc0010219005e0008940802b000419b400f80022cc2005c001177d00260008c0a800b) (q (ReplayFast.packedGroup 1 0x4042801f0776001c042801f004e000c28e800d08ae147413780050ca200aa002c51d00350006000852f003d000600c92190032007c0018001000a) (ReplayFast.packedGroup 0 0x6418080192462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37534 : (runProg 6 (evenMask 217) (s37534,get4 s37534 0) p37534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h34 h38 h70 h76 h84 h88 h90 h94 h98 h102 h104 h106 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u37 := (R u38 (R u34 (R u6 Z1931 6) 34) 38)
  have u40 := (R u38 (R u34 (R u6 Z1937 6) 34) 38)
  have u46 := (R u38 (R u34 (R u6 Z1942 6) 34) 38)
  have u54 := (R u38 (R u34 (R u6 Z1943 6) 34) 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37534 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7242 u94 94),(R u1 Z9 1)⟩,⟨Z990,(R Z4774 u84 84),Z990,Z990⟩,⟨(R u104 Z2081 104),Z5404,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2958 113),(R Z6344 u54 54),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 (R u6 Z251 6) 38),Z4138,(R Z7421 u54 54),(R u38 (R u6 Z251 6) 38)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5062 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2328,Z5703,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R (R Z6611 u37 37) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4296,(R Z7684 u46 46),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5174 u106 106),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2540 113),Z5836,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z6775 u46 46),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4542,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u33 33),(R Z5274 u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2750,Z6158,Z2750,Z2750⟩,⟨Z3602,(R Z7110 u37 37),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7278 u108 108),(R u65 Z32 65)⟩,⟨Z1063,Z4810,Z1063,Z1063⟩,⟨(R Z2133 u106 106),Z5471,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3009 90),Z6448,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R Z7488 u54 54),(R u79 Z335 79)⟩,⟨(R u90 Z1317 90),(R Z5081 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2390,(R Z5733 u106 106),Z2390,Z2390⟩,⟨Z3211,(R Z6667 u54 54),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z612 76),Z4354,(R Z7720 u94 94),(R u76 Z612 76)⟩,⟨(R Z1495 u94 94),(R Z5195 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),Z5857,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z6827 u54 54),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4628,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u34 Z1820 34),(R Z5305 u84 84),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u63 Z2814 63),(R Z6202 u37 37),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7142,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u84 84),(R Z7324 u37 37),(R u65 Z115 65)⟩,⟨(R u88 Z1115 88),Z4854,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2212,Z5607,Z2212,Z2212⟩,⟨Z3071,(R Z6498 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4214 u84 84),(R (R Z7623 u46 46) u108 108),Z406⟩,⟨Z1343,(R Z5120 u106 106),Z1343,Z1343⟩,⟨Z2454,Z5750,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R (R Z6695 u46 46) u54 54),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4454,(R Z7791 u46 46),(R u79 Z658 79)⟩,⟨(R Z1525 u26 26),(R Z5217 u84 84),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2662,Z5982,Z2662,Z2662⟩,⟨Z3452,(R Z6860 u37 37),Z3452,Z3452⟩⟩,⟨⟨Z877,Z4688,Z877,Z877⟩,⟨Z1912,Z5350,Z1912,Z1912⟩,⟨(R (R Z2881 u24 24) u54 54),Z6232,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3721,(R (R Z7168 u46 46) u54 54),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4030,(R Z7366 u46 46),(R (R Z165 u2 2) u12 12)⟩,⟨Z1181,(R Z4885 u106 106),Z1181,Z1181⟩,⟨Z2253,(R Z5665 u106 106),Z2253,Z2253⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4252 u84 84),Z7657,Z459⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5781,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3261 127),Z6747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4506,(R (R Z7817 u37 37) u54 54),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5255 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2696 u84 84),(R Z6023 u54 54),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R Z7045 u37 37),Z3517,Z3517⟩⟩,⟨⟨Z961,Z4756,Z961,Z961⟩,⟨(R u104 Z2010 104),Z5371,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2903 88),Z6282,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3761,Z7196,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R (R Z7246 u54 54) u94 94),(R u65 Z20 65)⟩,⟨Z1023,(R Z4781 u84 84),Z1023,Z1023⟩,⟨Z2089,Z5412,Z2089,Z2089⟩,⟨Z2971,Z6414,Z2971,Z2971⟩⟩,⟨⟨(R u38 (R u6 Z263 6) 38),Z4145,(R Z7430 u46 46),(R u38 (R u6 Z263 6) 38)⟩,⟨(R Z1256 u26 26),(R Z5067 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2338,(R Z5710 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6619 u37 37),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4306,(R (R Z7697 u37 37) u94 94),(R u79 Z550 79)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z5841 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R Z6782 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z5290 u84 84),Z1799,Z1799⟩,⟨Z2790,Z6166,Z2790,Z2790⟩,⟨Z3615,Z7115,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R (R Z7285 u54 54) u108 108),(R u65 Z69 65)⟩,⟨Z1071,Z4832,Z1071,Z1071⟩,⟨Z2140,(R Z5488 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4182,(R Z7579 u94 94),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),Z5085,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2398 u102 102),(R Z5737 u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3220,Z6672,Z3220,Z3220⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4364,(R (R (R Z7725 u54 54) u94 94) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1502,(R Z5200 u84 84),Z1502,Z1502⟩,⟨(R u113 Z2622 113),Z5868,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z6833 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z793 79),Z4644,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1827,(R Z5310 u84 84),Z1827,Z1827⟩,⟨(R u127 Z2834 127),Z6212,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R Z7148 u37 37) u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R Z7332 u94 94),(R u65 Z126 65)⟩,⟨Z1142,Z4858,Z1142,Z1142⟩,⟨Z2235,(R Z5634 u106 106),Z2235,Z2235⟩,⟨Z3085,(R Z6512 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4228 u84 84) u106 106),(R Z7629 u46 46),(R u1 Z423 1)⟩,⟨Z1357,Z5126,Z1357,Z1357⟩,⟨(R (R Z2478 u40 40) u46 46),Z5762,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3248 127),(R Z6703 u54 54),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4464,(R Z7796 u54 54),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5235 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2667,Z5994,Z2667,Z2667⟩,⟨Z3465,Z6873,Z3465,Z3465⟩⟩,⟨⟨(R (R Z889 u2 2) u26 26),Z4710,(R (R Z889 u2 2) u26 26),(R (R Z889 u2 2) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5356 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6246,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3729,(R Z7172 u54 54),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4038,(R Z7376 u37 37),(R u76 Z178 76)⟩,⟨(R u88 Z1216 88),Z4889,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2263,Z5670,Z2263,Z2263⟩,⟨(R Z3118 u108 108),(R Z6587 u46 46),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z4266,(R (R Z7665 u37 37) u54 54),(R (R Z484 u2 2) u26 26)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z5786,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6753 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4522,(R Z7839 u46 46),(R u15 Z734 15)⟩,⟨(R Z1655 u94 94),(R Z5260 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,Z6102,Z2700,Z2700⟩,⟨Z3540,Z7052,Z3540,Z3540⟩⟩,⟨⟨(R Z966 u84 84),(R Z4761 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2063 104),Z5376,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2917 49),Z6291,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3765,(R Z7200 u54 54),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,Z7262,(R u65 Z24 65)⟩,⟨Z1046,Z4788,Z1046,Z1046⟩,⟨(R Z2105 u33 33),Z5417,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2990 u26 26),(R Z6430 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),Z4152,(R Z7441 u94 94),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),(R Z5071 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2342,Z5715,Z2342,Z2342⟩,⟨Z3177,(R (R Z6624 u37 37) u54 54),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R (R Z7703 u54 54) u94 94),(R u79 Z557 79)⟩,⟨Z1464,Z5185,Z1464,Z1464⟩,⟨(R u113 Z2568 113),(R Z5845 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R Z6816 u54 54),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),Z4568,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,(R (R Z5296 u84 84) u106 106),Z1809,Z1809⟩,⟨Z2801,Z6182,Z2801,Z2801⟩,⟨Z3619,(R (R Z7120 u37 37) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7291,(R u1 Z90 1)⟩,⟨Z1076,(R Z4842 u106 106),Z1076,Z1076⟩,⟨(R u34 Z2150 34),(R Z5493 u106 106),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3050 127),(R Z6474 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u6 Z354 6),(R Z4190 u84 84),(R Z7587 u94 94),(R u6 Z354 6)⟩,⟨(R u90 Z1334 90),Z5094,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5742,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6679 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R (R Z7729 u46 46) u94 94),(R u15 Z622 15)⟩,⟨Z1509,(R Z5204 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2633 113),Z5919,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z6837 u54 54) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4657 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1834 34),Z5317,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2846 127),(R Z6218 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R Z7159 u46 46),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R Z7341 u54 54),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z4866,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2240 u108 108),Z5652,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R Z6523 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4236 u84 84),(R Z7634 u94 94),(R u65 Z440 65)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨(R u104 Z2500 104),(R Z5770 u106 106),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3252 127),(R Z6711 u54 54),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4472,(R Z7807 u37 37),Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5241 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2671,(R Z6000 u37 37),Z2671,Z2671⟩,⟨Z3493,(R Z6877 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z917,Z4722,Z917,Z917⟩,⟨Z1977,Z5362,Z1977,Z1977⟩,⟨(R u104 Z2891 104),Z6260,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3735,(R Z7180 u37 37),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4046,(R (R Z7388 u46 46) u108 108),Z194⟩,⟨(R u88 Z1223 88),Z4894,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2268 u12 12),(R Z5687 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3122 u108 108),(R Z6595 u54 54),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4274,(R Z7676 u54 54),(R u90 Z491 90)⟩,⟨Z1403,Z5154,Z1403,Z1403⟩,⟨(R u113 Z2532 113),(R Z5818 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6760 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4528 u106 106),(R (R (R Z7844 u46 46) u54 54) u108 108),(R u79 Z743 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5265 u84 84),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2731 113),Z6134,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,(R Z7066 u54 54),Z3559,Z3559⟩⟩,⟨⟨Z973,Z4765,Z973,Z973⟩,⟨(R u104 Z2073 104),Z5381,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2940 113),(R Z6306 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3794,Z7226,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R (R Z7268 u37 37) u46 46),(R u65 Z28 65)⟩,⟨Z1053,Z4796,Z1053,Z1053⟩,⟨Z2121,(R Z5457 u106 106),Z2121,Z2121⟩,⟨(R u90 Z2998 90),(R Z6442 u54 54),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4164 u106 106),(R (R Z7479 u46 46) u108 108),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),Z5076,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2347,Z5729,Z2347,Z2347⟩,⟨(R Z3200 u46 46),(R Z6655 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u76 Z602 76),Z4330,(R (R (R Z7708 u37 37) u46 46) u94 94),(R u76 Z602 76)⟩,⟨Z1490,Z5190,Z1490,Z1490⟩,⟨(R u113 Z2574 113),(R Z5850 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,(R Z6821 u37 37),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4580,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1814,(R Z5300 u84 84),Z1814,Z1814⟩,⟨(R Z2805 u102 102),(R Z6190 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3637,(R Z7125 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R Z7299 u37 37),(R u1 Z101 1)⟩,⟨(R u6 Z1093 6),Z4849,(R u6 Z1093 6),(R u6 Z1093 6)⟩,⟨(R Z2159 u46 46),(R Z5601 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3061 127),(R Z6486 u54 54),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4204 u84 84),(R (R Z7608 u37 37) u46 46),(R u104 Z386 104)⟩,⟨(R u90 Z1338 90),Z5100,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5746,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6686 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4432,(R (R Z7774 u37 37) u54 54),(R u79 Z647 79)⟩,⟨Z1516,(R Z5211 u84 84),Z1516,Z1516⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3417,Z6853,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,Z5341,Z1854,Z1854⟩,⟨(R u127 Z2852 127),(R Z6227 u54 54),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,(R Z7164 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z148,Z4018,(R (R Z7348 u94 94) u108 108),Z148⟩,⟨(R u88 Z1161 88),Z4879,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2245,Z5659,Z2245,Z2245⟩,⟨Z3095,(R Z6570 u37 37),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),(R Z4244 u84 84),(R (R Z7641 u54 54) u94 94),(R u65 Z449 65)⟩,⟨Z1381,Z5138,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z5775,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6739,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4492,(R (R Z7811 u37 37) u108 108),(R Z720 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5248 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2687,(R Z6014 u46 46),Z2687,Z2687⟩,⟨Z3500,Z6882,Z3500,Z3500⟩⟩,⟨⟨Z934,(R Z4751 u84 84),Z934,Z934⟩,⟨(R u104 Z2004 104),Z5367,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2898 88),(R Z6274 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3756,(R Z7186 u54 54),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R Z7392 u46 46),(R u65 Z237 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5057 u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2318 u46 46),(R Z5692 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4288 u106 106),(R (R Z7680 u54 54) u108 108),(R u90 Z502 90)⟩,⟨(R u90 Z1424 90),Z5166,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),Z5823,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6764,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R (R Z7848 u54 54) u108 108),(R u79 Z747 79)⟩,⟨Z1770,(R (R Z5270 u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z6150 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,Z7081,Z3575,Z3575⟩⟩,⟨⟨Z980,(R Z4769 u84 84),Z980,Z980⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5397 u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6319 u37 37),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,Z7235,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R (R Z7243 u94 94) u108 108),(R u1 Z12 1)⟩,⟨(R Z992 u24 24),(R Z4776 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5406,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2961,Z6347,Z2961,Z2961⟩⟩,⟨⟨(R u38 (R u6 Z256 6) 38),Z4140,Z7422,(R u38 (R u6 Z256 6) 38)⟩,⟨Z1235,(R Z5063 u84 84),Z1235,Z1235⟩,⟨Z2329,Z5704,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R (R Z6615 u37 37) u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4298,(R Z7685 u54 54),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1433 90),(R Z5175 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2541,(R Z5838 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z6776,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4544,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1791 u33 33),(R Z5275 u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2781,(R Z6161 u54 54),Z2781,Z2781⟩,⟨Z3604,Z7112,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7282,(R u65 Z34 65)⟩,⟨Z1064,Z4811,Z1064,Z1064⟩,⟨(R Z2134 u106 106),(R Z5481 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6450 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R Z7573 u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),Z5082,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5734 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3214,(R Z6668 u54 54),Z3214,Z3214⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4356,(R Z7722 u94 94),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1496 u94 94),(R Z5196 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z5858,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6828,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4634,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u34 Z1821 34),(R Z5307 u84 84),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u63 Z2815 63),(R Z6203 u37 37),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,(R Z7143 u54 54),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u84 84),Z7329,(R u65 Z116 65)⟩,⟨(R (R Z1127 u70 70) u94 94),Z4855,(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2214,(R Z5610 u106 106),Z2214,Z2214⟩,⟨Z3073,(R Z6499 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),(R Z4216 u84 84),(R Z7624 u108 108),(R u1 Z414 1)⟩,⟨Z1344,Z5121,Z1344,Z1344⟩,⟨(R (R Z2475 u40 40) u46 46),Z5751,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u63 Z3241 63),(R (R Z6696 u46 46) u54 54),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R (R Z7792 u46 46) u54 54),(R u79 Z659 79)⟩,⟨Z1553,(R Z5218 u84 84),Z1553,Z1553⟩,⟨Z2664,(R Z5986 u94 94),Z2664,Z2664⟩,⟨Z3456,(R (R Z6861 u37 37) u54 54),Z3456,Z3456⟩⟩,⟨⟨(R (R Z885 u2 2) u26 26),Z4692,(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,⟨Z1913,Z5351,Z1913,Z1913⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6234,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3722,(R Z7169 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u12 12),Z4032,(R Z7368 u54 54),(R (R Z167 u2 2) u12 12)⟩,⟨(R u88 Z1210 88),(R Z4886 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2254,Z5666,Z2254,Z2254⟩,⟨Z3108,(R Z6583 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z480 u2 2) u12 12) u26 26),Z4254,(R Z7658 u54 54),(R (R (R Z480 u2 2) u12 12) u26 26)⟩,⟨Z1389,Z5144,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z5783,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6748,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4510,(R (R Z7833 u46 46) u108 108),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),(R Z5256 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2697 u84 84),(R Z6024 u54 54),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3519,Z7047,Z3519,Z3519⟩⟩,⟨⟨Z962,Z4757,Z962,Z962⟩,⟨Z2029,Z5372,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6286 u54 54),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3762,(R Z7197 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7247 u94 94),(R u65 Z21 65)⟩,⟨Z1025,(R Z4782 u84 84),Z1025,Z1025⟩,⟨Z2090,Z5413,Z2090,Z2090⟩,⟨Z2977,Z6416,Z2977,Z2977⟩⟩,⟨⟨(R u38 (R u6 Z267 6) 38),Z4146,(R Z7432 u54 54),(R u38 (R u6 Z267 6) 38)⟩,⟨(R Z1257 u26 26),(R Z5068 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2339,Z5711,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6620 u37 37),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4308,(R Z7699 u94 94),(R u79 Z551 79)⟩,⟨Z1452,Z5179,Z1452,Z1452⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5842 u106 106),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3299 127),Z6790,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1800,(R (R Z5292 u84 84) u106 106),Z1800,Z1800⟩,⟨Z2794,Z6168,Z2794,Z2794⟩,⟨Z3616,(R Z7116 u54 54),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3878,(R Z7286 u108 108),(R (R Z87 u70 70) u98 98)⟩,⟨Z1072,Z4834,Z1072,Z1072⟩,⟨(R u34 Z2144 34),(R Z5490 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3037 63),(R Z6462 u37 37),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R Z7582 u94 94),(R u79 Z346 79)⟩,⟨(R u90 Z1328 90),Z5086,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5739,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3225 u94 94),(R (R Z6674 u46 46) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4366,(R (R Z7726 u94 94) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1503,(R (R Z5201 u84 84) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2623 113),Z5869,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z6834 u94 94) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z794 79),Z4648,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1828,(R Z5311 u84 84),Z1828,Z1828⟩,⟨(R u127 Z2837 127),(R Z6214 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,(R (R Z7150 u37 37) u54 54),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R Z7338 u108 108),(R u65 Z127 65)⟩,⟨Z1145,(R Z4861 u106 106),Z1145,Z1145⟩,⟨(R Z2236 u108 108),(R Z5636 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R Z6514 u94 94) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4230 u84 84),(R Z7630 u54 54),(R u1 Z426 1)⟩,⟨Z1363,Z5127,Z1363,Z1363⟩,⟨(R Z2479 u40 40),Z5766,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6704 u54 54),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u6 Z685 6),Z4466,(R (R Z7803 u37 37) u108 108),(R u6 Z685 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5236 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,Z5995,Z2668,Z2668⟩,⟨Z3488,(R (R Z6874 u46 46) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z907 90),Z4712,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1920 u102 102),Z5359,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2886,Z6248,Z2886,Z2886⟩,⟨Z3730,Z7173,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4040,Z7385,(R u76 Z182 76)⟩,⟨(R u88 Z1217 88),Z4890,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2264 u12 12),Z5671,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3119,Z6590,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z485 u2 2) u12 12) u26 26),Z4268,(R Z7673 u108 108),(R (R (R Z485 u2 2) u12 12) u26 26)⟩,⟨Z1394,(R Z5150 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2529 113),Z5787,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z6755,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4524,Z7841,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6103,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,(R Z7057 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R Z967 u84 84),Z4762,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z5378,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,Z7201,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7263 u54 54),(R u65 Z25 65)⟩,⟨Z1048,Z4789,Z1048,Z1048⟩,⟨(R Z2107 u33 33),(R Z5436 u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2991 u26 26),(R Z6431 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4158,(R (R Z7442 u54 54) u94 94),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R Z5072 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2343,Z5716,Z2343,Z2343⟩,⟨Z3190,(R Z6627 u37 37),Z3190,Z3190⟩⟩,⟨⟨(R u76 Z593 76),Z4322,(R Z7704 u94 94),(R u76 Z593 76)⟩,⟨Z1465,Z5187,Z1465,Z1465⟩,⟨(R u113 Z2569 113),(R Z5847 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z6817,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),Z4572,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1811,(R (R Z5297 u84 84) u106 106),Z1811,Z1811⟩,⟨(R Z2802 u102 102),Z6184,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3620,(R Z7122 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7292 u54 54),(R u1 Z91 1)⟩,⟨Z1081,Z4845,Z1081,Z1081⟩,⟨(R u34 Z2151 34),Z5594,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3051 127),(R Z6476 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u6 Z364 6),(R Z4192 u84 84),(R Z7603 u54 54),(R u6 Z364 6)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5095 u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5743,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u94 94),(R (R Z6682 u54 54) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R (R Z7730 u54 54) u94 94),(R u15 Z634 15)⟩,⟨Z1510,(R Z5205 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z5930,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z6838 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,(R Z5320 u106 106),Z1838,Z1838⟩,⟨(R u127 Z2847 127),(R Z6219 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7161 u54 54),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4006,Z7342,Z139⟩,⟨(R u88 Z1156 88),Z4867,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨Z3092,(R (R Z6526 u54 54) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u84 84),(R (R Z7638 u94 94) u108 108),(R u65 Z441 65)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨(R Z2503 u108 108),(R Z5771 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6712 u54 54),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4476,(R (R (R Z7808 u37 37) u46 46) u108 108),Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6007,Z2678,Z2678⟩,⟨Z3495,(R Z6878 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z922,Z4724,Z922,Z922⟩,⟨(R (R Z1998 u37 37) u40 40),Z5363,(R (R Z1998 u37 37) u40 40),(R (R Z1998 u37 37) u40 40)⟩,⟨(R u88 Z2892 88),(R Z6262 u37 37),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3737,(R Z7183 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z4048,(R Z7389 u108 108),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u88 Z1224 88),Z4899,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2295,(R Z5689 u106 106),Z2295,Z2295⟩,⟨(R Z3123 u108 108),(R Z6596 u54 54),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),Z4276,Z7677,(R u76 Z496 76)⟩,⟨Z1412,Z5155,Z1412,Z1412⟩,⟨(R u113 Z2533 113),(R Z5819 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z6761,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4530,(R (R Z7845 u46 46) u108 108),(R u79 Z744 79)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5266 u84 84),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u113 Z2732 113),Z6135,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,Z7067,Z3560,Z3560⟩⟩,⟨⟨Z974,Z4766,Z974,Z974⟩,⟨(R u104 Z2074 104),(R Z5390 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2943 113),(R Z6307 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,(R Z7227 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7269 u37 37),(R u65 Z29 65)⟩,⟨Z1057,Z4797,Z1057,Z1057⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨Z3002,(R Z6443 u54 54),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),Z4168,(R Z7480 u108 108),(R u79 Z328 79)⟩,⟨Z1277,Z5077,Z1277,Z1277⟩,⟨Z2377,Z5730,Z2377,Z2377⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z6656 u108 108),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4344 u106 106),(R (R Z7709 u37 37) u94 94),(R u76 Z603 76)⟩,⟨Z1491,Z5191,Z1491,Z1491⟩,⟨(R u113 Z2576 113),(R Z5851 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,(R Z6824 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),Z4584,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1815,(R Z5301 u84 84),Z1815,Z1815⟩,⟨Z2806,(R Z6191 u94 94),Z2806,Z2806⟩,⟨Z3639,(R (R Z7126 u54 54) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,Z7304,(R u1 Z102 1)⟩,⟨(R u88 Z1103 88),Z4851,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2189,Z5604,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6488 u54 54),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4206 u84 84),(R (R Z7610 u37 37) u54 54),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5115,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5747,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6687 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R Z7775 u37 37),(R u79 Z648 79)⟩,⟨Z1520,(R Z5212 u84 84),Z1520,Z1520⟩,⟨Z2647,Z5966,Z2647,Z2647⟩,⟨Z3418,(R Z6854 u54 54),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4672 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1863 104),Z5342,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2855,(R Z6228 u54 54),Z2855,Z2855⟩,⟨Z3716,(R (R Z7165 u54 54) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z160,Z4020,(R (R Z7349 u46 46) u94 94),Z160⟩,⟨(R u88 Z1162 88),Z4882,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2247,Z5660,Z2247,Z2247⟩,⟨Z3096,(R Z6571 u37 37),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4246 u84 84),(R Z7642 u94 94),(R u65 Z450 65)⟩,⟨Z1382,Z5140,Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z5776,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z6743 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4498,(R (R (R Z7813 u37 37) u46 46) u54 54),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2690,Z6018,Z2690,Z2690⟩,⟨Z3508,(R Z6883 u54 54),Z3508,Z3508⟩⟩,⟨⟨Z939,Z4752,Z939,Z939⟩,⟨(R u104 Z2006 104),Z5368,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2899 104),(R Z6275 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3758,Z7187,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R Z7395 u54 54),(R u65 Z238 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5058 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2319 u37 37) u46 46),Z5696,(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,⟨(R u63 Z3140 63),(R Z6607 u37 37),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4290,(R Z7681 u108 108),Z512⟩,⟨(R u76 Z1426 76),Z5167,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2537 113),Z5824,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z6767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4537,(R (R Z7849 u46 46) u54 54),(R u79 Z748 79)⟩,⟨(R Z1786 u33 33),(R Z5271 u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2743 113),(R Z6151 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7105 u54 54),Z3579,Z3579⟩⟩,⟨⟨Z984,(R Z4771 u84 84),Z984,Z984⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5399 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6330 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3827,(R Z7236 u54 54),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3832,(R (R Z7244 u46 46) u94 94),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R Z995 u24 24),(R (R Z4777 u84 84) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,Z5407,Z2083,Z2083⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨(R u6 Z261 6),Z4142,(R Z7423 u94 94),(R u6 Z261 6)⟩,⟨Z1247,(R Z5065 u84 84),Z1247,Z1247⟩,⟨Z2330,Z5706,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z6616 u37 37) u46 46),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4300,Z7686,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5176 u106 106),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 Z2543 49),(R Z5839 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R Z6777 u54 54),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4546,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5276 u84 84),Z1796,Z1796⟩,⟨Z2783,(R Z6163 u54 54),Z2783,Z2783⟩,⟨Z3613,(R Z7113 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R (R Z7283 u46 46) u108 108),(R u65 Z63 65)⟩,⟨Z1065,Z4827,Z1065,Z1065⟩,⟨Z2135,Z5486,Z2135,Z2135⟩,⟨Z3018,(R Z6452 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R Z7576 u54 54),(R u79 Z341 79)⟩,⟨(R u90 Z1322 90),Z5083,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5735 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3215,Z6670,Z3215,Z3215⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4358,(R (R (R Z7723 u46 46) u94 94) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1497 u94 94),(R Z5197 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),Z5860,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z6830 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4636,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u34 Z1822 34),(R Z5308 u84 84),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u63 Z2821 63),(R Z6204 u37 37),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3649,Z7144,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R Z7330 u54 54),(R u65 Z117 65)⟩,⟨Z1129,Z4856,Z1129,Z1129⟩,⟨Z2229,Z5614,Z2229,Z2229⟩,⟨Z3079,(R Z6500 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R Z4222 u84 84),(R (R Z7625 u54 54) u108 108),(R u1 Z415 1)⟩,⟨Z1355,Z5123,Z1355,Z1355⟩,⟨(R (R Z2476 u40 40) u46 46),Z5752,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u63 Z3244 63),(R Z6699 u46 46),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R Z7794 u54 54),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5220 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,(R Z5987 u94 94),Z2665,Z2665⟩,⟨Z3458,(R Z6862 u37 37),Z3458,Z3458⟩⟩,⟨⟨(R Z887 u2 2),Z4696,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1917,Z5352,Z1917,Z1917⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6242,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3725,(R Z7170 u54 54),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4034,(R (R Z7372 u37 37) u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1211 88),(R Z4887 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2256,Z5668,Z2256,Z2256⟩,⟨Z3112,(R Z6584 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R (R Z481 u2 2) u12 12),Z4262,(R (R Z7662 u37 37) u108 108),(R (R Z481 u2 2) u12 12)⟩,⟨Z1390,Z5145,Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z5784,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6749,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4512,(R (R Z7835 u54 54) u108 108),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R Z5257 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2698 u84 84),Z6026,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3536,(R Z7048 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z964 u84 84),Z4758,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2061 104),Z5374,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6288 u54 54),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3763,(R Z7198 u46 46),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7257 u37 37),(R u65 Z22 65)⟩,⟨Z1037,(R Z4783 u84 84),Z1037,Z1037⟩,⟨Z2102,Z5414,Z2102,Z2102⟩,⟨(R Z2987 u26 26),(R Z6419 u37 37),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u6 (R Z268 u2 2) 6),Z4148,(R (R Z7439 u94 94) u108 108),(R u6 (R Z268 u2 2) 6)⟩,⟨(R Z1259 u26 26),(R Z5069 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2340,Z5713,Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R (R Z6622 u37 37) u54 54),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4310,(R (R Z7700 u94 94) u108 108),(R u79 Z555 79)⟩,⟨Z1454,Z5181,Z1454,Z1454⟩,⟨(R u49 Z2550 49),(R Z5843 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),(R Z6791 u54 54),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4562 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1801,(R (R Z5294 u84 84) u106 106),Z1801,Z1801⟩,⟨Z2797,Z6170,Z2797,Z2797⟩,⟨Z3617,Z7117,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7287 u46 46),Z88⟩,⟨Z1074,Z4836,Z1074,Z1074⟩,⟨(R u34 Z2145 34),(R Z5491 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3045 127),Z6470,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4186,(R Z7585 u94 94),Z349⟩,⟨(R u90 Z1329 90),Z5087,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5740,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3226 u94 94),(R (R Z6675 u46 46) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,Z4368,(R (R Z7727 u46 46) u94 94),Z618⟩,⟨Z1504,(R Z5202 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2624 113),Z5870,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z6835 u46 46) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z811,(R Z4652 u106 106),Z811,Z811⟩,⟨(R u34 Z1832 34),(R Z5312 u84 84),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u127 Z2840 127),(R Z6215 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R Z7151 u37 37),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R Z7339 u46 46),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z4864,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2237 u108 108),Z5641,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R (R Z6515 u94 94) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),(R Z4232 u84 84),Z7631,(R u65 Z434 65)⟩,⟨Z1364,Z5128,Z1364,Z1364⟩,⟨(R u104 Z2494 104),(R Z5768 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3250 127),Z6706,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u6 Z688 6),Z4468,(R (R Z7804 u37 37) u46 46),(R u6 Z688 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5237 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,(R Z5998 u37 37),Z2669,Z2669⟩,⟨Z3489,(R Z6875 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z908 90),Z4716,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1922 u102 102),Z5360,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2888 104),(R Z6250 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3732,Z7176,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4042,(R Z7386 u54 54),(R u76 Z185 76)⟩,⟨(R u88 Z1218 88),Z4892,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2265 u12 12),Z5681,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3120 u108 108),Z6591,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4270,(R Z7674 u46 46),(R u76 Z486 76)⟩,⟨Z1399,Z5151,Z1399,Z1399⟩,⟨(R u113 Z2530 113),Z5788,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6756 u37 37),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4525 u106 106),(R Z7842 u54 54),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),Z6106,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3543,(R Z7063 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z969,Z4763,Z969,Z969⟩,⟨(R u104 Z2065 104),Z5379,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6298,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,(R Z7216 u94 94),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7266 u37 37),(R u65 Z26 65)⟩,⟨Z1051,(R Z4792 u106 106),Z1051,Z1051⟩,⟨(R Z2108 u33 33),(R Z5447 u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2992,(R Z6432 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R Z7459 u54 54),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),Z5073,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2344,(R Z5725 u106 106),Z2344,Z2344⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z6628 u37 37),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨(R u76 Z594 76),Z4326,(R (R Z7706 u37 37) u94 94),(R u76 Z594 76)⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R u113 Z2571 113),(R Z5848 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,(R Z6818 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),Z4576,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,(R Z5298 u84 84),Z1812,Z1812⟩,⟨(R Z2803 u102 102),Z6186,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3632,(R (R Z7123 u94 94) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R Z7296 u94 94),(R u1 Z92 1)⟩,⟨(R u6 Z1082 6),Z4847,(R u6 Z1082 6),(R u6 Z1082 6)⟩,⟨Z2152,Z5597,Z2152,Z2152⟩,⟨(R u127 Z3056 127),Z6482,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4194 u84 84),Z7604,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5098,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5744,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z6683 u54 54) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R Z7731 u94 94),(R u79 Z645 79)⟩,⟨Z1514,(R Z5206 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2635 113),(R Z5935 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R Z6851 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4662 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1850 104),Z5323,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),Z6222,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,Z7162,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4008,(R Z7344 u94 94),Z141⟩,⟨(R u88 Z1158 88),Z4877,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2243,Z5655,Z2243,Z2243⟩,⟨Z3093,(R (R Z6527 u54 54) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R Z4240 u84 84),(R (R Z7639 u46 46) u94 94),(R u65 Z446 65)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z5772 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6736,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4482,(R (R Z7809 u37 37) u108 108),(R (R Z718 u70 70) u94 94)⟩,⟨Z1606,(R Z5244 u84 84),Z1606,Z1606⟩,⟨Z2681,(R Z6010 u108 108),Z2681,Z2681⟩,⟨Z3496,(R (R Z6879 u46 46) u54 54),Z3496,Z3496⟩⟩,⟨⟨Z923,Z4728,Z923,Z923⟩,⟨(R (R Z2001 u37 37) u40 40),Z5365,(R (R Z2001 u37 37) u40 40),(R (R Z2001 u37 37) u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6270,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3739,(R Z7184 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4122 u84 84),(R (R Z7390 u54 54) u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),Z4901,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2316 u37 37) u46 46),(R Z5690 u106 106),(R (R Z2316 u37 37) u46 46),(R (R Z2316 u37 37) u46 46)⟩,⟨Z3124,Z6598,Z3124,Z3124⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4282,(R (R Z7678 u46 46) u108 108),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1421 90),Z5156,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2534 113),(R Z5821 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6762 u54 54),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4532,(R (R Z7846 u54 54) u108 108),(R u79 Z745 79)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),(R Z5267 u84 84),(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨(R u113 Z2733 113),(R Z6139 u37 37),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,Z7070,Z3561,Z3561⟩⟩,⟨⟨Z978,Z4767,Z978,Z978⟩,⟨(R u104 Z2075 104),Z5393,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2946 113),Z6314,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3800,(R Z7233 u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R (R Z7270 u37 37) u54 54),(R u65 Z30 65)⟩,⟨Z1058,(R Z4806 u106 106),Z1058,Z1058⟩,⟨(R Z2130 u106 106),(R Z5466 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3004 90),(R Z6444 u54 54),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4170,(R (R Z7481 u54 54) u108 108),(R u79 Z331 79)⟩,⟨Z1287,Z5078,Z1287,Z1287⟩,⟨Z2378,Z5731,Z2378,Z2378⟩,⟨Z3208,Z6662,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z605 76),Z4348,(R (R (R Z7710 u37 37) u54 54) u94 94),(R u76 Z605 76)⟩,⟨Z1493,Z5192,Z1493,Z1493⟩,⟨(R Z2593 u98 98),(R Z5852 u106 106),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3326,(R Z6825 u46 46),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),Z4588,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R Z5303 u84 84),Z1817,Z1817⟩,⟨(R u63 Z2808 63),Z6198,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R Z7127 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R Z7305 u54 54),(R u1 Z103 1)⟩,⟨(R u88 Z1106 88),(R Z4852 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2191,Z5605,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6490,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4210 u84 84),(R Z7611 u37 37),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5116,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5748,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6688 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4444 u106 106),(R Z7788 u108 108),(R u79 Z656 79)⟩,⟨(R Z1521 u26 26),(R Z5214 u84 84),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2654,Z5970,Z2654,Z2654⟩,⟨Z3420,Z6855,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5346,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2859,Z6230,Z2859,Z2859⟩,⟨Z3718,(R Z7166 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4024 u106 106),(R Z7350 u94 94),(R (R Z163 u2 2) u12 12)⟩,⟨(R u88 Z1165 88),(R Z4883 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2248,Z5661,Z2248,Z2248⟩,⟨Z3097,Z6578,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),(R Z4248 u84 84),(R Z7655 u108 108),(R u65 Z452 65)⟩,⟨Z1383,(R Z5141 u106 106),Z1383,Z1383⟩,⟨(R u49 Z2515 49),Z5777,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6745,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4500,(R (R Z7814 u37 37) u46 46),(R (R Z722 u70 70) u94 94)⟩,⟨Z1629,(R Z5253 u84 84),Z1629,Z1629⟩,⟨Z2694,Z6019,Z2694,Z2694⟩,⟨Z3510,Z7041,Z3510,Z3510⟩⟩,⟨⟨Z940,Z4753,Z940,Z940⟩,⟨(R u104 Z2007 104),Z5369,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2900 88),(R Z6276 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3759,Z7190,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,Z7396,(R u65 Z239 65)⟩,⟨(R u88 Z1232 88),(R Z5060 u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2326,Z5698,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6608 u37 37),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4292,(R Z7682 u46 46),(R u15 Z524 15)⟩,⟨Z1427,Z5168,Z1427,Z1427⟩,⟨(R u113 Z2538 113),Z5827,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z6768 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4538,(R Z7850 u46 46),(R u79 Z749 79)⟩,⟨(R Z1787 u33 33),(R Z5272 u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2744 113),(R Z6152 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩,⟨⟨Z985,(R Z4772 u84 84),Z985,Z985⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5400 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2955 113),Z6338,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,Z7237,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R Z7245 u94 94),(R u65 Z19 65)⟩,⟨(R Z996 u24 24),(R Z4780 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2084,Z5408,Z2084,Z2084⟩,⟨Z2968,(R Z6408 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u38 (R u6 Z262 6) 38),Z4144,(R Z7429 u108 108),(R u38 (R u6 Z262 6) 38)⟩,⟨Z1248,(R (R Z5066 u84 84) u106 106),Z1248,Z1248⟩,⟨Z2331,Z5707,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z6618 u37 37),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4302,(R Z7687 u54 54),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5177 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5840 u106 106),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3297 127),Z6778,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4548,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R (R Z5285 u84 84) u106 106),Z1798,Z1798⟩,⟨Z2788,(R Z6164 u54 54),Z2788,Z2788⟩,⟨Z3614,(R Z7114 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7284 u108 108),(R u65 Z64 65)⟩,⟨Z1070,(R Z4831 u106 106),Z1070,Z1070⟩,⟨(R u34 Z2138 34),Z5487,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3024 63),Z6458,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4180,Z7577,(R u79 Z343 79)⟩,⟨(R u90 Z1323 90),Z5084,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2397 u106 106),(R Z5736 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3217,Z6671,Z3217,Z3217⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4362,(R (R Z7724 u94 94) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1499,(R Z5198 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z5862,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R (R Z6831 u37 37) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z792 79),Z4638,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1826,(R Z5309 u84 84),Z1826,Z1826⟩,⟨(R u63 Z2826 63),Z6211,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,(R Z7146 u37 37),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,Z7331,(R u65 Z118 65)⟩,⟨Z1141,Z4857,Z1141,Z1141⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨Z3082,(R (R Z6503 u37 37) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z420 1),(R Z4224 u84 84),(R Z7626 u108 108),(R u1 Z420 1)⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨(R Z2477 u46 46),(R Z5761 u106 106),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3247 63),(R Z6702 u54 54),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4460,Z7795,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5221 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2666,(R Z5988 u94 94),Z2666,Z2666⟩,⟨Z3460,(R Z6872 u54 54),Z3460,Z3460⟩⟩,⟨⟨(R (R Z888 u2 2) u26 26),Z4708,(R (R Z888 u2 2) u26 26),(R (R Z888 u2 2) u26 26)⟩,⟨(R Z1918 u102 102),Z5353,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6244,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3726,Z7171,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4036,(R (R Z7375 u37 37) u54 54),(R u76 Z176 76)⟩,⟨(R u88 Z1212 88),(R Z4888 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2259,Z5669,Z2259,Z2259⟩,⟨Z3115,(R Z6586 u46 46),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u26 26),Z4264,(R (R Z7663 u37 37) u46 46),(R (R (R Z483 u2 2) u12 12) u26 26)⟩,⟨Z1392,Z5146,Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z5785,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6752,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4516,(R Z7836 u108 108),(R u15 Z732 15)⟩,⟨(R u88 Z1652 88),(R Z5258 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2699 u84 84),Z6027,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3539,Z7050,Z3539,Z3539⟩⟩,⟨⟨(R Z965 u84 84),Z4760,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2062 104),(R Z5375 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2912,Z6290,Z2912,Z2912⟩,⟨Z3764,Z7199,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R Z7260 u108 108),(R u65 Z23 65)⟩,⟨Z1044,Z4786,Z1044,Z1044⟩,⟨(R Z2104 u33 33),Z5415,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2989 u26 26),Z6428,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,Z4150,(R (R Z7440 u46 46) u94 94),Z300⟩,⟨(R Z1260 u26 26),(R Z5070 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2341,Z5714,Z2341,Z2341⟩,⟨Z3175,(R (R Z6623 u37 37) u54 54),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4312,(R Z7702 u94 94),(R u79 Z556 79)⟩,⟨Z1456,Z5183,Z1456,Z1456⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5844 u106 106),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3316,(R Z6807 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z761 15),(R Z4564 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R (R Z5295 u84 84) u106 106),Z1808,Z1808⟩,⟨(R Z2800 u102 102),Z6174,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3618,(R Z7119 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7290 u54 54),(R u1 Z89 1)⟩,⟨Z1075,Z4838,Z1075,Z1075⟩,⟨Z2146,(R Z5492 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6472,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4188,(R (R Z7586 u54 54) u94 94),Z353⟩,⟨(R u90 Z1330 90),Z5090,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2401,Z5741,Z2401,Z2401⟩,⟨(R Z3227 u94 94),(R Z6678 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R (R (R Z7728 u46 46) u54 54) u94 94),(R u15 Z621 15)⟩,⟨Z1508,(R Z5203 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2632 113),Z5872,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z6836 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1833 34),Z5316,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u127 Z2841 127),(R Z6216 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R Z7158 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,Z7340,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z4865,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2238 u108 108),Z5648,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3088,(R Z6522 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z437 65),(R Z4234 u84 84),(R Z7632 u54 54),(R u65 Z437 65)⟩,⟨Z1366,(R Z5131 u106 106),Z1366,Z1366⟩,⟨(R u104 Z2495 104),(R Z5769 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3251 127),Z6707,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4470,(R (R Z7806 u37 37) u54 54),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2670,(R Z5999 u37 37),Z2670,Z2670⟩,⟨Z3491,(R (R Z6876 u54 54) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z913 u84 84),Z4720,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,Z5361,Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z6258,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3733,(R Z7177 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4044,Z7387,(R Z190 u84 84)⟩,⟨(R u88 Z1222 88),Z4893,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2266 u12 12),Z5683,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3121 u108 108),(R Z6594 u54 54),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4272,Z7675,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1401,Z5153,Z1401,Z1401⟩,⟨(R u113 Z2531 113),(R Z5817 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6759 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),(R (R Z7843 u46 46) u108 108),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6110,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7064 u46 46),Z3553,Z3553⟩⟩,⟨⟨Z972,Z4764,Z972,Z972⟩,⟨(R u104 Z2066 104),Z5380,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),Z6302,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3793,(R Z7219 u37 37),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7267 u37 37) u108 108),(R u65 Z27 65)⟩,⟨Z1052,Z4795,Z1052,Z1052⟩,⟨(R Z2109 u33 33),Z5454,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u90 Z2995 90),Z6438,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4162 u106 106),(R (R Z7466 u37 37) u54 54),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5075,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2345,Z5727,Z2345,Z2345⟩,⟨(R Z3199 u54 54),(R Z6654 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u76 Z599 76),Z4328,(R (R (R Z7707 u37 37) u94 94) u108 108),(R u76 Z599 76)⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨(R u113 Z2572 113),(R Z5849 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,Z6820,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z768 15),Z4578,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1813,(R Z5299 u84 84),Z1813,Z1813⟩,⟨(R Z2804 u102 102),Z6187,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3633,(R (R Z7124 u46 46) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,Z7298,(R u1 Z100 1)⟩,⟨(R u6 Z1084 6),Z4848,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨(R u34 Z2156 34),Z5598,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3057 127),Z6483,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4202 u84 84),(R Z7606 u37 37),(R u88 Z385 88)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5099,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5745,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6684 u54 54) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4430,(R (R Z7732 u54 54) u94 94),(R u79 Z646 79)⟩,⟨Z1515,(R Z5207 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R Z6852 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1851 104),Z5340,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),(R Z6226 u54 54),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R (R Z7163 u46 46) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z147,Z4012,(R Z7347 u94 94),Z147⟩,⟨(R u88 Z1159 88),Z4878,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2244,(R Z5656 u106 106),Z2244,Z2244⟩,⟨Z3094,(R Z6532 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4242 u84 84),(R Z7640 u94 94),(R u65 Z447 65)⟩,⟨Z1377,Z5137,Z1377,Z1377⟩,⟨(R u49 Z2510 49),(R Z5773 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6737 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4488 u106 106),(R (R (R Z7810 u37 37) u54 54) u108 108),(R Z719 u70 70)⟩,⟨Z1622,(R Z5247 u84 84),Z1622,Z1622⟩,⟨Z2684,(R Z6011 u108 108),Z2684,Z2684⟩,⟨Z3498,(R Z6881 u54 54),Z3498,Z3498⟩⟩,⟨⟨Z926,Z4732,Z926,Z926⟩,⟨(R Z2002 u40 40),(R Z5366 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2897 104),Z6272,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3741,Z7185,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4124 u84 84),(R Z7391 u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4902,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R (R Z2317 u37 37) u46 46),(R Z5691 u106 106),(R (R Z2317 u37 37) u46 46),(R (R Z2317 u37 37) u46 46)⟩,⟨(R u63 Z3127 63),Z6599,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4286 u106 106),(R Z7679 u108 108),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5165 u106 106),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u113 Z2535 113),(R Z5822 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6763,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4534,(R Z7847 u108 108),(R u79 Z746 79)⟩,⟨Z1765,(R Z5269 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7080 u54 54),Z3572,Z3572⟩⟩,⟨⟨Z979,(R Z4768 u84 84),Z979,Z979⟩,⟨(R u104 Z2076 104),Z5395,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2947 113),Z6316,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R Z7234 u46 46),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7271 u37 37),(R u65 Z31 65)⟩,⟨Z1059,Z4809,Z1059,Z1059⟩,⟨(R Z2131 u106 106),Z5470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3006 90),Z6446,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4173,(R Z7486 u54 54),(R u79 Z334 79)⟩,⟨(R u90 Z1316 90),Z5080,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2384,(R Z5732 u106 106),Z2384,Z2384⟩,⟨Z3209,Z6663,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z608 76),Z4350,(R (R Z7719 u46 46) u94 94),(R u76 Z608 76)⟩,⟨(R Z1494 u94 94),(R Z5193 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,Z5853,Z2594,Z2594⟩,⟨Z3341,Z6826,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z788 79),(R Z4624 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,(R Z5304 u84 84),Z1818,Z1818⟩,⟨(R u63 Z2811 63),Z6200,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R Z7140 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R Z7321 u94 94),(R u1 Z104 1)⟩,⟨Z1109,Z4853,Z1109,Z1109⟩,⟨Z2197,Z5606,Z2197,Z2197⟩,⟨Z3068,Z6491,Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4212 u84 84),Z7622,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,Z5117,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5749,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6691 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R (R Z7789 u54 54) u108 108),(R u79 Z657 79)⟩,⟨(R Z1522 u26 26),(R (R Z5215 u84 84) u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2660,Z5978,Z2660,Z2660⟩,⟨Z3451,(R (R Z6858 u37 37) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨Z1911,Z5348,Z1911,Z1911⟩,⟨(R (R Z2880 u40 40) u54 54),Z6231,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3719,(R Z7167 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4028,(R (R Z7351 u54 54) u94 94),(R Z164 u2 2)⟩,⟨Z1167,(R Z4884 u106 106),Z1167,Z1167⟩,⟨Z2250,Z5662,Z2250,Z2250⟩,⟨Z3099,Z6579,Z3099,Z3099⟩⟩,⟨⟨Z455,(R Z4250 u84 84),(R Z7656 u46 46),Z455⟩,⟨Z1387,Z5142,Z1387,Z1387⟩,⟨(R u49 Z2518 49),Z5779,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6746 u54 54),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4502,(R (R Z7815 u37 37) u54 54),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1630 u24 24),(R Z5254 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6022 u54 54),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3512,(R Z7042 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z960,Z4755,Z960,Z960⟩,⟨(R u104 Z2009 104),Z5370,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6278 u46 46),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3760,(R Z7191 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4132,(R Z7412 u94 94),(R Z244 u70 70)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5061 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2327,Z5702,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R (R Z6610 u37 37) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4294,(R (R Z7683 u46 46) u54 54),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),(R Z5172 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2539 113),Z5828,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),(R Z6774 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4540,(R Z7852 u54 54),(R u79 Z750 79)⟩,⟨(R Z1788 u33 33),(R Z5273 u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2745 113),(R Z6155 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7107 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z986,(R Z4773 u84 84),Z986,Z986⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5401 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6343 u54 54),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R (R Z7240 u37 37) u94 94),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37534 ok37534)
