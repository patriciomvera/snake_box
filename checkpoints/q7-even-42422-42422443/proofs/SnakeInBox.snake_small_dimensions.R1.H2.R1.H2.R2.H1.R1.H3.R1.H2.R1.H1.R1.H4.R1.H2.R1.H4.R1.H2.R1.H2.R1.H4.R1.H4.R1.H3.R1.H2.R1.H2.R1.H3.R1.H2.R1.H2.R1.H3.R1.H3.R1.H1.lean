import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s35733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 6936642381429482881036) (lf 57349)) (node (lf 30239321546759) (lf 102265520816186) (lf 9002893914660080746552) (lf 30239321546759)) (node (lf 14430101703) (lf 9298140890235679752232) (lf 14430101703) (lf 14430101703)) (node (lf 16711983273) (lf 1004418175557320724) (lf 16711983273) (lf 16711983273))) (node (node (lf 2885787659) (lf 3178833) (lf 1098959680723779604) (lf 2885787659)) (node (lf 96218744414351) (lf 1135039060579942512) (lf 7969939306820854759498) (lf 96218744414351)) (node (lf 62128917192783) (lf 864786791604420654) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175943) (lf 3441023) (lf 1098969576328445988) (lf 3691175943)) (node (lf 11363716799950966112276) (lf 963883575726948368) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12691900407449987498068) (lf 9298239982621621616704) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712114361) (lf 1004411581708681284) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719730843) (lf 878304193193394216) (lf 6936741474914936373286) (lf 121508719730843)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800657) (lf 1004406080123928584) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007727) (lf 1062972122102333528) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3326247) (lf 8707610877302113878028) (lf 1335443)) (node (lf 3825541159) (lf 1008913531800387648) (lf 8707836081472738623544) (lf 3825541159)) (node (lf 118760544960648) (lf 864791188308672556) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 122607492284452) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3391835) (lf 8707664924895688933396) (lf 24740957921293)) (node (lf 4362461201) (lf 92364614205456) (lf 9003002018643323879512) (lf 4362461201)) (node (lf 120410953375891) (lf 8265006136212335362102) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 860288695843356722) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14564139159) (lf 102265520603152) (lf 97861903990820) (lf 14564139159)) (node (lf 1515577) (lf 1008926169741606928) (lf 1515577) (lf 1515577)) (node (lf 67626072629275) (lf 9150593980134220103758) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 1098986074036666436) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 107214597963820) (lf 9002812842170206535722) (lf 270363)) (node (lf 138551351550138) (lf 9150666010240467468316) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 666607517010395144) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7231970430594467725324) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 117660831105108) (lf 8707836083671761879100) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 963875879145439276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 14965932068) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892968591) (lf 3309923) (lf 8707709960891962720276) (lf 13892968591)) (node (lf 3691405331) (lf 131948911886352) (lf 3691405331) (lf 3691405331)) (node (lf 64327135158293) (lf 8855301948771138011194) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 1004423675128807474) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 136352529055760) (lf 909830483788398628) (lf 1269787)) (node (lf 16711622839) (lf 9150341751067296202780) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1135043453861691476) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 1004418179181199434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 136352529055788) (lf 6936804531906789441586) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 783718699776720936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8117315064743311228936) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 8707836057283482812428) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 1135024766928781398) (lf 1098986069003206724) (lf 59926403964965)) (node (lf 129757137633420) (lf 138546787287084) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3408249) (lf 7969939277134040809492) (lf 12013723795)) (node (lf 7852236851) (lf 1080963973643681808) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151174) (lf 981890277923520576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710259515480) (lf 1099000916973879352) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1098987168514752548) (lf 1286173)) (node (lf 138001394393259) (lf 9150368772665060474908) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 105013293342740) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 129749620613200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813469) (lf 1116988376039227438) (lf 972875381953134642) (lf 15100813469)) (node (lf 1728707) (lf 8855301938875533361192) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 1004400583371014164) (lf 2023655) (lf 2023655)) (node (lf 3285391) (lf 7748479262460251439112) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 801717702841630732) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 981886984287633466) (lf 9002902921859335503928) (lf 96218610196615)) (node (lf 14430036103) (lf 9150666016837537234984) (lf 14430036103) (lf 14430036103)) (node (lf 1974441) (lf 990873288258060308) (lf 1974441) (lf 1974441))) (node (node (lf 10403029131) (lf 3162451) (lf 7969741118750436147220) (lf 10403029131)) (node (lf 855780147877691534) (lf 783712100156669968) (lf 9003002010946742485066) (lf 855780147877691534)) (node (lf 1513271053890756686) (lf 9150449847353957941294) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662515) (lf 882810541734133802) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 95668450910254) (lf 882798990016725028) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 1117005965339246608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1080977167783460942) (lf 15101272279) (lf 15101272279)) (node (lf 141303956054201) (lf 107758515519556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682637) (lf 107213658685480) (lf 8707709970787567370278) (lf 121506840682637)) (node (lf 35738221912093) (lf 1008892084881096732) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 74773166686216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974943) (lf 1099000919389798492) (lf 974943) (lf 974943)))) (node (node (node (lf 872488965) (lf 3326251) (lf 8117333081340843999244) (lf 872488965)) (node (lf 31338833158153) (lf 1135014321366990912) (lf 7748515319844572790844) (lf 31338833158153)) (node (lf 12175328519692063694914) (lf 1080963973643681836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 105015977410596) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 828743700665794580) (lf 9887652997285959254020)) (node (lf 3020234769) (lf 1080956277062172688) (lf 3020234769) (lf 3020234769)) (node (lf 1089988771729391762) (lf 1008906378532257846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 1004406082942500914) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416360585) (lf 113260637044752) (lf 1062947375842476068) (lf 12416360585)) (node (lf 35737953558569) (lf 1117015860944044048) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 981902372551442516) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 122608834707526) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 107215269134380) (lf 7453331375972059414570) (lf 221207)) (node (lf 138551351550108) (lf 837761893560320040) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876131) (lf 1004393985764278284) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 765686706262540296) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 7969840193544191967244) (lf 2617319431)) (node (lf 129205167022219) (lf 123158389325908) (lf 9003074060844199149628) (lf 129205167022219)) (node (lf 15906611403) (lf 1116998268757737516) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 118753631862820) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 3244397) (lf 7748515297854340235284) (lf 5435957261)) (node (lf 133603213598867) (lf 837765192095219728) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610181) (lf 1008908577555513402) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 1099000916571226162) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 89620667007004) (lf 990895278289027108) (lf 3959644171)) (node (lf 16711622825) (lf 837755296490553372) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 8855446079352376918102) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 990902975072010314) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 878301994572759086) (lf 8707691962986127622194) (lf 1564815)) (node (lf 1153027620231151800) (lf 9150368779262130241576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1004423672578670604) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 6936777487219280986120) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1188972292462395396) (lf 3293511) (lf 747678904554389524) (lf 1188972292462395396)) (node (lf 4094009381) (lf 1080983770423492698) (lf 8117540277710028996676) (lf 4094009381)) (node (lf 44535523106831) (lf 1117010363385823276) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855513644349823500462) (lf 882810541465698342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3539321) (lf 9002983966861419020308) (lf 14161436819)) (node (lf 4094107685) (lf 1008908577555300368) (lf 4094107685) (lf 4094107685)) (node (lf 135804116164807) (lf 1135012667535818816) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259286072) (lf 1004411581171810364) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51131384569869) (lf 1008913529384468508) (lf 120952453726244) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8264979100320919928860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 1004379691844468744) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 972892981051457618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 837769597188259894) (lf 8117540267814424346674) (lf 303139)) (node (lf 1459221259480481796) (lf 8855364989270316662824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 860290892853379092) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 9002857859474782650376) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 891789696731217932) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1080971125435793466) (lf 972878680488017976) (lf 6715398561535624495238)) (node (lf 1630405) (lf 864786790262095916) (lf 1630405) (lf 1630405)) (node (lf 7315742795) (lf 1062972117538930708) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3424597) (lf 9002776801278559600660) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 981870486713761808) (lf 990910671452045392) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1080959575597416494) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 93464864358442) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 92369915805712) (lf 972870983906312228) (lf 14429642899)) (node (lf 101717107859607) (lf 123151745450000) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 8265105228598277226574) (lf 16711950553) (lf 16711950553)) (node (lf 8389615731) (lf 1004418178778546244) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730837) (lf 1008898686447255592) (lf 9002893904764476096550) (lf 121508719730837)) (node (lf 8389107757) (lf 8043744272225569259548) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005191840) (lf 1004421473286946824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105583) (lf 6936606350433440595976) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 6936777489418304241676) (lf 2483134469)) (node (lf 11342766217) (lf 1008919577168183374) (lf 8707755018878469062716) (lf 11342766217)) (node (lf 99740291233317385788735498) (lf 102260219002924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792478765) (lf 107758515421220) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85771370446980) (lf 3408225) (lf 9002839851673342902292) (lf 85771370446980)) (node (lf 7583670289) (lf 100059182366736) (lf 7583670289) (lf 7583670289)) (node (lf 48933972369477) (lf 8855401025763917086774) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863588) (lf 1004411580500721714) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139169) (lf 117658683621392) (lf 891813885987192868) (lf 14564139169)) (node (lf 8120705081) (lf 1135043453861691408) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675210) (lf 1080983764853276756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 990900776048754758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 117660831105068) (lf 9002857878166480322602) (lf 1319067)) (node (lf 516143) (lf 963862685005742120) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 846753702135431180) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 74772159692808) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 882782498147827724) (lf 10134560903)) (node (lf 1053944578863022218) (lf 981902377450422358) (lf 9002902928456405270596) (lf 1053944578863022218)) (node (lf 14832672909) (lf 1008919572671741996) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 129755190755364) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 3285391) (lf 7748524305053594992660) (lf 5570207763)) (node (lf 1089973376418857106) (lf 963865983540641808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 9150548933142830039098) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 1004413779926663224) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 945863679390810148) (lf 12550643867)) (node (lf 94902964506261946789871642) (lf 963856087935975452) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441861204) (lf 8855446081551400173658) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 1099000918181838922) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2214830097) (lf 878307492130979886) (lf 9002857882564526833714) (lf 2214830097)) (node (lf 1597507) (lf 9150404808059149271080) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 105013292859412) (lf 2007269) (lf 2007269)) (node (lf 17248952513) (lf 828737103596027912) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122439) (lf 3244363) (lf 846758097832935444) (lf 1122439)) (node (lf 7315365933) (lf 1080987068958376032) (lf 9003074065242245660740) (lf 7315365933)) (node (lf 113813078204559) (lf 1135026961187029036) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 105014501179430) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1946329093) (lf 3391869) (lf 801731996492808228) (lf 1946329093)) (node (lf 7852204069) (lf 105558753935376) (lf 7852204069) (lf 7852204069)) (node (lf 9076798002144061571222) (lf 9150548936441364922432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 122608163618876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 1116978477548462108) (lf 990907372917112868) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 864776895999770652) (lf 4362575931) (lf 4362575931)) (node (lf 778331) (lf 74773166325768) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 1004423677276291154) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 963877534855512118) (lf 846777890384609336) (lf 1368227)) (node (lf 1613957) (lf 1080956277062533160) (lf 1613957) (lf 1613957)) (node (lf 16175128745) (lf 882786897200971796) (lf 16175128745) (lf 16175128745)) (node (lf 3326217) (lf 8117477194329896861704) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 990868890009763852) (lf 1597575)) (node (lf 8486322024707295297670) (lf 927848738507571264) (lf 8117513249515194957880) (lf 8486322024707295297670)) (node (lf 1777861) (lf 1008901980485435436) (lf 1777861) (lf 1777861)) (node (lf 16040960235) (lf 122606686879780) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7305712375291212873748) (lf 7453250302387237781643)) (node (lf 7583686701) (lf 92361929850896) (lf 8707836095766389784658) (lf 7583686701)) (node (lf 102158438002440724053245970) (lf 8855446057362144362542) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131123) (lf 1004423674591936554) (lf 8121131123) (lf 8121131123))) (node (node (lf 10134659209) (lf 95668450738192) (lf 828760191729549348) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 981902372551442448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939732) (lf 1135014319756378152) (lf 9002983976757023670310) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 9298140883638609985564) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 1062972116733624328) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 8707493781512778776584) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 32438747504683) (lf 1117005970372755534) (lf 1098981670956695612) (lf 32438747504683)) (node (lf 15772377291) (lf 1116994970222805036) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 111063492804644) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222795) (lf 3514795) (lf 846758099175309332) (lf 11745222795)) (node (lf 7583834129) (lf 5637505040) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 9150666024534118629430) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105316) (lf 1004418177570586674) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 972878685320429716) (lf 123156241842192) (lf 1062950674377408548) (lf 972878685320429716)) (node (lf 12953526455) (lf 7084306414808068325404) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 1117015860944044116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 1098987168514957382) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 123158389325868) (lf 8707836073776157229098) (lf 1826977)) (node (lf 1564847) (lf 1116985074618040360) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004413776973873164) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 1098953083654012936) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1098955282677628940) (lf 13355835527)) (node (lf 3020251149) (lf 1080981569252753494) (lf 945863679390908484) (lf 3020251149)) (node (lf 120959836651660) (lf 119852807913516) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 134148203995172) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3277173) (lf 9002920916466635718676) (lf 10134659219)) (node (lf 3825623061) (lf 1135002771930857488) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 8043708263219759530048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150697582724241866934) (lf 1004421476508172344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 1098986069003108388) (lf 12550627467)) (node (lf 103916399648939) (lf 1116978477548273692) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 9150666047623862812768) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719085) (lf 118753631862864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830161) (lf 963877534318641198) (lf 9002902918560800620594) (lf 6509830161)) (node (lf 680003) (lf 864783493069537320) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1004393986301149204) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520453) (lf 3359055) (lf 945837291111481364) (lf 11342520453)) (node (lf 59926403915789) (lf 1135030264486920288) (lf 9002956972751445442630) (lf 59926403915789)) (node (lf 999912930287337614) (lf 1117024657037197356) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1004423674323501094) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 3539325) (lf 91264834125860) (lf 10537312389)) (node (lf 7852236821) (lf 1080969471201902608) (lf 7852236821) (lf 7852236821)) (node (lf 53332287348821) (lf 8855446067257749012544) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018101) (lf 1004423675799896124) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186389) (lf 92369915838504) (lf 1098997064119549988) (lf 103914386186389)) (node (lf 4094124077) (lf 9150449837458353291292) (lf 4094124077) (lf 4094124077)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1099000918718709842) (lf 1056891) (lf 1056891))) (node (node (lf 6778363941) (lf 1116999922186387510) (lf 7748515317645549535288) (lf 6778363941)) (node (lf 12027736550504854511682) (lf 8265105207707556298792) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081637) (lf 81370236452884) (lf 16712081637) (lf 16712081637)) (node (lf 3293453) (lf 8117513223126915891208) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 9002677717688710758412) (lf 90117)) (node (lf 56628540153895) (lf 107214866645050) (lf 891813886658396216) (lf 56628540153895)) (node (lf 15503843527) (lf 8855446054063609479208) (lf 15503843527) (lf 15503843527)) (node (lf 1876137) (lf 972882532805312532) (lf 1876137) (lf 1876137))) (node (node (lf 5033271307) (lf 3211601) (lf 6936723450620822208532) (lf 5033271307)) (node (lf 131403384971431) (lf 1135043458626453624) (lf 8117513259410799607882) (lf 131403384971431)) (node (lf 53331750412305) (lf 7896071250339426730030) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 860285396771553322) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3506559) (lf 801734195516096548) (lf 5838659591)) (node (lf 11363716799950965997588) (lf 981897974504865808) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1549291054346977364) (lf 963883575726997582) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641107641) (lf 909834883244310596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521223348365) (lf 864783498371137576) (lf 6936777503711955402790) (lf 88521223348365)) (node (lf 4362575917) (lf 8855364982673246896156) (lf 4362575917) (lf 4362575917)) (node (lf 106390194929471084095537232) (lf 1004410478170505224) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007711) (lf 1098997069152944216) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597587) (lf 3162411) (lf 6789167508031340363788) (lf 1597587)) (node (lf 2751782921) (lf 1080969474624847936) (lf 9002983986652628320312) (lf 2751782921)) (node (lf 1663051) (lf 100061195714604) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 105015708942372) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 9002812830075578630164) (lf 9887580933094851559428)) (node (lf 7583834159) (lf 963862685005709328) (lf 9003074076237361938520) (lf 7583834159)) (node (lf 133605361344659) (lf 8855301946572114755638) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131109) (lf 1004403883919212594) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805747849) (lf 107214866432016) (lf 945853783786012708) (lf 10805747849)) (node (lf 4362543159) (lf 1117012562409111568) (lf 4362543159) (lf 4362543159)) (node (lf 104575551798932480008470554) (lf 9298167932724164952142) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 1098986069003329604) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 102265520603180) (lf 7969822195638356869162) (lf 270359)) (node (lf 1135012671898730652) (lf 9298239962830412316700) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 105012755988492) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 7748299118475156291592) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7305757406889440149516) (lf 13221666949)) (node (lf 102816082649227) (lf 119857706909780) (lf 9002983988851651575868) (lf 102816082649227)) (node (lf 14832722117) (lf 981890277923356716) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 115461539381284) (lf 16980484331) (lf 16980484331))) (node (node (lf 927837190347636870) (lf 3342691) (lf 9002857866071852417044) (lf 927837190347636870)) (node (lf 102816619585683) (lf 136347495268368) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 9150449853951027707962) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 1062954527366152242) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378259) (lf 138549404860432) (lf 103359462211620) (lf 1946378259)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 972888583004946506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 138549404860460) (lf 828760193340211250) (lf 1237135)) (node (lf 106115557171361) (lf 7895990182247599030312) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 972882532268441612) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 9002758780282980319240) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9002983962463372509196) (lf 1122313)) (node (lf 33538124898317) (lf 1008926174237950042) (lf 7969939303522319876164) (lf 33538124898317)) (node (lf 1695823) (lf 981902372551442476) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1004403883113906214) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3424633) (lf 8117513229723985657876) (lf 14161207443)) (node (lf 3422855189) (lf 1116992771199516688) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038939215151126) (lf 1008911876090396736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515448) (lf 882810542942093372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537050976269) (lf 981874339434151964) (lf 972888576092618788) (lf 33537050976269)) (node (lf 138001394393243) (lf 9150404801462079504412) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980386013) (lf 14965792804) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 129757338239056) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1581217) (lf 1116999921649516590) (lf 1098976173398556722) (lf 1581217)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 1892551) (lf 860288693830090772) (lf 1892551) (lf 1892551)) (node (lf 3293443) (lf 7969840191345168711688) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 828739301008506892) (lf 1106053)) (node (lf 127005338443943) (lf 981891933633462330) (lf 7969903268128231079992) (lf 127005338443943)) (node (lf 127008023109831) (lf 9298239969427482083368) (lf 127008023109831) (lf 127008023109831)) (node (lf 2039977) (lf 1004423673115541524) (lf 2039977) (lf 2039977))) (node (node (lf 11476770955) (lf 3195219) (lf 9002758786880050085908) (lf 11476770955)) (node (lf 1071961176664260774) (lf 864776894657298448) (lf 972892974139195472) (lf 1071961176664260774)) (node (lf 1513262256791076880) (lf 9298023799943902789678) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880275) (lf 882798991828877354) (lf 16577880275) (lf 16577880275))) (node (node (lf 1499287) (lf 13086916643) (lf 909820588183601188) (lf 1499287)) (node (lf 93696104730989123407757334) (lf 1135020364117164048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 1117005965339295822) (lf 16711885015) (lf 16711885015)) (node (lf 16711884985) (lf 122608700489796) (lf 16711884985) (lf 16711884985))) (node (node (lf 121508719763613) (lf 963862690173468712) (lf 9002857875967457067046) (lf 121508719763613)) (node (lf 68723839311917) (lf 1080949679992766492) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471083827036192) (lf 945830694914506760) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138689183988937637950) (lf 1099008066416705644) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 8707628891700623392780) (lf 1409359877)) (node (lf 3825541129) (lf 113262784577614) (lf 7969876248729490063420) (lf 3825541129)) (node (lf 12175256455500754599946) (lf 1116992771199516716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234301610) (lf 103360468844580) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605188) (lf 3293533) (lf 7748461254658811691028) (lf 9887652997286160605188)) (node (lf 7583670313) (lf 1116985074618007568) (lf 7583670313) (lf 7583670313)) (node (lf 1089990970752647314) (lf 1116992771199762486) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 882810542271004722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563844233) (lf 113262784528400) (lf 1098976173398310948) (lf 14563844233)) (node (lf 66524816023607) (lf 1135030259721961488) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 1008923970718318676) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 1004418178912763974) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 113262784528428) (lf 846770193803214890) (lf 221199)) (node (lf 532543) (lf 864783491727196200) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1004396184787566604) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 801715503818375176) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8117414146134136815628) (lf 4764803079)) (node (lf 837765199679471754) (lf 131954482479188) (lf 891820483728162884) (lf 837765199679471754)) (node (lf 14832722061) (lf 1135012667535654956) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 122610042732580) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957257) (lf 3260781) (lf 7969876226739257507860) (lf 5435957257)) (node (lf 837769598262853778) (lf 864786790262095888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 1116994970223018042) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 1004406083345154104) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 107212853051420) (lf 1062952873400696868) (lf 6107389979)) (node (lf 1116998273120780456) (lf 864776894657429532) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555767837) (lf 9150593984532266614870) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 1004423676739420234) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 837765199141748782) (lf 9002839868166017318962) (lf 1826959)) (node (lf 9445602264933595545760) (lf 9297942731852075089960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564517) (lf 1062972117002059788) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 9002812823478508863496) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1188972292932182022) (lf 3342663) (lf 765693303332306964) (lf 1188972292932182022)) (node (lf 3020201997) (lf 1117012567442522202) (lf 9002983993249698086980) (lf 3020201997)) (node (lf 61028197556295) (lf 1008926169741606956) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1004410480183771174) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 9003001981259928535060) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 1080966172666970128) (lf 4094107669) (lf 4094107669)) (node (lf 118211661586583) (lf 8043744292016778559552) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125068344) (lf 1004413780195098684) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85835946946058649289785356) (lf 1080953531236483100) (lf 129749620490276) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 8855274910680699322396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 666607518017028104) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 972892974609006674) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 319523) (lf 878304194132918326) (lf 9002983983354093436978) (lf 319523)) (node (lf 11953940565910645915652) (lf 963862685006069800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 846758100181942292) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 882780299124572168) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 909804095509135372) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1116999922454822970) (lf 990893079265935416) (lf 8486322024707362447522)) (node (lf 13356277897) (lf 95663149137964) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 1098983322371915796) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3408215) (lf 6789203541226405904404) (lf 11476885643)) (node (lf 3154485289) (lf 1008892084880637968) (lf 1098997064119550032) (lf 3154485289)) (node (lf 50033618231379) (lf 8265105211006091182126) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 107213658325008) (lf 990885382684229668) (lf 12282159239)) (node (lf 135802102669479) (lf 131948912214032) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843417) (lf 8855401038958056620110) (lf 1843417) (lf 1843417)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 1008913530189774888) (lf 972868784883367974) (lf 121508719730829)) (node (lf 8389107741) (lf 8265105201110486532124) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 990866691188293640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 7231754255613330292744) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 8707664920497642422284) (lf 4630618117)) (node (lf 12416524425) (lf 1008919579315667022) (lf 8707773033276978577468) (lf 12416524425)) (node (lf 14698537163) (lf 981886979388424236) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 122608700391460) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3440993) (lf 7231970434992514236436) (lf 1171471)) (node (lf 4362412049) (lf 102258474057744) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610195) (lf 9150548930943806783542) (lf 64327403610195) (lf 64327403610195)) (node (lf 138555110105330) (lf 1004413779524010034) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14564139145) (lf 117660831105040) (lf 101160438923300) (lf 14564139145)) (node (lf 8120639529) (lf 756690502258327580) (lf 8120639529) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 1117012562409111636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 1004423676470984774) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319063) (lf 119857706909740) (lf 882798990822244394) (lf 1319063)) (node (lf 1581247) (lf 981877083783659560) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1004406080392364044) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 972852292208590856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 972854491232206860) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 7969903274725300846660) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 1080977167783411756) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 129749620613156) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570224147) (lf 3375473) (lf 9002902902068126203924) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 1008901980485435408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 8265123232001670463546) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 101161445752888) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 972885277557686308) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 981870486713892892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839366271999406669852) (lf 9150593986731289870426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 115455096930384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346525) (lf 927848737299611694) (lf 882803388868755506) (lf 4362346525)) (node (lf 565315) (lf 7896044225443127574568) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 81370236092436) (lf 1876165) (lf 1876165)) (node (lf 17248821441) (lf 7969822176946659196936) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11342520455) (lf 3260747) (lf 882786895388770324) (lf 11342520455)) (node (lf 7315234829) (lf 1117015863829921888) (lf 1098987168514834502) (lf 7315234829)) (node (lf 131405532717199) (lf 1080987063388209196) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194349) (lf 1004418176765280294) (lf 16175194349) (lf 16175194349))) (node (node (lf 5704491029) (lf 3416479) (lf 828753594659684388) (lf 5704491029)) (node (lf 7852204053) (lf 963875879145439248) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002144061472918) (lf 8265123235300205346880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130777) (lf 1004418178241675324) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663780156267462668) (lf 1116999920441557020) (lf 1098993765584617508) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 8043645193033766928412) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 122604673597448) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 1062964968028889170) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 981891933365026870) (lf 7969840217733447778360) (lf 1400995)) (node (lf 1630279) (lf 1116985074618368040) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 1004410478975811604) (lf 2040039) (lf 2040039)) (node (lf 3178765) (lf 972852292208951304) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1062926485121433612) (lf 1204363)) (node (lf 1384489) (lf 107215269298240) (lf 8707809059874974351416) (lf 1384489)) (node (lf 14564237449) (lf 1080959575597105196) (lf 14564237449) (lf 14564237449)) (node (lf 16846266603) (lf 105014769303588) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3211609) (lf 801722102901522452) (lf 1155085)) (node (lf 4362461225) (lf 783718697226534928) (lf 9002984000946279481426) (lf 4362461225)) (node (lf 102158438020455122562727954) (lf 9150666020136072118318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566579) (lf 1062972119015325738) (lf 8389566579) (lf 8389566579))) (node (node (lf 12416376981) (lf 107214061027344) (lf 846774590507466788) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 1008923970718318608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 9150566958536455831630) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 1062957277017636932) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939724) (lf 95668450738220) (lf 9003074048749571244070) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 8855446047466539712540) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 1098983321566609416) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 666607514057605128) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 828739302619283468) (lf 9463472261)) (node (lf 32438613270539) (lf 1135020368882270286) (lf 7969939299124273365052) (lf 32438613270539)) (node (lf 14698504331) (lf 1135009369000722476) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 122609103093796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706443) (lf 3539297) (lf 7748479269057321205780) (lf 13892706443)) (node (lf 11216124835161132335120) (lf 117653515894800) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 51132995624981) (lf 864793388674187322) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 972882534818578482) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 123158389325840) (lf 1098979471933243428) (lf 972878684649324680)) (node (lf 136902151184567) (lf 756690504942682140) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1135030259721961556) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 1099000917913403462) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 131952334995500) (lf 9002983978956046925866) (lf 1269911)) (node (lf 1581121) (lf 1134999473395957800) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 76972189941772) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 6789149491433807593480) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 7969939272735994298380) (lf 11208417415)) (node (lf 7315234859) (lf 1080981571400237142) (lf 972885277557784644) (lf 7315234859)) (node (lf 129755929673868) (lf 123151745450028) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 134155384815652) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3309941) (lf 945837291111841812) (lf 10403094675)) (node (lf 7852204083) (lf 864791188308672528) (lf 7852204083) (lf 7852204083)) (node (lf 1761367) (lf 8265069192104676802624) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1004423675531460664) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 89620667334684) (lf 108857020432420) (lf 14698111115)) (node (lf 103916399648923) (lf 1134992876326191132) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 122610042732624) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 981891932828155950) (lf 7969903264829696196658) (lf 6510092321)) (node (lf 1614019) (lf 7896071247040891846696) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 860280997248581652) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 7231970428395444469768) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384585) (lf 3440975) (lf 972858889278357524) (lf 1384585)) (node (lf 59927477723149) (lf 1117024657037197347) (lf 9002983994349209714758) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1135039055815114796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 1062954526560845862) (lf 7986913395) (lf 7986913395))) (node (node (lf 85771907383428) (lf 3359103) (lf 972868784883023908) (lf 85771907383428)) (node (lf 7852040213) (lf 1116998268757737488) (lf 7852040213) (lf 7852040213)) (node (lf 66526426882133) (lf 9150593972437638709312) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283609) (lf 1062972120223285308) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506572230805) (lf 107213658357800) (lf 1062970465587003428) (lf 121506572230805)) (node (lf 4094124061) (lf 9298023790048298139676) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 1004400582565707784) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 990910671653404760) (lf 1056887) (lf 1056887))) (node (node (lf 88255274378863047984037892) (lf 1135014320695902262) (lf 7969876246530466807864) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 8855401018067335692328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974501) (lf 122605479264276) (lf 1974501) (lf 1974501)) (node (lf 3326221) (lf 9002956938666584981512) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 747674506507878412) (lf 286725)) (node (lf 88859811084653856798556166) (lf 963872585778118714) (lf 7969885253729721565240) (lf 88859811084653856798556166)) (node (lf 13893165191) (lf 9150593959243499175976) (lf 13893165191) (lf 13893165191)) (node (lf 2040049) (lf 1004421474092253204) (lf 2040049) (lf 2040049))) (node (node (lf 5033517067) (lf 3244369) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 131403384971407) (lf 756690501989793808) (lf 9002956974950468698186) (lf 131403384971407)) (node (lf 62127843434513) (lf 8265006131814288850990) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 860288695306485802) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3539327) (lf 828755793682972708) (lf 5838921751)) (node (lf 1499191) (lf 1008919572671741968) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 981897974504915022) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249018073) (lf 1004413780731969604) (lf 17249018073) (lf 17249018073))) (node (node (lf 103914654638229) (lf 878307491728326696) (lf 9002812839971183280166) (lf 103914654638229)) (node (lf 4362575901) (lf 963856087936303132) (lf 4362575901) (lf 4362575901)) (node (lf 106389051217826615441096736) (lf 1004411577682149384) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007679) (lf 1099000919121363032) (lf 1007679) (lf 1007679)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 6936741460621285212172) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1080971125838446656) (lf 9003002001051137835064) (lf 3825541157)) (node (lf 58829979639883) (lf 981884780365135916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 122607894986788) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652990688889487364) (lf 3178845) (lf 6936804515414115024916) (lf 9887652990688889487364)) (node (lf 7583686673) (lf 981877083783626768) (lf 9003074078436385194076) (lf 7583686673)) (node (lf 1089990970954113218) (lf 9150449851752004452406) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131093) (lf 860290894866645042) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416458901) (lf 105564055535632) (lf 972875381952888868) (lf 12416458901)) (node (lf 3825655849) (lf 1135026961187029008) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961242) (lf 9150666037728258162766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1099000917779185732) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 107214866432044) (lf 7231970447087142141994) (lf 270351)) (node (lf 1135012671898730652) (lf 783718697226567720) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 122604942032908) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 9002677715489687502856) (lf 1958111) (lf 1958111)))) (node (node (node (lf 882786900221427845) (lf 3506491) (lf 7453331359479384997900) (lf 882786900221427845)) (node (lf 129205167055019) (lf 119859854393428) (lf 8707854098070271393852) (lf 129205167055019)) (node (lf 15906463941) (lf 1008911876090232876) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 122609640030244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140957193) (lf 3178861) (lf 7305793440084505690132) (lf 1140957193)) (node (lf 133603213631667) (lf 138546786959376) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672078421) (lf 9298023806540972556346) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 1062972119552196658) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 138551552344080) (lf 945859281344233508) (lf 3959660571)) (node (lf 136902151184553) (lf 783712100156801052) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 972888576562495562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 138551552344108) (lf 7969822200036403380274) (lf 1564823)) (node (lf 141300197728441) (lf 8264925063722461151272) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 972854491702034444) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 6936741458422261956616) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1188959098322862084) (lf 3227975) (lf 9003001976861882023948) (lf 1188959098322862084)) (node (lf 59927477723179) (lf 1008926176385433690) (lf 8117513256112264724548) (lf 59927477723179)) (node (lf 44535523139655) (lf 1008923970718318636) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 860290894061338662) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3449251) (lf 9002956945263654748180) (lf 12013756563)) (node (lf 7852154917) (lf 864793387331960848) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038939215052822) (lf 1080969471202066496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 882808887433527356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 1062960569982205988) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 7084387479601361141788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 105015977697340) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 134148203995216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1843361) (lf 1135002774548742190) (lf 7969939293626715226162) (lf 1843361)) (node (lf 1459221260487139394) (lf 9298023796645367906344) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892519) (lf 1004403881905946644) (lf 1892519) (lf 1892519)) (node (lf 3318163) (lf 8117414143935113560072) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 846753699786424332) (lf 1138821)) (node (lf 100616656707719) (lf 1008913531397734458) (lf 9002920936257845018680) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 819750793317302316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664420122792) (lf 1062954525352886292) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 13624254603) (lf 3227987) (lf 6936741465019331723284) (lf 13624254603)) (node (lf 1071961176664260750) (lf 927827290380009488) (lf 990907372917112912) (lf 1071961176664260750)) (node (lf 1513271052884099088) (lf 8265069182209072152622) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 1004410480452206634) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761431) (lf 89620666875920) (lf 93463857414180) (lf 1761431)) (node (lf 101717107957927) (lf 117653516222480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777879) (lf 1135020364117213262) (lf 1777879) (lf 1777879)) (node (lf 9445854497302812229816) (lf 945863686705791044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386137229) (lf 963877533915988008) (lf 7748515307749944885286) (lf 103914386137229)) (node (lf 68723839311901) (lf 1116978477548601372) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 1004418174752014344) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105595) (lf 630578717038575624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 9002776796880513089548) (lf 2483101701)) (node (lf 101716168335497) (lf 963883583041880142) (lf 8707746011679214305340) (lf 101716168335497)) (node (lf 12175328513094792527882) (lf 1135007169977434156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 122608163455012) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3318163) (lf 7969822183543728963604) (lf 10537246859)) (node (lf 4362444817) (lf 1134999473395925008) (lf 4362444817) (lf 4362444817)) (node (lf 8929206034056095482002) (lf 8043744286519220420662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 882803389875388466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139157) (lf 10939432976) (lf 846777889042399268) (lf 14564139157)) (node (lf 66524279136297) (lf 1117024657037197328) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1135024762163740756) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 972886377539240006) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 10939433004) (lf 8117414162626811232298) (lf 778267)) (node (lf 516155) (lf 927833887449907240) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 828737101985251336) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 8707709956493916209164) (lf 4765048839)) (node (lf 1053944579064422562) (lf 136352529055828) (lf 7969885260326791331908) (lf 1053944579064422562)) (node (lf 15906463885) (lf 113255335444524) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 120959097602084) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 8117450179329202356244) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 927837185984806928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610133) (lf 8043744288718243676218) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 882810542673657912) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 783715955829489692) (lf 1098981670956531748) (lf 10537361555)) (node (lf 1531963) (lf 927827290380140572) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9298167937122211463254) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 1062960569982378058) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 878304193596047406) (lf 846774591849726002) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 7084369471799921393704) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 1098983321835044876) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 6936804508817045258248) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1188972292932182020) (lf 3162443) (lf 801722100888141844) (lf 1188972292932182020)) (node (lf 7315234853) (lf 1135026965952036954) (lf 8707854102468317904964) (lf 7315234853)) (node (lf 100949364644900102929465358) (lf 1080983764853276716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211053) (lf 891817740720455718) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 3219847) (lf 9003074038853966594068) (lf 1220629)) (node (lf 7852236857) (lf 1116994970222805008) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061571270) (lf 8265105220901695832128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130805) (lf 105015977574460) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127537679366701088780) (lf 1080971123422527516) (lf 134148203872292) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 9150422815860589019164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1004384089891045384) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 1004421478253002834) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 927848737836482614) (lf 9003001997752602951730) (lf 352291)) (node (lf 11953940565910645915652) (lf 981877083783987240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081639) (lf 1004406080929234964) (lf 16712081639) (lf 16712081639)) (node (lf 3227913) (lf 7748515291257270468616) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 76971182948364) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1135009371618508858) (lf 1098979471933440056) (lf 8486285992611741450374)) (node (lf 1777863) (lf 963865983540641836) (lf 1777863) (lf 1777863)) (node (lf 8255266891) (lf 1099000914557960212) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624369291) (lf 3424599) (lf 6936777493816350752788) (lf 13624369291)) (node (lf 4362461229) (lf 1080949679992307728) (lf 1098999263142838352) (lf 4362461229)) (node (lf 102158438020456222141603906) (lf 8855401021365870575662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 972882534281707562) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 10939105296) (lf 1062942977795899428) (lf 14429642887)) (node (lf 135801968418983) (lf 136347495596048) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950553) (lf 9150548944137946316878) (lf 16711950553) (lf 16711950553)) (node (lf 8389615675) (lf 1004421477313478724) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 1080956280485314600) (lf 8117513239619590307878) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 9150548916650155622428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564909216) (lf 1004423672310235144) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105535) (lf 7969624018563054534664) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 9002812825677532119052) (lf 2483200005)) (node (lf 101166412513416) (lf 1080977171206242382) (lf 9002920938456868274236) (lf 101166412513416)) (node (lf 15772278987) (lf 1008908577555300396) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930605) (lf 108864469516324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 3473761) (lf 7305757411287486660628) (lf 3154255887)) (node (lf 7583834153) (lf 105557411594256) (lf 7583834153) (lf 7583834153)) (node (lf 48933972369429) (lf 8265123229802647207990) (lf 48933972369429) (lf 48933972369429)) (node (lf 136355885498596) (lf 97862910869554) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 828750302433935496) (lf 119857706909712) (lf 972878680487821348) (lf 828750302433935496)) (node (lf 66524816023593) (lf 6420223628153316507676) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 1135026961187029076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 1062958370959122502) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319055) (lf 119859854393388) (lf 9002893906963499352106) (lf 1319055)) (node (lf 1564859) (lf 1008898681950535720) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 882782499154460684) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 990866690986508296) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 990868890010124300) (lf 13355786375)) (node (lf 3020251173) (lf 1008923975214694486) (lf 8117477227315245695044) (lf 3020251173)) (node (lf 15906611341) (lf 1117005965339246636) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 129757338239012) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 3457393) (lf 7748542319452104507412) (lf 5570256915)) (node (lf 4094107699) (lf 1080959575597105168) (lf 4094107699) (lf 4094107699)) (node (lf 64327135043605) (lf 9150666026733141884986) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1004418177973239864) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 990899676335603748) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1008892084880769052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 9298167939321234718810) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180221) (lf 122609640030288) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6509830173) (lf 95668451049518) (lf 9002893911361545863218) (lf 6509830173)) (node (lf 581699) (lf 9150422822457658785832) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 122605478903828) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 8117396129536604045320) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11342520453) (lf 3293515) (lf 891794094777729044) (lf 11342520453)) (node (lf 33538124849165) (lf 1117015865977405536) (lf 7969939304621831503942) (lf 33538124849165)) (node (lf 131405532684431) (lf 1117015860944044076) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952557) (lf 972868785353195558) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 846767993437601828) (lf 10182981046450943836164)) (node (lf 4093943829) (lf 981890277923356688) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 9150566950839874437184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 972882535489667132) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736230924) (lf 1134996726765027356) (lf 990910671452045348) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 860278797419986952) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 1062972121699680338) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 9002857885863061717048) (lf 1466531)) (node (lf 56630687948871) (lf 1134999473396285480) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999657) (lf 1004411578487455764) (lf 16711999657) (lf 16711999657)) (node (lf 3195149) (lf 990866690986868744) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1098955282677268492) (lf 1335435)) (node (lf 2751782949) (lf 981891934036115520) (lf 9002956965054864048184) (lf 2751782949)) (node (lf 1613961) (lf 1116988373152940076) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 122606955348004) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 3277145) (lf 7748434233061047418900) (lf 15944059559947)) (node (lf 3154452497) (lf 864783491727163408) (lf 9003002015344788996178) (lf 3154452497)) (node (lf 102158438020456222074355730) (lf 9298239972726016966702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1098983323848310826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563860629) (lf 100066497314832) (lf 882803388063301668) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 1080981565829988368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 9298140911126400680014) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 1062957271447494724) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414155484147122316) (lf 107214061027372) (lf 6789203553321033809962) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 9150593952646429409308) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 1098953083654496264) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 6567707497755597504520) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 58827831877675) (lf 117653516222499) (lf 9002956967253887303740) (lf 58827831877675)) (node (lf 15772246155) (lf 927847081589604396) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314358828) (lf 12818448420) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222791) (lf 3162467) (lf 7969840197942238478356) (lf 11745222791)) (node (lf 1466419) (lf 119852807585808) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 8043645209526441345082) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1004421476105519154) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429704) (lf 131952334995472) (lf 882808885621522468) (lf 972878685320429704)) (node (lf 12416639145) (lf 7895963154052764991516) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 1117024657037197396) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 111057050402890) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 131954482479148) (lf 9003001993354556440618) (lf 1269903)) (node (lf 4362575929) (lf 6715398561528040243240) (lf 4362575929) (lf 4362575929)) (node (lf 1597603) (lf 122604942393356) (lf 1597603) (lf 1597603)) (node (lf 8657969249) (lf 747672310303211528) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 9002956940865608237068) (lf 13355901063)) (node (lf 33538124898341) (lf 1117010368419266646) (lf 990899676335702084) (lf 33538124898341)) (node (lf 129757137682572) (lf 131948912214060) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3252619) (lf 990873288056635412) (lf 12013707411)) (node (lf 4094058533) (lf 100061195714576) (lf 4094058533) (lf 4094058533)) (node (lf 48934106587207) (lf 8855365002464456196160) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 1062972119954849848) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698373275) (lf 107212853379100) (lf 972886377069330468) (lf 14698373275)) (node (lf 138001394393267) (lf 7084333436405832597532) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 9298276029010826690656) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719037) (lf 120952655151184) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319069) (lf 1008913530592428078) (lf 8117477217419641045042) (lf 1319069)) (node (lf 1630403) (lf 8043645199630836695080) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 7453331357280361742344) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3457359) (lf 990873288056274964) (lf 1138699)) (node (lf 1433647) (lf 1117024657037197379) (lf 9003002008747719229510) (lf 1433647)) (node (lf 1071978770998018190) (lf 1135043453861691436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 1062972118746890278) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3383707) (lf 990883183660941348) (lf 1237015)) (node (lf 11363464596172407341076) (lf 1135012667535654928) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 66526963769431) (lf 9298167925027583557696) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 1098983325056270396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386186381) (lf 783718705078321192) (lf 1098999263142838308) (lf 103914386186381)) (node (lf 8389107771) (lf 927827290783072284) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 860288693024784392) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1004423677678944344) (lf 1056863) (lf 1056863))) (node (node (lf 1368103) (lf 864793393975787578) (lf 8117450199120411656248) (lf 1368103)) (node (lf 12027736546106338197510) (lf 9150548923247225389096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175112361) (lf 945860935041040404) (lf 16175112361) (lf 16175112361)) (node (lf 3457297) (lf 8117540244724680163336) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 765688905285795852) (lf 90119)) (node (lf 100617059377319) (lf 963877535123947578) (lf 8707755016679445807160) (lf 100617059377319)) (node (lf 15503909063) (lf 9298167911833444024360) (lf 15503909063) (lf 15503909063)) (node (lf 16712081577) (lf 990896931314827284) (lf 16712081577) (lf 16712081577))) (node (node (lf 9597722763) (lf 3342673) (lf 7748380189865518874644) (lf 9597722763)) (node (lf 131403384938639) (lf 85764859985936) (lf 9002983996548232970314) (lf 131403384938639)) (node (lf 62128917192721) (lf 8855301942174068244526) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 1004403883382341674) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237139) (lf 13086588963) (lf 846770192460890148) (lf 1237139)) (node (lf 93696104730989123407855654) (lf 1080977167783411728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 1008919572671791182) (lf 15101272279) (lf 15101272279)) (node (lf 17249018041) (lf 107757508788287) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914654638221) (lf 927848736896958504) (lf 828753596270444582) (lf 103914654638221)) (node (lf 8389140541) (lf 981870486714220572) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537184) (lf 909801897895477256) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 1062972122370768988) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3309867) (lf 765688907835981836) (lf 1089541)) (node (lf 2751766537) (lf 1116999922857476160) (lf 9003074058645175894072) (lf 2751766537)) (node (lf 50033081278475) (lf 1008906378532012076) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 103358321360932) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605194) (lf 3244381) (lf 7231952420594004721684) (lf 9887652997286160605194)) (node (lf 4362444841) (lf 1008898681950502928) (lf 4362444841) (lf 4362444841)) (node (lf 981902380672499858) (lf 963870381587464246) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 846774592856358962) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942549) (lf 107215269134352) (lf 990889780730806308) (lf 14563942549)) (node (lf 8120639543) (lf 1080987063388209168) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 9298239990318203011150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 108858027147334) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 105564055535660) (lf 7305757423382114566186) (lf 778273)) (node (lf 138551150198940) (lf 819747494782402600) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 860278797688422412) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 747672307484622856) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3350935) (lf 846753701128798220) (lf 1105927)) (node (lf 129204361715851) (lf 123156241842260) (lf 9003002003250161090620) (lf 129204361715851)) (node (lf 13624713357) (lf 1080969471201902636) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 118760074313764) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361882121) (lf 3195245) (lf 882786896194338836) (lf 44531361882121)) (node (lf 133602945163411) (lf 819750793317302288) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076821) (lf 981886979388637242) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 1098983324385181746) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 878294296783290396) (lf 972880879511109668) (lf 6107144219)) (node (lf 16711688377) (lf 819740897712635932) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 9298140915524447191126) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 1004421477716131914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 819750800632234030) (lf 8117396152626348228658) (lf 1826967)) (node (lf 869299194305118368) (lf 8855220874082240544808) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693605) (lf 1004421473555382284) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 6789203534629336137736) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 9003074034455920082956) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 1080983768276009050) (lf 9002956971651933814852) (lf 59926403964941)) (node (lf 61028331806795) (lf 1080981565829988396) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040714415) (lf 1004406082137194534) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3506553) (lf 8117540251321749930004) (lf 14161240211)) (node (lf 7852154901) (lf 102260219002896) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748167) (lf 1116998268757901376) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 1004410481660166204) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51131384569877) (lf 1008895937198424092) (lf 118753162035236) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8043618171436002656284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 129755190755423) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 134155384815696) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15101075617) (lf 1135014320159031342) (lf 9002956961756329164850) (lf 15101075617)) (node (lf 1459212463387459588) (lf 8265069178910537269288) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911015) (lf 846758098034458644) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8707709954294892953608) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 882782497342259212) (lf 1204357)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 945857082321141816) (lf 100617059360903)) (node (lf 14564253893) (lf 837765192095219756) (lf 14564253893) (lf 14564253893)) (node (lf 1925227) (lf 1062930883168428052) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3277139) (lf 8707628896098669903892) (lf 11476787339)) (node (lf 1071961176664227982) (lf 85767544340496) (lf 1098993765584617552) (lf 1071961176664227982)) (node (lf 1513271053890756624) (lf 981880382318870574) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315731) (lf 1004413778987139114) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 107212852920336) (lf 945849385739436068) (lf 12282159251)) (node (lf 135802102669491) (lf 119852807913488) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 8043744299713359953998) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 981891932425502760) (lf 7969876236634862157862) (lf 121506572181645)) (node (lf 4094009373) (lf 1134992876326518812) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764448) (lf 972852292678778888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 6789203536828359393292) (lf 4630585349)) (node (lf 12416524455) (lf 981897981551394894) (lf 9002893916859104002108) (lf 12416524455)) (node (lf 12175328519691862294538) (lf 864793387331960876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 107764957872164) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537246853) (lf 3375457) (lf 8707691946493453205524) (lf 10537246853)) (node (lf 7583834157) (lf 95660598984720) (lf 7583834157) (lf 7583834157)) (node (lf 51133264076883) (lf 8265105215404137693238) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 1004410480989077554) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416458889) (lf 13086916624) (lf 882806686598234148) (lf 12416458889)) (node (lf 4362543145) (lf 1135039055815114768) (lf 4362543145) (lf 4362543145)) (node (lf 120410684874907) (lf 1008926169741606996) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1004421477447696454) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 13086916652) (lf 8707709972986590625834) (lf 86441664369572614215221262)) (node (lf 516151) (lf 92364614238248) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 846751500763168776) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9002857861673805905932) (lf 9597689991)) (node (lf 1053937981793255562) (lf 138551552344148) (lf 8117459212916736180292) (lf 1053937981793255562)) (node (lf 15906611397) (lf 981897974504865836) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 122610311200804) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3342701) (lf 9002893894868871446548) (lf 1204243)) (node (lf 1089971177395601554) (lf 95663149137936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 8265105217603160948794) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1004410481391730744) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 819744752848519196) (lf 107757508788260) (lf 10537361547)) (node (lf 33539064487979) (lf 85767544471580) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 9150666042126304673878) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 1062972121162809418) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 864786796906020910) (lf 7969840214434912895026) (lf 1318945)) (node (lf 1153027620231119008) (lf 7896026211044618059816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941733) (lf 1099000914021089292) (lf 1941733) (lf 1941733)) (node (lf 17248952545) (lf 7231952413996934955016) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11342520455) (lf 3195211) (lf 828743699055018004) (lf 11342520455)) (node (lf 4094009357) (lf 1080987066810892384) (lf 9003002007648207601732) (lf 4094009357)) (node (lf 100949364644900102929432590) (lf 1117012562409111596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 1004411579695415334) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946329107) (lf 3375485) (lf 765703198936973348) (lf 1946329107)) (node (lf 3825508373) (lf 927847081589604368) (lf 3825508373) (lf 3825508373)) (node (lf 8191327264458147414166) (lf 8855401031261475225664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 103360469008444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 1116978477548199964) (lf 972892974139195428) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 105012487553032) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 990907373118521426) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 107214598209590) (lf 9003074055346641010738) (lf 417827)) (node (lf 1876165) (lf 1008898681950863400) (lf 1876165) (lf 1876165)) (node (lf 1974503) (lf 882810540257738772) (lf 1974503) (lf 1974503)) (node (lf 3293449) (lf 8117459179931387346952) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 972854491231846412) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1135014320964337722) (lf 7969939296925250109496) (lf 8486322021408760414342)) (node (lf 1630345) (lf 981880382318559276) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 105014500835364) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3490135) (lf 7231925398996240449556) (lf 13624500363)) (node (lf 3154485265) (lf 1116978477548142608) (lf 8117540285406610391122) (lf 3154485265)) (node (lf 102157552558725185994768402) (lf 8265123225404600696878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 990896932791222314) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 13086588944) (lf 1098971775351734308) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 138546787287056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 9298122896727891165262) (lf 2040025) (lf 2040025)) (node (lf 8255332443) (lf 990899676537126980) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117288054694580748428) (lf 1080971124227833896) (lf 9002956955159259398182) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 8265123215508996046876) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 8117197971152999383048) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 1400875) (lf 1080977173353726030) (lf 1062952873400860732) (lf 1400875)) (node (lf 13893197963) (lf 1080966172666970156) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 122608834625572) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301739535) (lf 3490145) (lf 7453331363877431509012) (lf 5301739535)) (node (lf 7583637521) (lf 113254932512784) (lf 7583637521) (lf 7583637521)) (node (lf 51132995625029) (lf 9150593966940080570422) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 122607492530226) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 972865490509791368) (lf 119859854393360) (lf 990893079265738788) (lf 972865490509791368)) (node (lf 106115288719529) (lf 6862945485923151052828) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 1080987063388209236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 1098987168514752575) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564833) (lf 123156241842220) (lf 1062942977796210730) (lf 1564833)) (node (lf 1564855) (lf 1080956277062205480) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1004410478438940684) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 1062924286098178056) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1062926485121794060) (lf 11208351879)) (node (lf 4094009387) (lf 1008923977362178134) (lf 9002920942854914785348) (lf 4094009387)) (node (lf 129757137682628) (lf 117653516222508) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194347) (lf 134153237332004) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3482023) (lf 7969903248337021779988) (lf 5570453523)) (node (lf 3825623077) (lf 1116988373152940048) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 927847081992372288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577650871) (lf 972882535221231672) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 1062957271447273508) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 1080949679992438812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043740) (lf 9150666044325327929434) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 118760074313808) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346513) (lf 107214061338670) (lf 8117459203021131530290) (lf 4362346513)) (node (lf 614467) (lf 7600923341861002149928) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 860278798225293332) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 8707691939896383438856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3342667) (lf 81369229459476) (lf 1122437)) (node (lf 59927477723173) (lf 1135030262339436640) (lf 8117513257211776352326) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 1135030259721961516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1004421475300212774) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312403) (lf 3506557) (lf 882796790993436708) (lf 10537312403)) (node (lf 7852236837) (lf 1008911876090232848) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 9298140903429819285568) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 1004421476776607804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 1062968266563715108) (lf 86322065875085)) (node (lf 68723839311931) (lf 8855301932278463594524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 1004393985495842824) (lf 1843423) (lf 1843423)) (node (lf 9445872510601273245884) (lf 1098993770618060882) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3020234789) (lf 1080963977066709046) (lf 882806687403638840) (lf 3020234789)) (node (lf 47834057990151) (lf 8043744278822639026216) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892521) (lf 1004413777510744084) (lf 1892521) (lf 1892521)) (node (lf 3244301) (lf 1098953083654373384) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 6936723446222775697420) (lf 1597579)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 8117540271112959230008) (lf 22542605918217)) (node (lf 1777801) (lf 1135002771930857516) (lf 1777801) (lf 1777801)) (node (lf 15906726059) (lf 105015306240036) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3359067) (lf 7969795161945964691476) (lf 15944059559941)) (node (lf 7583686697) (lf 927833887449874448) (lf 9003074072938827055186) (lf 7583686697)) (node (lf 133605361377491) (lf 864791189650931766) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1099000916034355242) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416376969) (lf 107214597963792) (lf 891810587452260388) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 1117010363385823248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 8855446074954330406990) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1062972120760156228) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615890572) (lf 100066497314860) (lf 6936777505910978658346) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 9298167905236374257692) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 1099000913752653832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 6936642379230459625480) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 9002839847275296391180) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 117658683621460) (lf 8117540273311982485564) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 105558753935404) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 6375997476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3228003) (lf 8117414150532183326740) (lf 13892706439)) (node (lf 3959873587) (lf 123151745122320) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 8265006138411358617658) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 990896933328093234) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320413320) (lf 131954482479120) (lf 891816085010481188) (lf 972878685320413320)) (node (lf 136901614297257) (lf 8855193845887406506012) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 1135039055815114836) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 122609103142986) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 136350381572140) (lf 9003074050948594499626) (lf 1564827)) (node (lf 4362543137) (lf 7084333443002902364200) (lf 4362543137) (lf 4362543137)) (node (lf 8929278100447367282850) (lf 945832893937762316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 7969741112153366380552) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8117540246923703418892) (lf 13356032135)) (node (lf 24741897609229) (lf 1135024764781297750) (lf 1062957271447371844) (lf 24741897609229)) (node (lf 1062970471896088716) (lf 136347495596076) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3375481) (lf 1098959680724140052) (lf 14161191059)) (node (lf 4094058517) (lf 1008906378532012048) (lf 4094058517) (lf 4094058517)) (node (lf 47834326425623) (lf 963875879145603136) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1098983324787834936) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8043618171440365453450) (lf 963859940924637212) (lf 1062958370958917668) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8855220867485170778140) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 122610311200848) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953329821) (lf 1080959579020197934) (lf 9002920932959310135346) (lf 12953329821)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 860285395295158292) (lf 1958119) (lf 1958119)) (node (lf 3260675) (lf 846751502105542664) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 1062930883167944724) (lf 1812045835)) (node (lf 3154468903) (lf 1117024662070427760) (lf 1098989367538090058) (lf 3154468903)) (node (lf 8781650092016033906830) (lf 837765193840148526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1098983323579875366) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 3408255) (lf 1062940778772611108) (lf 3691175955)) (node (lf 11363716799950966112292) (lf 113255335444496) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526963769429) (lf 9150666030031676768320) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114393) (lf 1099000917242314812) (lf 16712114393) (lf 16712114393))) (node (node (lf 121506572230797) (lf 878301994170105896) (lf 1099008059235991588) (lf 121506572230797)) (node (lf 33539064438813) (lf 8043708243428550230044) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 846751503112175624) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 1062968272133914712) (lf 1007735) (lf 1007735))) (node (node (lf 30239724216359) (lf 927848738104918074) (lf 8707746009480191049784) (lf 30239724216359)) (node (lf 12027736550504384708614) (lf 8265123222106065813544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040037) (lf 945837291984273428) (lf 2040037) (lf 2040037)) (node (lf 3326229) (lf 9003001974662858768392) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p35733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f563dc8573279a124c44f88a111fa23cc457889326ca068c27153d38f7213fc2a593c127a3075445d816f1013214c40453cfa79e2a641578aa8a79f0ab415c8bb6a79b052c38c84930a4945463908366a0f341e48a89073097645522c5c56f0b154f2e27f84fb17f14f2632c86570b7d0c5e1db810b062d4f1e0ea854b278b15bc3dc93650dc24f0e45988e391ca238a9e0c56f03aa152c2c353bf8bca18329ded0cf24d612d493353bba1d649bc25f929ca7731e3c3cb876c89531a4c25451978af61b4c20384f2a323422c8cb84bf23214ede70a8f79097e3c929dad0c3247a12fc91753b383ca144c09c44a981d212a29d8c5450a96354a995c7c326564e5c2df53af87be18a42df53ad8b5e006410b53ab8aee144c0f287c50b210da61da8368a75306c40dd81349187144c0f285909053184c040859f047e230c4238828a74f4e549d2c1dd037606629d1c0df09554e869cb939aa73f4e7c25b84af22a54e7e8b784c322a14e767278e45095e392a9cdc053042d4e662bc857b09494e5e2f485e70f554e560ee813499130a94644539387c2037c254507d8e420da283cd39320f212dc83e539389a212fc8b8532b8f864caa9c8c7c707954e3e1f084a88fdf22b43f75251a4a2495c2329260a71b07c42f2821286d70ed41b5538b876a1c841b5538982a2066a9c3c629012e09429c2c7af0d3e1d12147c3b9051d4e0e1d981df078d4e06145937f8cca19842df537d89ba14121f3c3d307cd16563e785949047099c41143cf8fa60f3a9bdc0c901963e3a9bcc7b10e894dde08684f0a6eb00cc1f65373836206ec09b424183da021412043ed8b8a0fb2411c5c50c260f4c0f680810066090441183ec90bb22b442e5371836206ec09e536f8baa1d9c358536d8ed21aca9b5c85f0fff211c3ff52cf8bd64b3a9b4c0f302dd4d9e2e785e50e354d9627f8586a6c71f4c0f383cca6c30e743e383cca6bf1ed41e0535d8ade1ef42438588a6b70f4c2e283e8a6b3173c8ab53578cde453a9aac71b0f821eaa9a9c3dd0afa15ec20653518fa64d4237ac6f50e0e1eaa9a8c57703ce165209fc13f0b96171c938413fa2ae170c8ac413b827606cc09f534f81d212b2184c3af06114d3601783e900ca4d2e3f58856a69300bc1f4534787ba0164060840c858f0c34967410f804a043c163831a894312846825345804a05340e6534391624d064798802a67f078c38ec10d02791c6e38e871b0b7d08560f88214a59f07c4967533d87661f3419d83cea6770ecc1e753398ba21c043065337828e149a23dc57d018211ea99ac84f116f22e445b5333807e036401253318216078c19c813ca65f1c640a58354a65b0ed4394932b8cae1eaa994c579076a1cac3d553278d2603a4167419f8d0616fc36486b4833b06740d8819ea623167c988863aa64b177402683fea647087c990c1fb00ce4c7e40a87eb91da1faa98ec65d0ced4c6e0c680faa6331f0c3b653179192205a98ac7390c754c4e01480c701494c4646288eb11794c3e3088636a61b078c09c530b83ba04e2984c0b102ee060c0e6530786be0732982c3e90c764bfe42c88c991ba2322411d2ff10454c0e89a930185ca488a436c86d25ff23ac42a52fd824604640e652fb8b9200dc26a83eca5f319d433987aaa5ef1b5c08b84f0a5eb07540d78587101623f445752f390da23ac3f952f18dda1be43d552ef836a06cc147879f06394bb632e828ea5d720d447e88dea5d31c7c29a4f99a5d209b41358f98a5d33e341398fb6a5cf022c05847058aee1652379c6f30e0a1eaa31ec5e5045e0c4402d82168c7318f42cc8638a5cb0494971c11b03994b86308863a81b3036c06c81cc88f7199c23d428d87720a323bbc57d0cce11fa3bac7750f1a1dda962c1f5258920862be847a8fcf1f9c4104869915a21a2430c8eb10d91f663ec8860a5bf114c8b552dd91d6208a447c7db10dd001600280030c2608fa431c10d03991f863f0888e8fb71f6c43152db90e2237444648758c7621b447588c485130ee414447e58fca21d240ec8eb1039209646e8824a5b3037c07d47fd916a235c3fe52d782220454012410f8226043c01252d58212041c01243cd87660f32969c71f02a614d2968c5cf0ced4b3e02f8216994b15e4219847a97a30e5c0ef83cc8d73037416746b38d7216943594bcd979a0cc4191832f17a12f365e68ca5064a2f8a5e6c32706662f32966c26d04d6095481552cba2ee09cc80b4cbda2fe09cc80e4c33997a0e0c1b88c33186a14f46184cbda59632f41bc8c430a7a311265eccbf0a7a32f2965cc3f06f232ea964cb15162213f458652c7a58e12bc26191f8a58f47ec25b9216a58b037434482cea58706cc0dd819aa5830774085813ca57b06d40de819a83f707a40fd52bb83e216b41628218a5734aec95e92b8a56f4adc96082d505d24482960d1cd05ae450a818d031201a0b9482752bda57a453416b91d0a5774aec17682d505d244aa95fc7950f1a05441b452bd85b60bc488d52b9a5724aee95d82e105ee446295dd13b05ba472a95cd12d23820b948fa52b7a38644cc16e91f0a56b1e543c992b380ae016c0e652b185460ae456b52af8f261e340ae8534a55b4ab427f84fb1a854ab66a984f91a894aae01f80faa55312c426190e280f30f4c26583e680e716ec2dc807300f20092953c1db0781) (ReplayFast.packedGroup 6 0x516642788b70b15515e01980a8a8ab05141ba8170a8a715343d98588a8a31f1c9f3544f8e2a0d5aa26d32706d1512e30f824ca04f09ac81348638af6218aa24c7cf281d511e46c884aa88b03e407b8024a8431f14a1054438fa650d2a20c56503c2501e3e98592835702cc0d59406a87f054ca0a53ed8f7a4fb49ae543d85120a3c3308250a827158c3e29412a877206c42f5439838604d2a1bc72b0a7150d60f183432675050e0a1816ea867042c18d54318e4a0554164836c91f3227c4004809901223e2a17c14b0a4d50b60da81c3026d50ae085831ca853014c10a54278c9e19daa12d3ed0b11508e2f28214a84307842b38592a83f158c2c9541d82a614daa0dc62d08c150663898526a82f211c47b5415886614daa09c1e70b255046219847aa81f07849e3540d82ba1cac29b540b880211f4a04c79f09e5501e1ab8237051950169a18170a8074cd42c45401828a05c29ffc1470e264ff62498524a7f7197414653f98cce0a329fbc7e110b54fd63898524a7e7070c09e53ed8e8e4f9646c88b0a7c30ecc1e753d58a264f360f28704a78f15942c953c590ba203a9dec8bd115d0146027805103990026004880ea743173c306538183c64cea9b3c1af11814d9632d847ca6bf1004279534d8cba0a2a9a4c83f06a94cde074869305a14cae005801701f54c8e3a285c30e8d4c260f8932a850f0ee41434829807e4c220f6c1ed1051043e1db810ea5eb15bc97a530587a64c1298ac1f127d94bbe35e93d4a54f13fc9e250cb87724e02482c1f12741240e1e9934c920300b499148ff83e24f9247ec4ff278d23ce84493bc91e31ee49b248ed8b864c52475c2a7219523962b893cc91bb07c49b348d787564d7a1f6c3d307d922e61e99348915b1f4433b48a38ae24cda218c1b725dd08fe0f6823e87af0f5c21845898ade16221fcc3d507f10ffe1ea83fe86170ebc185420583d60812216c3d708590c1e1d7830686a70eb41a9485387564a9a1e0c3ab07810fa61e983e880f300dc03c43e587a60f9224cc3d909310fee1ea83fa87fb0f541fe449587b2125224ec3d90939125e1ec84968a4715c429145278ae2149a236c57508d92036429880c90a3214c428483d90a620f20d7c8b9035d201e45c880690ff22e443f48479172228a415c8471055206e423881a8ff7211c3fd47f1908e1fc2004c8ad001122ae45688aa8ff322b43fc48d591ae235243ec8d710f92246472889090632394418489591ca225246cc8f311e1228647988a0908323cc420482f91e620ba45ec8fd11791f8e47e87e2913f23f444f487991fa21e241fc8fd107d20d647e883491a3234446c48a991a222a244ec8d11139229e46e88a6910b2374442487191ba21c23fbc8dd0fed226e476889a910723b4441481191d620423ebc8eb0fad222647588888f1724143c548fb91fe1e2a460c9030f1522fe480878a917b23ec3c5459f917e167a408c8bd0b3d203e460859e835f203c0d7480d902206ba405c80d035d1f8e40581ae80131f8c00447df8fbe00223eec7dd00111f5e3eb8008900707542b78589116223cc401814502de23c438a8745115e23f441f82e706a90d461d6835086ab0eb41aa4357875a0d5a292c5710a4913862b984e089c715cc27144e58ae61392237c57508dd10ae1eb842a885f0f5c217442987ae10a224dc3d90935161e2b785868b0715bc2c145858ade1612954c4cb2551463e0ed918ea2a30ed48a852e98af24ba22cac5770b294e461d99390879f079c1e748c38aee230a9cdc1f127354dde2bd9376a75f07cc9d7507d876a41f29d1c3e127454d662e99358858f17ac163535d83b24d72120c61704814d3e349934ea5f70f4c97d532f875a4cba992c3d526494bb61dc92eca5a71584969428b87720a2a148c3b9052111fe2be847e849707cc125424f83e6093a126c1f3049914c62bc853088830f7c22046b983ea1ae223cc57d08f111de2be847688fb15f423e4319876e0c6218ec3b706390c7e1db831e894b0f84252436d876a0db21b3c3b506cd0d961da8364842f07c410b421383e2084a10cc1f1043109460f98250859707d416542cf83ea0b3a256c3e10959129e1f084a6842307c410844f58af613d2279c57b09e513c62bd84f086370edc18d4bd1876a2f42169c1f505a50b360fa82cc85a307d4168425383e6094a206c3dd081912ae1f084aa89db15ec27644ef8af613ba1e4c3b307910f2e1d983ca878f0ecc1e345918aee164229cc5790a7114d62bc85348a6715e429945378af214da2c7c5770b1d16362bb858c8b2715dc2c953db87ba4f829ecc34127b54eb628693d8a7330f849cc538783e64e1a2dec5bd27594d860ef9360a5ef15ec97b532783ea4c9a31ec1f10c794fc62e886b0a7df015c10a53ed8bca085a9f5c5d10c1a16b435851919076225e45c88969073239441c48db90ba236a843d08723214fa60ef83cca7cf078c1e653e580ae4f7c10a53e38c7e19142df42878f560a1c0e653e180be17ac20653df817a02e401243eb87a60faa9eec5af003208529edc3b70d9a042c18d518f8ade1efc2c350cb85520aac57c5089a11212cc26684c92191422684484c1097a432a844d0e109aa498a254c3e109514216842918f09aa4222842c4cd09924212843d3db210e13548c653db898212f484253d9821a465a9ebc4c124c9)) (q (ReplayFast.packedGroup 6 0x68c27152cba59631c42a08b5aa59714fc2a68b52a0c34b2c136826b20c1526e08b84f4a9331af437240e781ce038c0e6549783364e240a78250a9230ed40a881cca8ef02fc32d9476a89b05441b54d5982a610e429b4d258f1a1c9439492d10b7d342e685848316292c265848d59165a120c6924b099612121c2428d2096132ca42408b08a883199c060847c91b717241f488db0d5150be57d92b116591f7e08287dea84b022ca0bc61f049d4e2e1cd938aa7f31c64a1753c782a241f2571c32315c54de634486b4a55f051c2a29368835f041436281af10760c22107c0bd041e0a3a8b4c78d255d355e01d80b09a9f175435848258cce209266ac28903860c7a5b6c62704a1200e3898746879f200c0b7409d813a0f3c34dccff0d362bea576c46d10fb21f445a43cf879e2cb458a8aed072e0f1c1a18aab05562b0a576caed16521f4c9e34aed95da1c5435387b10a921d14477883f16d9334615f932e96db2bb438a8ac30c6a0a641558ad715562db453d8b7915c6068415f8354879f0f3c1cb83c70686315460482a918f10f3ea2083cf06860ce41908c551ab2335469e8cb918121ecc38a86a70a920afc3a288f510620bfc0fb8c78999703741654c39822e13ca1e7c3b3079e4cec3d6878f19960ac463a8c5f18721a9c2a487150e8a4f949ae4ccb9ab2335469e81d90e2a1a9c2a4874511ee22dc2c48587090613dc27c8d250286353a661c10d09e5315615b82b117712f562c38ba1a7ca1d123c5c83d0f152de63d9942496db12040808b0896c74f7c1474b6187c20f7c299482581820a3a3efc6c50611040623d93870e21027604e810116f220145ce4101813a1cbc0808b29165a2bec3e9933b0d662c542a786a701e61f7c591855916c204b42c847df86421c4c9bc88f5106250d41818aab03ee2b0a080c09d0e5e0744080882519f61acc673854f0d4e03cc3ef8cf50ab20ea492347df828e1c4c3ef443b8876056c29b4b4188662d025b0c6a701e643aa5a0c78d0f222a5e29b8a7d837a208253dc337267625c63c7879129292096402882491f320240b84825856231d2402c51326a1200e40388448fbf05bc40493788203074404e8cff1ab231e41d983cf06421f4c2c9853b0ab2355c69e81470e261a9c0799369100a201c41888f7060609b43a4409d813a2e8454b82b116b1027604e8b2d02022b5c14c8ac282032cb42a681d50f662b0c31a810116121204a2988b111b25272282d05504d645a2080d41108f62c8c21187131146505c3a3409d813a0404282869b85623122282c2b10a0a18ce1528c1c8a0b0ac428282b706862ee2282c54d26ba22bc43c88b311220ac4243933b0f1a14143c0871318de0574a088c55016e11b421185390922317c35380f309b20adca4b8bb88a0b15349ae88b111b20ac43d987450d4e317a080c54d03aa0404a2988b12682526a080c4831a4a04043898d572822141464d4527807e4b9a282c29718f104062418d250a9a075463c80a102020a5c64d4149807e02c2080d41108f6355c21181471146027e47c8170813b1ecc04e8afb19fe330c5bc84870a9a200a04ec09d17422a5c5b6944d090e052204ec7b30ade07542a6809d165a2bb41d681450e2a200c2408b09013e2b5c329810106722b8c15f8355108a210445b88fb0b0e1aec2824101828a0eb40ea856f26761e3c3c8810115c60afc1aa8845108222dc47d85870a0b1b1427b8b1f028704349af4101828a07542b78101115e20042c3816f09ee03b4a3d4101828a227c4b780b31042108c21988a31645027e23d8711084610cc11b8b2306ae1a6c293409d8a9a07543d9856f0c6629f453d8cd5075a051438a8803090634944128c9b016a25c419c8cb9057e0d5442288b7100e06bc2c3814302e24da40808105013a027c282889d0fbd25c666a8715028a15340ea856f26761e3c4b8880126d234f24b8c83f12de0d5415f8cb892df0eb441f87e306aa03f415e831a904b051423d8711084610cc11b8d5706ae228c34dc847108918ce2a687b3090e200c15b8bd5068615343d9848710060adc5ea935d11624d040ea872f0d66332c35380f319a205d486f9293018a04ac7fb462f828e14922cfc1bd0a6d052638a83ad056e2d040ec82b1054a25c44b787b30ade1624a4c93ed115e22c445e86330c5e20fc46c869b02920cdc5b182bf0d860d4c2cf882527f20d520a4c6bb16c225c44b7933b29221e441aa8353292a052411f8b63104a1b0c2cf549d8e961a9c58a549b98f202840ba80f31a79524e103828b05121e7ca4954998f0219b49f6549789ee13e4a4b8c6899a313dc27c8cd1292f01ec99f5495840e0a3ca49c1c3063951362a48b8ca55f0574a2692aea9230af415f8b63040e0c629fcc149047d1c4606093f88d371a6c3889378a91f00cc1f4948d814a1fec42f548b90be0fa20a1c0ef028552263ce8772a90f100423e5463876a518aa42c03d00a20092a41c40108ed52069f28586a8ff174435a54158e3e5052a3ec40508f151ee0858138a8f3168c2d986b4a8ef101423e5475914222c2a39c171100e213aa38d43b07d551be10782c30049513e0a2944ea8db05340a78024a89f0e04a27538b82a24e2aa35c78f0f2e1dcaa34c7fb119d519e3248772a8cb1b3c3d554638e4a0da4a30c68d0f55517e0ef945d8fa20f32a2dc1df2711) (ReplayFast.packedGroup 6 0x390c1da83b31cda39340c983a30ed2395c26a8dd101be4aaa76fc4bf096237440968e469cdb1344730cdd11b9b00fc6e64cc79c86393406f8cc69c73168ca884dcd831a4b62663c18f01f51ffe70f8da30ffe37441da83b305aa39847144c8f8fce217a3ffc2d91c3d1ea63ff87a91b4510be22a844d1c9a38e404286170a32126c96d842e8f5339b41da83b707720ecc1658ccb059a006c2d9868904a6386c6e683a11c8638bc6e884bf0f3a0ed43d4879507720ecc1cf819325a639343b6844d1c7214646638c8f047231626e6ce571ba20be471447ff857a1ffc2e685cb2a091ffea7d943b0ffe3b7c72e8dcc9dbf50eca7d87ff05f636823ffd4d51dbe0bec01c8e6d1ed20fac42f87ff1cba3ddaa38c6130c6d3ddea7f83b507660bd477e839f02c203d27b4c4cb097e3da437f8f769dbf39b476f84bf09aa39747bb4edfa8e20bec1da83b705de0b343448edea9db0fac97f8636a8e30edc1d982fb0696397401c821b28e207ec12a8e651d3953561da83b7059a39b46fe8e5d1c2612f42d994ed1bb600e4572821d04aa5352a7fc0cf2a4139761da83b71cb953ee1da83b7199553b61da83b92a05538e0248068a8770af41da83b71996541498dc2fb1bdd4c5e13c81fa91db184c4764ecda62e18da742c8190fde542271ec0830859366e11381fa9afb0a5c1568c869aeb1fd43f5806695cb35d41db83b9271a08bc5728d7d1c46547c6e84d7d95ca35d41db83b9271a08bca838d7d1bc60b8c7504d7d85de548a572c3b71aea0ee49c6822f04622b946cd8e3d05e235f271ecd9b15ca0bc46cd802d1c7a2b942e583b71aea0ee49c6821b045e3b34742943b117138f66ba83b7077210640db938d046208bc0e2813c9b372b946ba83b70772179410c8047271a086c11782311ade35e420c8e2f0b9254941f4885f0fe2019c0658e3c9af307140db813c95cb0edc6ba83b9271a08c40db822f038a53b45728d75076e0ee49c6822f1c5e3b3479092c505ae3aaa572cd75076e0ee49c6822f04622b9498d8d7d1b364b1416b8d78a6372b942e683b71aea0ee49c682312a4a179410c8047043653ea572c3b71aea0ee49c682312a4a179410c8047043608bc1d98d6f1c46395c572951d1b46019c3f8885f11721714728931b1c520ef41378ab4a63707140db87670d6638d637f813c95cb0edc6ba83b9258a387c2f28219002e002c572931b1c512b961db8d7507724e341188d6f29c638d41178e23076a1e9c0e483b3077a11f471e80cb15ca2bbc1a784651c3653fc71c5525807200bc6b7552181a25482a91c2d72a0e377aa90c3b5076e39b416986891eed547e16c95071c3d54760628da2a9ef53dc0fd4e8584aa5374742480f90d2203aa6ec3b5076e0ee412694dd0495546e41c880aaa332e941508baaaa2f0ae41528c80aa2b17543b286aeaa2714a425255118b661ac2a87c687272553eea7d83e8aa1b1d9c35b550b85ca3aaaa84c04b00d1541e1da83b707720b3416585ad002e0862a82c3b5076e3c8472e8eaaaa07022c129550181020292a7fc3b5077253f6314809704a553ee42f87f100d153c630b842ca9cb1f84433531fa63e07eaa71c3b7077217ac02f8218a9bb16ac00a82189cff021430b842e9cf7020c0544e718d0e1aba736c3b5076e39a6074869305a539961da83b929e1385e1da83b9289535d66ba8e169cc306341cf4e5d8d120b326ebc081015135d6a6e94e51cba0b5c73083491ae9369e3fb88169aeb39a4a728e5d05ca39fc16e8e6505ae39841718dd729ba086c0948d75005a369c40c81fb0b8e53ec73d4e69a9ca39741728e7f05ba39941718dd7076a0ecc1cf83a1031a1d9ca714da7a9ca39741718dd705ae39840948d75005a1fbc42e8da71cd217341f44da7a9ca39741718dd705ae39840948d75005a0b9473f812d29ba086c0e287a703921e8c2ec86b51ce216b434380691b4e13c4023804b088e39b4410840ca9f71d9c35954f98d0e51faa7bc81910ba0fa2a7ac18f255553ce3b286b29ce301b40638e70a9e3022c12554ef838a06dc03d94ed883204f2a75c4e7272553a603d813ca9cf1a0406b8498a9cb0ed41db82cd19961a246eb82fb1cfd538e73d82791b4d53863b383a0a9bf1a1c9d154dda9ba39741db83b31c2e0b5c73094df069553761da83b729b9537e17287011cfd53761668ccb0d12375c73f82fb1c2d08461db83b900a60842a6dc38711ad53661d687151179535e01c94d587ca50eea1d81faa9a707cc0f8828aa9a31f44a1a54618d225182a67c6bf057e0c9c18347478e2a1d1aa66d0a9242a0bec89954cb836a2082a64c10d026d531e29f87130f660754a29839317412bb60ec80b715da162aa62c1e3078d530e024802f00d253069a583e6a97f0574395853497ab1ecc5ea54bd8f9652d2a5dc1e5283f1f14a0f54b9828a1c541aa540783ce501aa5bc7b30a7e1622a5ac1e10b2152ce3c892b5051d52c63628105061522d61a288b4a95f0a3ca1e879117a152b61ca8381186d52ae2a68170a95320e442154a7a296089c7f354a5908223ea9f2c5cd07d523569f2874a916b1f3499d4787916622d447188d50dd21e1c338483d907a22ea999c08b03e64ccaa02c1d5028e1504a028586a9471afc18554a184e609b4805503da07a09ac89c549f8d3a4a9aa4ec6bd2932239c45b88970b16))) (q (q (ReplayFast.packedGroup 6 0x41a426a90f6ab9b0204309823eab9717241f555c981b203eaae3c437017611e261cc6d7187157162ef85e10f553a8627f8ea0ab871afc18455c18116021c146487d8b1221f423755bf82a614d2adec1e10b1d56ee0dd81b3032d56e63108440ab6f18642e785beab6b01640e6420d841a0c72829d0531f2b032c0648f94a0a73fcc0629052ab6756cc84f82dd20f556ce17a82df224956c6ad882e305f6478aad8d0df05ca426a84cd09905ca0b8c8695099a1320bec8ec55af843a2b92ad6d46105a1464608286c506460afc27191910fbd56ae0f883dd0bd61c6aad4c5410b0d564627e9590ab4f229c44655a58ade15cc6a555a3857e0c0232fc65f0b7d56862ac84331682164c0d881b50a6e1e6441041e783ce1f4c2c8559f81160942acec7910f321db275fc7cd1d7d56560a39594ab372c042408b1ca8eb13e447294750b0956660ea816eab2f076424194b6ab2b07540b8545583a65152ac9c2af05722afaa1dd43b1b6d56463dc9498ab1f3d44a938e9eab1b0bec1738e20ab171374a735589831a149aac3cbeb09fa2fbaac2c8e30dc9560e34486b0ab030bac7165537aa6e5262a02c7b9280955feabf8e2105ea3aa2abfc2e305be38b2abecd091a6e120c589557b80020faaabcd34f1c8955de72d82e31d9155d61728ec0aae7134c2638f84aae3131c25d8f6caa9b15ec2be954caadf071c0dc8136aadb0e6c3b8556b81ba03eaab4c18d0291559e1b683a09cbf15ec2be8eb127b6397a116c22d27355596045824eaa1b1754a865563aac60b5c1748ea8aac73b2c16e8ea2aac31fc4435555f9a0a152468e4db98af215f404684409b5736aca938db8aabb3e2c7c4873f1dfd556e167836caab33d3c28c8f74aaaf151c2a68d2e9a7f1a9469f55558926341a480c04912013a6e13c825f1d35554e32483a89f2715dc2bc8f92aaa31194a9a551f832215dc2bc951eaa9f187c128554d9c324f6c71b4dd18d123742aa5cde105ca3752aa4cd331a7215045c65547825a38929b3c51d0a364d9aaa2c57b0afa3a049ed8f3a895b15ec2bc84aca91739e49ed8f32815300cc05487fb2915550e30f864caa8309ac722553f869204f2a9ec519093554ee06e82d0aa7309e4722553791c622faa98c0c708ca54c457f5535809a17741fe55338af615e42539399002e16b49a955318af615e42be8b0109262c0aa97d3c30dd1202e44a880aaa5b064c3b7552b890234c2476c26711d954a62bb8579171e34d42a08d3aa60b171498255278af215f4a92c0970c521102a91c0dd0d120b42a90c85b07cd547e3b4856aaa3b15ec2bc8f9aaa0f087ca6154ed8a2e1acaa6ac57b0afa5354a768d1309062c72a82c57b0af214fc2a48d28a6d715ec2bc8d2d0a7a351a07ad36b01e9540e281889b10ad53fe9e185828147019405187f70fd9529638c94a519a153b62bd857d0902121c58054d58aee15ec2be8d111a92121458d531fa63e01b2256c0df0959526e2bd85791f3950ee25e8dc0a69f1a1c9cc4f9d81be129a7cdc3e1269d3e4e3b581910ad53dde3d9874a8acf1f142b394b49ed314fc5c34edf8e5605741b54ec38c221714a764ebf83c60d1c99d4ea18ade152434e88f11d3b4f0c3724e97867a0c72741c04d040939b62f28e06908321041aa4e619cc20b941738f9a9cc33e7417d8faa9caf119457f4e518e3e14c2726c083014903561ec80d500fe1f5a721c1310242073270fc1530a71386e1ac82d09c1b020c308842c9c0f0c3410b4de98dae526a43ac0830c2221d42164ddf806200b47c94dad843a07ea6d0c3b5076606446f44cbb8a524e8a63fc03927c91ea609b8233027108f63dd823b87821ffc3724203876a0ecca704201885e1ea41008eab05c637ba004c23d04760022100cc7f085e1ea465d8dad05c63682004c1eb0402080c0044ddb8e064db265dce1f1976377c26884d51d7e386c7634cbb9c3e32ec6ed4dfd8ba21a1c6f1c6ff0d6932ee1718cbb1c0e0b9470d8e129977133c25b84c31c2637f4701868719760b5c6f14cbb8b9a00e438186b326de1cbc70682611975376e7328ddb09a2135474b8e1b1d39387e7328e1f1bb639941718e829c3f387c7218ddf05f63b1a721ce1f05ca0b8c7094e1f8b9a00e41da83b31c86377c1f5885f1036387c13083a10ece3832721ce4305c60ed41d994e11d85126e06b849a9c3f173401c83b7076607ec16b821b1c3e378a721c26105c6173401c83b707660fac42f881b03f60bbc10d8ea11c3f1c041a54e1b876a0ecc0c98de98ed20e8a24dc681093531fe21787a918fe3a941718de89ba31d946d1c5d50d6d31fe21787a918fd331e2e6803907d131fe16e82f51bbd18ee309863a8fff2144474442f8f52387c21787ff18fe374265dc613260931fe16f8e288fff1ea47178da30ffe10bc7148e231c3e0edc1d9812d1c8e331c63f82bf06e2327a63fce2f025a391c66383b507720ecc63f8cbb05422b9a663c03f0962130c663459b8b360faa217c7a91c3e38bc3ff8e231cae390c06b86811b4639341da83b31cca0e841cf8e1b031a064c6e88e61085e3942730c0371c9a1e743ca862d0b8a1db41f5885d1dbd395e6d18e611b4639347368edf05ce395a76fc8cd076a0ecc73283a11c361cbc3b38e510b8a184c12d863a9cdb00dc1da83b310ba0b9c72b83a10ece0fb47284e4d9dbe) (ReplayFast.packedGroup 6 0xaa4589564d9f6e096c7d4564b84e6096c80356499cc23ee2b23d16b2c8209cc141956520295916afa86032c0d590e66e848319f159068b5825b221958fe1e087ff0dd157d6190836f05620a64155870b0c062a6c55586672bea2a7ab1ec4ff162558ee27f8ce49d3b1a7c74e56398d7e1a9474ece9d0b1558de34f94c69a7f1a7c69f56358d7e3a82b06c1bd2c1a0a22b17c15d02a60e9a56ad62f15520a4c56a562f852e0aa45e3562b86b60b426becd7d15f20a5456a4c87854e0a4c6435607ac0e23ac55456018fd2019aafac7b709ee144c2868aa715462a8424086a52b22527447388e1116e20bc2c184bb060519ee33d962b0c061e44b0095f4ac5758ac03d962eac671ebc34f86e4ac5f58ac33d879f2c5258bc63c85d1082e107c9a88c732c2a577c8bc561589fa5854633563189fe3172b17c3472c5158b631e81ccac5719ec2ff8c790ba22b04aef8fb9019645b2b14cc472c0358045db5613a2da0b6c890467b8cf6584cb13c7912701456eb048c2b0646312233dd6130c0617fc33d8417083e456a9acc2e722414d5e1ac959ea25341fc8bf82e72251456e9a885d30ba217043cc87a50f2231549ac866f26ae45b48ad916709920ce4094821120ee43e401b83eb10aa1f6499284fd2c4b2afc15b8bb4a6b331549a885d10b821e643d2879126b245fc8bb915f22d6132419c8129042241fc87f803707d621543ec93252a6a13f42428abea203088c880467b8bfe180c2e88c552c4a19bc8b6867b056e4f12b12c5ff0c0631542e8917f1f6e45ac06593c4ac472ebcb10c2b71571587e0be80b0ac2f585c14f82b7155d587602794aeac37207c4349324ac3309fc5d243118622085ab0bca99054a2e92b0ac11f09e551660ed9458ac27180cafe561190aa583e3ec83feac1b0d7c049943cac170d7c1285609864e0cc4610560581160a22affc39905a1315662a8ac2abf757ec15182b5174957ee5d5829f182105ae0d4816aabef1e643c887af0f7231ec63985630ed957d69c08c46abdf0b341678397279d57b655c82b9187d4cd68c7933510a551663df945910a5577e3528c5cabbb312463ec2b91585027604e8c7ca95b318434f8c5ea79f006c05853c58d4a2ae2715ce2b054a0a8c55a4e2b98220ae45574ba385722b1233dc6a5175d0f4e2d187990f222e8c1e983c90cf609c412d95e3225a441c2e8808b0ede4534127828321ea088471593c5055a4f3c30095f6a79f09c412d91070b46578c045824f050643d411086670ba245343cc87910ede302c5f487392292112c8a0914308ca44fc2ff84152bda1b7c8a353c58f220f245f086012be938ae13895fe8cf71e445d183d307921e6433d8c471c560ef42e8876f2bba44ea715c7910792311c3cc85d10ede31ec7158bb70c0257bc63c4e2ba25a1e441e4832f188d19ee3c887992bfe17443b7867b0c065782713d52f0b1519ee2e8866f0cf530b61038e9687a717441e94737856e2a1a1e9c7990f221dbc1e986030e6d1cee35f86e881571afc61640a78156000c053473784e21e44a5682710cde578433dc73b22d90f4e3cc87910ede0c848a695df2bc6180c1e94631805e57ea1e9c25b220e168c045824f050643d43c8960507a64fa46ab8faf04462aa42edc0cb22850f4eb0283d318160a9c68043d38f22581412d91070b46022c127828321ea07ac33382730ba644f41e98e2b1c4e170432786310e6e1ce4398914908964504b0482a7279e2cfc0e983c1109e212440388bd02ea19ec2ed93c525f558265f08cdd04463ebc8a18465082e44fab03c2ad05522f82b02c2b10c6a0aac55655df8c061e44aff8bb72c02577ab01c48318a558061598ac0abff19bc8a155fdabfa2ad415a8a98abfb0adc15c8baaabf7019c9a588b8abf34f0c2c555e197760adc5624ba38ba2180c3cc87910ede452cafc8ba30f220aac9e795e0abf31e643c8876f229652b48a595f9056a0e1c5dd55f98f224f9c5d582b7156957de1988b2cabeb340434f8cfeabe70e1c63d55f18542306aaf7c69f066247d2af6cc09055e2f8a61dd5ed070e0dc461d55ed985e0df462555eb8d4e1a9463e55e981c20b3a5d1c391071e0e0c5d193e91a01579e1a18c46abcb1b6c35955e3abc609c4137901aabc74034139914aabb7168c2d095daabc30ac4556839515092ce65f283951671577e9f38c46a95b31eca5683870726311c5e88b56a95b31ec61b94ad06ee4fa462355dd8e7631eaaedc283042a005412755d38126093aa56cb57295a31ea0a6c14d01d54f3e9e793e917c22a741588baa835f15cc0d7549d89fa5272692c7991a4951be0fa946e83db099c0f6410f8b72043aa3ac53d28e9535e01983e89d431ebc75054ab8b9a535a576c48315d94bbe0ea94aa920b13f4977421184222412ae7d5d32b9d576626495caab6f177cadb55a983aa56a2acac5412b294c5e0189316aa0b00cc1f5536baa0a4daa970c5c525c152ce05e94b2a7ff15149ff48f18ade23c2ae6c2672b99575e3e8933a841b044c1064e9782163a5a6efc0391bbd52e61c094b89ab3157c6ac545383aa514aa0ac55d282950fe2af943ea6eb0f4c9ba48538f7e214a969c57925a546ae13482552355575606480cb1f19574e14e829712f15746ae88295053625e2ae8c9830526269aae7c9110526245287bc3a1075205441b65069a202)) (q (ReplayFast.packedGroup 6 0x954840409d8b9e02728dfc55b0a6d466e6be8e2b178f2b04af88c46907720ec5e395fb188e0a6c60d5021ac1a0732741c02d263d233e1c29334918b30f415c8ab68ffb00e4a7b409d8c060272002c6130c6e231446792dd103600140fd40cd8ffa0332730c5dd1d05369e61082b9156123e6072962a907b074c1c688d690772f1cafd8bb6842300c4108950087a700c405382119b4e07ea0bac14711f2200a0b9ce611f4a0b8c7e5416b82e606840ba409d87a6084404e821d02d609b4966826b2bb640820b5d5fd0f224e0441e8ac12c2e199c629809d043a0894afe879123362d5c9f3836f107631cc75f833918f230a4aef86bf02d61b9c37184f70f5e079c2b18c7a82d702dc327879f11ce237c0b5887f106a032418594b108de03f463383f30a1213ca41dc79127ce074405b864f0f3e120c75f833918f230a43dc83af0d7e4d7463d8399186e051415f94cf035e20ec633887f021a143423783f309e5466eb0b866718a615d410e95fd0f22193c5e89361186e31ec1d687151d7e0ce463c8c290f5e466a41ec09d2c2e199cafe8791237e4e042e882b70556087455b8737044a1e4475f833903c6315455883cd0f6e1afc1b7883d157e4f1447388df100e20d4a58830706162aec17181a3035214240b7853b03cd20f635f87b70f321e440ea848126ba57841cc876d156614eca67883d0b114d7634f945327861b8a8dfc09d0556585c33382b7156e15d410e95fd0f22193c5e8936103be2accaf0933b0e2a1ec41d68ebf06723154558919b8d7e1e2e3c594ce813b174404e503381e64f4a04ed5fd0f224e04b359033013a2eda819c26d259a09ac8cd835920ce0b94819409d813a1cdcb3595fd07860dbcb0b86670f321e4454c962903a20ce45d391bf2bc20e643b68ba90a760514b3a816f10024d0441f88b119a24d745d9855b176946feafe8ebf17720ce45d386bf0f6e0c8434f967521be04b437188e7116e514c3828bb4813b59acafe839723362edcb0b86672bfa59ac1cb919b175a15d41ce83c306de0c841dd864f2bc23afc19c96730139466e2d285a304da4b34135825120ce006c17282d120650846afe879127020f4c2e882109f870d1c3594211a37e089c10e96172cd657f41b783210136466c0fb821116ae0d1c63c95f72bbe0ce461486bf02d61b8a108c3c306de0eec3c8879f073a05f40c98347013a577c7e18133042252d48cc84172c2a31ca8cdd1bf044e0874b35836f0642026cafe85a505560adc8cd8737068e31543db833915621afc0b593c5a78a1b8a0b5c8e711be201c41a830706160b8c0d1816aa337585cafe83c32cde0e741cb817d2bc20d1c62a869f1f86084419c908b23360b34171866f23c53f0eb2b8fc2a37f1744b0b966b2bfa0f0cb3785a32cda46fc5db566f8f4e1e940c69676acdb57f4b3583c32c2e1e9c3d2966f2cda59de0a4811b017202240e6566dacd6168cb3691bf84da0954850d0a105f60b8c8df935723dd4286876908f05ca567c1ac90a0acdb57f419c95fd2c2e59acb37834718aa199cb1487370b4a59b4af0869f21be59d60798baeacdb0e64b36566facd657f42d18397031a567cb37826d04aa423c17d91beacdf59ac0c695fd072e0e7419096170cce193c5d696292bc215d4b378c55067259ce34f87b117522e9c35f94d92ce3237c371566f8b4a0cecb36c2cd2b6159aeafe879127cd58a654c848517591cdeb1482ab0e6d58a654282b11665585e56a9617176e2b0414e8c1aabfb321cafe9628acd34f6c9a38288accf1e44a1a566580020fa2b31c32715b5598615782b115e1597e15782b115f5597688c82e720dd589e55582b1181119ee67f832719450f4e1e996270cf5596e15882ab1541592e8b682f320ed2aa65548a9f22531204553467b8c0619ea6becd7d055e0ac414c8aca8cf7321c33d4fb980b6085a7d3c22b04423e9a1e9c67b07a63ee4b2d91290466406caed83c30f4e1e9456a82852c1a57be08f81cca037592c80d51299f720f4c33d965b007617442d285a32ca60ce409495ef2252096c835910305ce445ab2dc67b1f7208cc643516185ce41aa83ad16120ea0b9c88f56598112587ab29d59f072e4b9ab03c14f02b20e9a56acad505620a641558a9a990f581c47582af05622a72108c7990f4a1e4419c821084e745ac1399014978f2f1c157829905562efa5f0c15d06d92f1e6438be1052a2f1ab23c05f042957d69a5806c8623016c1884fb98c060f4c33d96472bea3ee4b03965326a22c9ab2bc7990f4a1e443cf863d050d594e1e9867b2c8e57d47dc85ff165a2aa4b29963d2cab3ecc11190faaca71e7c31e95db2ca613ccb2284fd1639591e30185d12bea3ee42d196070bfe4d441548ad50cce2fa4b038c030906591cb2a5653ac0e0ce496755f59f7257d2b22d17704b64442afac2ab05320ac415785a30ba617fc3018aab153a2a6c9a88667154e2a7c24091671f62591c8a784ff298643e2aead61f0399406e88a825920353ee62d195f52c8a174438586032ca65954aea8aa9165a59448808fb8abab0aa406595d518123ee41cc9656acab3ec487c916d2caa088c1cc8c092caf1a7c60555d5abaa032cacf964cacab45acb2082732b3e4052b29d5f50c061c2c2e885a32bb6591cb2680cb165a59448bf825b222d59463528b12ac0b02e4b02564f97e2) (q (ReplayFast.packedGroup 6 0x233e19888cea99f13fc3dc81e3267650d41908339176e30a40ff86bf0d4a1b9447388df116e20d49e094cf16ae2f4461b4c158f5e5a5460a83ad0e2a15cca9b56b98b5a16cc33456298cb2195c290809d2c525ae4150899aad73196432b8521013a58a49e482a113395906b208baead6f30fc60982a115715466a8c8ac4ad2b2accb4a8c0e982b2aec5d8829d182920260b7880927095ad60d984f0ac334de418d55d38ad21924ace5309ad660dbc32b87992ba64c241c2894aa6131e9c3cc87a50f3e4f2498481f303ea5862b59c38506e22d22b58c36f06f6574c61756af8d624ae218cc3a1187647d2089c31b0632044c10a55d3858a0d9cae98368ac83590461f5627843a422aa9bc6bd2a6d5866b13831ea33346ec8bc9199043a5862b56c9c3138a16fa60ecc1d18915aaeaf88ac49823303c1b88c10ad2706c41e656858a9e5a12b48d6911825564e3d79592acaf238c370559383aa564a9b4c14506f64da2b13c1bb06d957b630c864cabbb07c40fa8318a7874f0c37355938726153434f96930b0d52e62b993ff0e2623ee45088fa8bbf177c30643cfa9720e040a283ce8cbf198c32f4e2b8a421e443359617286a38aa290cc410a41314e2ac8c6c90f32d5c1c68c7a8dd71ebc34e86e48617239c46f887f106a11bcb0a830a8a43148404e86eb0c1619745608c7303b2199cb2b8c5d18a602dc4dd89bd26fe1e44327879f18f21ee427f858b116622bc43c846f07e6564ca1a8c2d1986311c6148c6706562bb2ac9c6670cba31ccb2b8ac118ba31e427f81d90f72162c45989bb137a4dfc3c8879f286a30b46238c2906562bb42868c66a68b0e4c5a54da7a5aa4d12290c52118831e449ea4aed91c6589c34b9498937f082403048c587c20f744d88de91341148629089bf2b263112290c6eb0c1626fcaf686eb0cc21994333809d0f3e577446296ab185a369c29084fd18820ae455d45218d7e12043de85210572076c1958abb26ba22cc47196270d2e1b92290c3af09021ef42b787990c9e2ad462081d9016e2bb4082935d084622cc4578895117a1f8c27181410a42124429c8c42abdb26fcb5695dd09fe57b2b56c9bf0f7a1bac33086650cce0274327879f2bba2314b5584810a1a30b466193771b4e57b41f9849f2d5a076c9ae88b311c65a9ab56cab51886076405b853d10f95aaeb1482b9134e26a42df56a987c20f742764a7b83ea0f8434985be937f1e44a1a86ea88630cdc53d8207086126e64df89c10b7d26de4db89b90b7d5a9e195873aad4b156429846eb8cba1bacafe56278d8a04143cc879f112a20e4b1356a3858a0da2b50c2e7224958e696b84f2ac4f138c3ef84912c4b0af434a55e18d0e1ad2375c65d0dd62014b1246eb8f22078c99d83390642197475f86672c4e588c62a87b909fe578456086eb1851578662a963909fe1ee415b8ab10e761a9435f88e711fa22dc39b909926c21524af0563989fe1ee454c8ba70dd70764b1c46e78dd61dec3735629922e24542df5627acae58a415b9626ac4b58946394c5598aa31e2b11d62318b95a660f2969aac830a6c60952cda59a2ed260ecac3054230725dfcbbf157d46de8db96409793030c0e6482d8d3e1ee4b4c42ff857e1afc17f96a1105a06a45e456a185fe20b4417883f11c20d543bc86e2a69323bc0d0934889b303cc26c4bc9906a570a56bcbc905520a4c56b4bc997920a5c555569f8d4a1a7c5fa5679acf22ed2b4ec6a529595a6e2898594815722cc47186a50dca5a4c0555699ad26160ab4bd6772d2259d407993d3028a2accb4ac29d175159d6b3a8b32ad2722cc45888e311b21b943bf9384ad232ae414e8baeace759cc5dd568f8ade1e443278c13183a303427f86a50f720ebc35f86e511ce237c45b88bd27822d145e89361181e1c5460f411189e60444276568d811e093ab45c29b266a2ed2b44d1b92aca4182b22c539037613d28dbc26d236d46e68dc9644ab0b1afcac256878e26051cb42c745101205bab41c6a721d946de8db825522d55206a4087468e87238c46c869f0e8546e612a826d23715a061c39334acff2ee4624829b18394b3660c829b1889406e966901aacfb1584a0e5519983e0a846254bbf988a0a8460c4acb86b20932557c7b90b152a6e5df8a9b155e0a9c1498aca955f2ad414d8aae95372efc54c8a9b052a2a725dfcbbf05520acc14e8c10977f54641568297177d02762fd809c978b2a9c14b8bc4acf72f2c14b8aacacf32afc14e8c189eef52047bb567797722b0c14e8c1caceb2a1c14e8b44ace72b1414e8c1e91ab1ee434f88d4acdf041427148d58a9a514c1c988d4ac935814a1e4b3fac922cfa605cc0b05522cba801d08104d6400aa52c3af29494f469e88588acdb121cb13566ba22e096480e5657ac062b02b24cb5705522a52b15cb27055231cab13c481156d56c662a82ab2c4d4d0e9a18586a20b56c48b6935920ed05ce0b996488e871d0c3bf86e4981330241548b2ca047441480582552045441613582592209586eb0d82b1054a3062b0dcad305322afab0ad61b1cc157ee3d985490b0d57de134826f202d57c62a6838d266938ae6be8e2a82230444255540183aa0dfca0055df8a6e14c40ab938eabb72b841568ca2a8071efca018852a9ef1a949da53c5a7464dda9aec7bd0b1542663de8582a0eb426483a531fa122) (ReplayFast.packedGroup 6 0x1af435f8cb0966b1514679410f841a043a576d6a92c712b861b88385070e2dba43dc5c71d05177e2e28630845b074c1c29473063106963d387990f4a1e44ad840518f22027405581a50bbe014432e86650cc2321c60481e3079a4cec19c8133023e04a41168a85051202e45708d5726c2503caf691b910f60aacb1584ff0a4121ee43d8c0895c31e44055865d190e0f3404e901b2bda4d843b38b3f0a4222fe35280f3200501462ef81a501561e9c3d2879115aa2a6c32d81e3079a4cec08f88bf0076014457080c32ba92b863d387a50cb3022404381cc80a300ec3d387a5002a587c02845df834a027432c865d0bbd2b3602080b0950b1e9c3d28283050a408232cc1a501561e9c3cc87a50f221e7c56a8a9b0cb2195c0f1933b0672084c45f956525f233540d280ab15aa1e643d387a50f3e2a6c45f92f903c65a6c32b95650f224cec1e68ad7178a2a1466e84fd15c22f0a542cad715aa2a6c0f1969b178a1ee419084f70a1a04b45e1887b0d7a4d843748a8511ce22dc9e08ac997820a5c55048bf834a1e4454d81e301562b541e686570f4e1e643d2879f117e043456392f920352b1e3d387a5270a5a3498348bf834a02ac56a8a9b03c65a6c04e879126760ce4190865b15ae193c6e682930552246c5668919158e2b4c56893c90aea0ebc35f87b909fa2bb445988bf17824f0459a936117a22f2c38a8ac89b9b06940558ad51536078cb4d879126760f3432b8ad70f4e1e643d2879f17864be480d93852d1a0d7c0e681211b9a5a221adc0e506b60b2a542cb35052e2a1243dc6b310f5373627e8bc497872a8c14b8bc299bb02acb448623237133560fb964d044643fc12d90ee95c314349bb8dcd299121eeb4f95372141146e04981cc834b1e449ea81a48617143466141a5815618243c894351afa1e7c61681a5055a0abc5968ae1261258f419582af26120e0c429884d11c60ab435f87b92ca21b920d2c09d015618243c894351c5635f466a937f0f3e30b4333827d04363374158965f15de2b6c57b81a509fe59820d2c3270d7e0ebc24085750f720ac43cc864f06162bb443d88b3117e4d7484c81a503aa14ec2368a8b0846146ca0e8af486170c9c35f84810f72193c18586e50d4a598266ec0ab0c121e44a1a8d7d0f3e30b467f8cf92bb62be4b1d83270d7e1ee43338cdd233222cc47186e50d4a3392ad8d39704315616286871caa6f096c1369116a99f13f408294ceaa33045c53d831ea35746ac8a1825722192ef60de836c958f2b1c1548bbc90131c4c2a381471011533e2a0814725e952861f094bf14d92f0656782a91781519e835825b20fd4d0e2a6934325dd2f2e5e582a915b12cd654482a916694e16311824ca693005405e943ca61333e41568b26a14345fc12a826b2142419a966c26d21d9464e12d9106a07b528481e476f8f321e443b784550ee1423e1368255211d0c2e47388b70b1606940d1830aa31f1ffc4294fbd8d7a54ba715ce2b127a0ab45114e2b855e0ac44924cd599aa2894156893e99ab0abc15889269837306c51282a7132d306e15582af130930660f981f103ea335259fc737167d3026ad88c089817302c15582b115591486b2d964e8157148430280aa982b459c10e91928a4302ac2908ebf0c1620ea5e3cfbd044e43e218cc1d3070a0f02055cc410a422f1c05583190c1259fa18cc0ab178e148460a831909fe18249664ba58a1a4dda18cc0ab0a422efc5d28bc70156305432c8657013a1e7c18c832106625824aee943313520af42df82c50d12574c61786a5189630ec2a48715270a4d245ea431998322f1c0558c150d4a2e9404e8c1b2a6e0c6498487b90a421e643c88e2b06de533c35f86e511ce22dc8c7853b28cd533e60682a1156138ae4298e2b10994c262909518863302ac5e386590cae02743cf810b067a0c6c18c96290d12574a18cc6b32d5a0b1418c4c1b8d4a1ee432d8c3d1836308435f86e511ce22dc55a919983b2120c2c54c1b934e196432b89a90b7e1e7c085833d06361a2416295d306313066055852115352e965e380ab182a148404e8ba50cb2195c3cc879f18320c8419896092866577410689a916963a5c2df96b1257640cc0a28c2e98331a943dc87990f22306460d9199168e2d2c5ad86bf0dca239c47488b710a2463c429853b06de519a8ccc6a50f72152ca6793c09837306435286590cae1e643cf810b067a3a5c18d95dd041a0af460d919912962d2c2df93090d124aec1cf91f4a3331a943dc854b01e64f0446788b3135220c42df96b10601306e1d486b318962d6c1c291f4974b148460d8ba51f7e4662a67c8cf116656146105199968a0a6c5a54fbf8d4a1ee49e193c09c57238c3734ba596662eac5d2854b070a5a2a60dc33306622eaa60cd5372b262d2a60ac5210c125902055cbc70a42534405596768f17089c7df40ab83c61e4499d8339178e534432d85210c9e306c055936117a2305427f8c1918a22ed46138c77186a0ec42ba86bf03fe1ebc3c54c1581562f1c0f187912676148432b8bd1049a4d84359969d29a2196419c821323320c84327969d2ce6143460a40ab978e306c3c881e3079a0dbc99d83390642534429096792cea1ee4b4784ff0a965a5c9e0839901551e2e38a878a98371484a689690978f38ac2908791183631e46398c5d299e2f1aa9bc5492d01))))) (q (q (q (ReplayFast.packedGroup 6 0x331c42a88610fb2173c7b9804700aa0bec70740559ace16a42d385750ae215b401e80df004a01f421597131e99011e2ba8573008e01541fd8f34ae27025404892fca7ef12f41f593f72e2315c42b9867d0929394e2e78e52ab4f15d42b7848b2d9e0f922a8c5710ae619f425c85512b4e12522a8c5710ade1ce425c8550ae1b15c42b984bd0cfa5c341f6570f8e721542b86d3f709295c2e3ec83faae1315cc2b784b50a0603444448898ae0f22744334f39810e02344104e598aea15c430884289b3b5c1c6ce85750ade396443288851e47032c2454e59ae0e367472c8f230aea15cc79c57079cb210747915705913a140ab81c08308555c060b2855281a315c42b980d1092d5bfe43088a49e73104479c56fd81be0092b7dc5132cd55be63e7858c9e733ce4b7bc04b07f5396672c85cd0aea15bc66396d510ae220c24582b1056e1ff2b7ac885102d5b562ba856f2da95bce340849cade31fb4442848aaddf1f1c1e44dad8b9a36b2b76c02900cd5bae287806aadd31f2c461540383b6500ab73c6ab0d5a197ab72c3b70d9a1eaab71c1f70c6a44e2b35c1e50b1d4ace2fc85ed0b7d40b6b35826b04aa40b284bd2b3043141ce83982fb05ca425a88ec6d309e52db61b08b6ca0e741cc173911cadaf197497696d705155b86a3082ccadbf5b7c52786a515055b7e353869f149958b6b1692ecadbb005405c821725d91a3e347868b0f555b6e36787ab0d1e13d2b6cc70128fd5b5e05c8250adab331cb678488ada7087473056d1891e5b3e4428858ad9b1a1434187aaad971c049b656c983a20e540508170ad8f1c841b656c58e26150c3a04ed98f924c725d0c7b30a921a9c38a8ba10b053b5e76c8ed703991b2636486c70b7d5b0e1b79362ad83485c91184bd23f55afe1a0942aad7b1b2cb5dc40126be5ac60e1847ca5e739349798e0cac3f1b3461642c185820c22981c5f32605440e3de9102a60717fc38d516188025102881c1d9090e162a713d1612205080604d879d0402063c0c6877280db4c0c8e2406b8d9613ca000c06d000201aa2abd61f0aad326e7138c9aad5b187422056a9a6e6065a28ac7cb0a2a1642b4fc0f901ee0ee49ef81cd029e5112b4ed4d3004a4f7c029828ead3707c414849bf80de26fab4bc3df07b6117ab4ac33d25815a462a1849325395a3e0858134aa231754a88864cad170f7c1ed85b50b4e193422b56818d0e1292b30d6812cc20ae41568c5cad035a045785689965a0ab463c568196260abc55c5661987e5984672567f8aca0784289858eacfb16842d5864c82eb07441ca80a102e95946acf965104a120de30d864c8343068c0d0883686ab21344248839107e0d5418456798bde17ec38d56778f321e3433b567582160c7a2fec5f10bfa1c6ab39c1e50a2a598e3e58704acb70d1c35a56518126066ab27c5cf0b56186c37a860cac9b089c98b4d018f7a1ecc6804b738a9614f45b956478b8a535a482c53d120951ce3169472978b1edc5e251bf8e3e46faaecc02f2bb14c5e2e39316ac8b1c7cb3e56418bd6591a6acc7271ab14f1e1cd93c6a6cf15c49b3563f8f72161a5b5d05716d558ee52d8a690926292a82bc27120ae40341309024a0af09e482b5519aa324bdab1cc8f32112132c25890e4ac67338c5b8854119c156660299598ac531544b0fc8a710b1324614d82b51921231e44188c70c7140ae13a902aac132eac5dc832b174d415e133827b220d2da65b49056abeb133c1f554f1810a53c2aedc4b5098e4a72aeac34f1691570e1ba8c46a15742248bc88f3211212c48b950a7a14e42c425e90aaab630cd41968c20ab4711443b655998bce0852275c4eb0a7154dea9b84d5097e4872a9bd201098247e2a8bc86d08594a8e96a813ca53322e401795f499f333e425884c9253d33e695184bd25311a4e3498cf8a8e7171409f5057a8e62dd2139c27304da415c1358272a903406c0555473997e0dfc6224b6ba09a46bc12f914a81cf039c253437586ea2d5c1b98b6aa1c7438c25e90cc986b051c2a09598860f1afc1834b69986a2da41b98b5486eb0e241ba8c36986b0e241ba8c348423097c108542f8d7a1382990c3dd07b61082983c8312b454ac67ec80c5207d3a763dc8e9ca3731ee427e95f92b2120de41b95c2993b570c1aac1a906a9322e64e82b9191543be03d8234a1431a7427f854917a91ffe3ff9632908340ec0628fd0906f210441b509986f60df45bd5021828e08b2801c69f0f5e075c19894db0ffe52627dec2f521bd389ea8b8e2719c9327664582a11939389e1508c9099ff076c2c54b1d963a2bf2066c0cd0b112a263dc86bd09fa389a0a1c50d02850a8e1518a8899f303a42554ae395c6598c57d4ae386622b8a398c8bd0e621b825aec2a516b9322e68082a5191532662e687fc90fb1ecc43e4c858d3e1a9458b4c838362164a58ecad905462cba568cc83163a2b42569cc8515a5320e64182a5054233ba64ac4530841321664c82b91909320e64182b919292b4e5698b2699372b3c57882a316252c7657982a31639326667c82a119313226a178c8919fe0a8464d4c89a5623222642c2a519092b4e56982a315ed3a0e3cc879f2c8938ae2a694809b9b1eec1e04cdda3c60b748b64cd5a2864734172923899631a241674bcb9f7a161a5e2c7b90f7633e25e1c7bb2c7d2f06016932096df) (ReplayFast.packedGroup 6 0x15bc6c74d21887201cc28880470ae615bc6908dbf1b1e0f6c2b9856f093f34ac24f8a47110d36fe2b9856f0a2210e469084111b2706946954d8f880234aa690cd8f083a34826c7c51100e610e4219841108ee11e43cf81c3017602fc9af843907b601cc02385730ade295432f84a307e200926c5c5730ade24e458d8401093e221a690cd9d0a2201cc21c84330ae615bc53e84511a42363c2598d931b15363e21c85110ae615bc6c78d938822031c0d28b1a9a4336fc2598dc488733dac69084110aea15bc023851100e615cc6888a311466383c21c85710e4e3c5c24f85bf0c1e364c7968d8f1ef63d126c9c5750ade01cc6ce8e0f1a0e13147988e091b253cc62ba856f008e144403985731a2228c45198d210872341c6ce84c50e4e3c5c24f85bf0c1e10442b88f731e923cc47bdc04b07f6219443884289ee701cc6ce8e098ade15d42ae8e091a453c5e29c81bb082213ba0abc157004910e602385750ade28cc51885731a2201cc78b849f1ed610e42df4f6b8ae615bc2ba93ad1a213c5e02380731a4210442ba856f146628c42b98d110a2213b421c8db49a4315bc2ba80730a2236746838d211e273c4c26484c509663c5c2948f0e9e273c4c25e84cf1ed614a47bd4e098aea15bc3538d069a4315d42b78d9d1a0e38242b9856f0aea34440398d21146228cc2888e0f0842178c023849f1b2e16fa690c5750ade3674023851100e6383c21085e30ae634446838a3114661c9c2988539037613c43658d210d3a3dcc6914e0f882e15d42b78d070ae634440868e0e9ee715740394e0f9b3a011c2888073083a15cc2b785751a2228cc51884f300d636d4690869d1a46365e21c855d0c86115a443c65f08ee11f421f81c3223a16fa08ac1bd08e214e2039c5110aea15c42b9856f00e604546a18d19110e069627784ed03861e7c23e41158ae215cc70781151ee6351a08ace0f00e614446ce8115034a42142008d96a10b598c36596b4822b4214288807309e206ccb3184ed1c1e36742008114a10b14442ba85710f1e1e7c38281b5210a208468250858a2201cc3c78705036613bc1ee86d30d961b3c70780471b3a15c408a8a4314e5383e2888dfe80e714442b8857300e6383c8428dff1a8d421603985730ae2383c7b9cd9d27aa1f2c6a2869d1a51383e28880731b3a15d42b881a50802341470786a71a39383e28880731bff1f142b1858c834b0794b3187050f1e1e443e284f32d6204562ba85711b2e3412039c56f0ae234bc28880471b3a15bc2b885751a32221ca208c970ae6350c61c8cb514c60f84ae38d170386038c96b811508fa12ac1f881a5084201cc01e8bff03fe421268bd11d26be1e7c367847714e710d42df45119b3a15c42b9856f0a22345c5398e0f1a8537c66f88f0f09aa37fa6f8c4bd1be13a0e23b84790f3e386e0e184f494e7386c7418a73082a3dbe23b84790f323d360de853894e73a0c70d841508ee386c74184150b3e15747418d170a22011c6ce85730ade29cc53bc6a71a9929ce1f0849f0a16197c539869d14ed3cd62ae859e9be313046f84f238aba35322cfc47708f21e642cf4a7d8a6214cc3cc8a7c9e3b0574a1b4e838a22345c6ce85730ade15d4688850b0d4a34826c3c55d0a61345e2888e1b008e345c2ba85710ade341c5238d2f149210047728e83093e197a68bc5110ae615bc69545118a22141c6ce85710ae6361c2838e1b1b3a320cad085750ae6345a641c7c51905365e2ba85711b2d320e2ad8c83237d3b9623b882109ce102c0de87270a71394e74184768e4f1c8c39385be9c93196c4104e1b9c3610cc2b98e490aea15bc2898d109c93392470d84330aea15bc283850b1a41392670d84331b3a15d42b785070d4a341a70dce1b0ae615c46ce8e491b0f35146c385710ade15cc6a1869d2976351a724c5710ade15cc2888d429a2f340c68a869d1a2d38c62e493f69c3736742b8856f0a0e34bc707c50b0d4a354a704c6a71a4536d62f086cf0b7d365e68d869d1a39361e2b885731a51000e2ba8571000535c645485529ad71f2c2c64d679b1e13346b54cbb8066015443683e887af15d42b880850c2e0f5a443c5750ae215cc2b78d4308023462440c7c50b19122672c96ff00f9011e1f785cf0912011c2ba856f1e3a221c65d88811acd32ee4308e5908963c0a443c0471e3a36746da8e31110e0bec6f848879c621694064803104f215d42b7848b110e1feca8082f71d160b947728ead01ba386a463c6a710e912260238d9d0b9e3c747188f170e7215d42b7866f04da231c244400390ca1f6443888550856000c1f440558aea15c4b8140479b3a169402385cf1976215402a88611c12365c6b88e5900725c346c38d8b0a524e8c17d8d6a9c13215c44185750ade3c8a6e9c18f029132ee2e088b91b2e35c401c935a80ab216c45480551b2e364c267807c80ab21543ec85a50b8215d42b9802f27ee015426484cf09aa3dec7b78e0929d65bdc79840558b82032cad340479b3a17040238855198e0f9497d84c91ba604ac72440479112011c25e9710808f011c4308e590b4a170402a812b19760f94707885a997713242678cba9c1f22a444e85730ade140c03e8cbb9ef63dac65d8f4480ab011c2ba856f00aa374c97d88571106359e337848880fb15c42b7970e80ab011c33796d4808f1704729803927ee)) (q (ReplayFast.packedGroup 6 0x1e940e5857b0afa5094147822727b63ccc025863101963d7a37ec6fd082e3cca37ec8931e321bf42e8826b1b923d7c1368f87089a3d2c2328cc710aa2184a788e990c3e09a477c87670c9a1814359489391261dea450c2e31d81224e22987428dfb1bf4443c2551d311e26a8b8cc68e8709ac6e446fd8dfa3e243bd861f04d637243a1959e8ef709b47c3474386b255d237ec2691df118be3da833111ae21343a1884a8ac31ecc7bb4511a4f612f493a450b8a16428c25e909c8a17135425f91e6887f0c9c15f86bf0e2a1ebc34f843f2ce111d61a1930c83430c9c15f81a0887f20d441f8c9c879f4c1c421429b8a9a07545ea423b8a862392100c5450c5d056e3bd87790926138c29280739142224a035c3b90cca1eaa023c0470a2601aa023c06b26a201cc02386970f0615d42b881ad034e1df42b9815b1a1e3364100853b047634740f296631a3634142b28b7f071a5a1424f80ed064204349d9423b8ac601aa100d66b00d5056e035815b008e59cc359415b8f8a156c2c6406b80e6011c2ba85730ade34440358415021a056c27886830d9651fa0adc5730ade15d40398d11008e08040358407082228cc51885711a321a1c2df815b1b2e1aba0adc5730ade15d40398d11008e08040358407082a105c2b88d19146628c4393856d0e02182c99f958517ce336c0db92f10cc20a6c6464157808603ea08ac15b02ad01ae2b780730aea15cc688804700d61a0c185406b8ade01cc2ba82010ae634440238115021a01ac35a41158ae615bc2ba81151a21050e086812383ba04da08ac50b0d6901ce11d8073081608ec0a1812300e61e443c6804704022d04219875b1042045435781b50386543c37e81388477050c03980470df62d043ad86b2828701cc3c785710ae615bc11d81431a8508ee02385d100e61f1411d86db02461abc023423b80e608ec2b885730ade350c3e58d44847708ec0398791008e15c42b78d530df65af211dc0730a0e102a091c0730f221e3c02386970d121a1c1e7843f0f961f143e9847509ee048c3c787890ae2069c3be85731a8e33ac6a28511047615cc2b8856119d511d6039843f0fa61f143e583cf008e1a243c786970f0615c40d3877d0ae611d46a38ceb1a8a59ac29d8511093e1586190832b286632b2288c5710ae60dbc1c6837717224afc666449f8e8a511c6e6447580e6011c34387910f1e048a21fc3cf008e1a1c03987910f1e15c42b9856f1a86048e2008122879f011c34380730f221e34219811588ee045441041239c3611f2039c04702460f3c343807308023a0a039d3d500e615c42b784331a5d0f3e09193d500e615bc24f843f079e291c100865f08663b921e7c0470ba2048c24f843f27aa01cc2b6856f148e0f3a21fc3e107be0f7472943cf8cbe0f3c44387270b7e10fc41081c908ea1eaa24fd3d500e615c42b78d2e88e710cc54b41a58e4e16fc21f853682474f542b9856f1a5601ce09180730ac6230c0394123808e5794091407382461b6c02386b30ae215bc2b980731a86011c2ae85710ade15cc6a1871f0866577c3438a7c824701cc02386970f0615c42b681ad034e1df42b9856f27aa350c52b8a552b4a06945c980f302460dbcb428d4d0e3e5b9c35586ad0ed2127caef950f087e3584239449f8e3e5b9c35586ad0ed24ba4aef81bf087e11ce0cf87aa82474f542b980730ade06945c980f32b4a15c46a180470ada127c6b28deb2a1e14449ec847301ba048c9558b1b1afe031c6d845118ae215bc2b98d43195e4b1475382bf199e0574395836888e71b349ec810b0d1254ec0ae8f1d265211cc0e644eb868e0f2224fc393070a353467686ab0d5a596c1e441a580e64f542b785730ada011c2b88d4314ae2954ad281dd034a080435b86850ade15cc9ea80730ae250fc6a142018ba2011a0ffc5d10d6d06960a9871f2dce1ab4b2292d30ac210fca87819f0332065c3d58767088e0802088c6cb0a164d7a039c11100e6070c02385710ade127c5328a63080217440d284f71a2d06962b78571008e01cc088849f0802030464b81c9036a06f42b6850d275a069461c9097196a537c73a94c903fe01ec5ff449f80e606d4283870488eb1e5c2748114822304442199482822301cc0e1879f08ea13cc285879f00e6070c23a84f5008e1a1c0de941527e101ce286804700e6521c088868708020692088c79f0802044221cc3df14e501ce652879900e606ec21984eb08f101ce3cf935e808f011c288966b00e61564023440b8f221e3cb5d43cf8b5a16c42058886808f01cc2888d9d0ae615bc21c8d21093e3c4c53b8401008e20841e786a51a950f3e2008f1308f6196c30585730ade3524649829f17f1011e2b9856f087229dc2008a5508060f3c1f0849f008e36742b681c908ea359c9c9868b0d4a1a9cad293551a99359e023851100e610e41e783e11b16127c53b8d9d082e032c6b34a778872367428880731a42127c78985730ade11dc23c879f03864d7c79a8a76879f367428880731a42127c78984391ede367428880731a42127c789843914fa14ec6f880ed008e15cc2b783dd0802100c52a8727022a387c5c983cf1e45127e21c85730ade363c24f43cf8ae615bc52a81a71e3a2084667879f0cbe58941e7449f893e10e428885730ade364a24fc43900e6144402385730ade0f8424f84390ae6) (q (ReplayFast.packedGroup 6 0x76429d8a1b0c5a19244d48a290f66162445888d902ea255c2af8a1d10070e44401417583b21ecc2c488b126820f7c1f083952d9205d45bc8141143a1c3c29c4a278136116a50dd049144a18142b48a291f12288449381d908fe2864241855f143a52dc45888d90e261ecc50d8a270d3a4284b6282711351412600f83db00260f7c058845a9f13249c3e78f87263a158c5148559143a51244ab853b0c5a26a40ba87af2ce6289a7c3d4491f07007c1ed801307be02c422c4f7f81e61a9cb424a25924e289415889a89efb0f741f08d87821a1434277471f87be0f8438f8d869ef7157c7b5447f8cce11fa7bbca1d1ed6255a23fc3dd07be030423f4f7387b60f847b8d29724d212f49504f6f8cb611da7b5c15316c13d7e4ae8f5f143624bc15689ae9ebf517c4978f5794960ac44d7477787ba0f7c05a80b70eed3d2ea24968a9e934afc9f44f458c5a115a7a1c9ef1bd229023bbca2b0eee275a79ad67f14913cce17b91249e630cec1e44f2d86761b3418d81b326793c8e1a0947a9e434b3c4124ea79d4e2a9a78dc1dd29213c661598a869e2f078c3e88f1386724cea786c37721413be690a916d05d248e277acef505ee358277acef521020b848364ef585be0be48954ee58baa39d2771d6cf09193b6e19c83169d834bf40cb4ebb83aa15049e84b798a9a07545bc4b91a0e62e42755c6190c361eaa753c2ad17bd260e4c18911054225f25e4c659179136fe6df83cc8daf101c36b95189d33175468d4e95a1d241ec172909e98ab15ac5ea4c0998123152744c78f267539e615a8af09ceb4dfc2df861f0519397615482ad17c5394e57d8aab054e2b0a727c78d0d29391e8a3826b209138be560960318e5386e5b683c50f55385e359923897d32fa42418c0296bf2a541508b5e9c1f1da42304e0ba2a645bc25f907a9c131aac35685be99cb57046ab4c7d83ba5a7c09c469b8d365a24b2f8c7c97e32c4c5f882b319c9380e15b82b917b137c61dc80b9012a07326f7c393198937ae27f84f917f932468fc84b3240132066488c81053e33926e4c28f25da0274af64db18c3e36c26e2caf709fa2bca6e1ca23056e24926dfc1b5051d36c6aa7824d011e0a3a3f9c455033102060648033010202943f987fb25ba217c11f859907d1143e08686cb0a1e13c26cec6490ced365e2f28d929b2b187cacf4aaf83b22aba6c9c10b1f71363e6c782e32599363e13691ee97232e448ac4d8b8a521a4a6bfc1e32d1d35d61be82bf19a252a43ef48d791ae4f6a6b7c5f90d91359e10b938d00ae0a32255c6870a5212aa6b2c2e505ee0bec84a4d619ac20b8c17a91d09ac3430c16e90a29a97081c1474d478a2e224a6a2c1e502160cf4a744d218d9a5afa68fc4fb0dd1204e1a194c482e305141c0817089d71f3427546c38b4616cc35b40058d863dfc72388131b86399474a8ae51eae09842e3821d04fe19bc00248138d863dfc72382790062351457283b50772087498b881310324b743fc8d211d2a53f473d8f428d87391c68f8ef5076a0ecca7086c31f05351668f8ef5076a0ecc0b0839e9a4309fcae64d1f9a3e348470182df1cba3aea5b2cae121322d9268fcd211a3e380a690ce47076a0edc66582dd1d75347e17c8f829a371a1c35b4d17899e54123a3c52929bd1b0e1da83b705f60b947018ccb1d751b062bd946483db20fc2a68715028a513c1c094d90e8e4c8c97786c10d8607b21a9c23706a50d460a283509a1f4f1c1b487250d6d342696192bd03ba5244b284ccf9432261c19a8a38999b00f4b7e4caf95ca088c6b74cad8f72533a64ec7d10791325eb3e93a099273754ac68e5a991b16842d686b68a370df421f424b8496023c28d4c118f321e943c895c52671303ea9b90a68c0317d430085be97ab1164b568460972341cc8ea82e3219d2d06337930e956f16ac2d1860c8a2314449264a7d8b5e169c3064a778b6216a43064a7383e65a6a46bd2f7259d230ea3681949143144c449c07b0275080e10183b511264e1c732845a9127080c78d83b5076e0ee4744889304b6303c60688a11996230a450c3b7077230341da8c0f1bde2284461c2bf1d5522861da83b7077239a472e8f0d1e4213046094203876a0ee41d982031c2e3a2444982571821080e7718e2f04063c8498d83b5076e332ca85489395ca09fc7444887807a57240bd92fc8dfb36e422b42119c9e1bf478c84111e661bf478c82111ebe111c7a588870aee15ec2be84651126344468984872b35224e10886fd1e32111c7a58f5f08ca221c2bb857d1126347c20c8f7d09f23422449cf5f112619bc7c348938dfa3c642298210910f1bf478c821108a61ff63d287930ced1bf64438d950b9a1bf411387fc910f3d7c2e6803904221bf44438f4b2a4e113474c8f8707d22164464866f28e1221e7af84171e66173401c86fd08ca0fa43fe885504361f64a9a8e7900a617941128edb0252381c4508e0a8423372401886fd042236547af88931e32173444383eb10be1fec06480a52a02020c74c95271e95224e108841d1b29221e4438f89269e3dc4258841f1ef9221e26a84bd1c16526c7b8477ba91a22e2108cdc900621bf411380c504223d2c04180a50ef635d2108d5271d3208442e685c71e3211147c3477b8af615f4024804b29151d0e2328ab68dfb1d0c3bd88870dfa36544498f190b9a) (ReplayFast.packedGroup 6 0x20b427b84fd26ee25822dec3050f7a16f4a6889468b7b1f442da81df17a2575cb6b822f0b791ef63e880190b6a16bc10d8217213e00642d7821b042e4bb4b4c81ed08fe25644b484832d3225a40da945d06de575c19081c30a763afc4b98913105a1ef44bb491387ba0f8427b84fd09de2582396c0cd02ea0a1c0f683b90b7200642d3801f0b6a16bc4898917127e25fc0c9839704a2260480d864d2dae4fec2af81cb0e5a08bc97c89878626085a4bfc981067216e42d389fb072213ac1a186b113f225fc34f81f72299260619c89a0927f077c2d385b52bae19342dc8023003e16d49c18193072e0944168901b0fc6268248bc95103c60ce4aeb8916923f0b443f1491792da0ac44a549138f8e4d844a881e31e25234e0ef88b4819b05d414388d301991f8e0f1833902163a2418d45099efa29820b8c3dd07c2142427740cd83da074423f85b90b4e16d42d783dd07c205c44d589c50aea02dc066843113420ebca2189b70906514c45789130fc603f4082943513621e3c27a491387be0f840a38145136a3c744d240cd83da05c44e28161003e004c058853b019a07b44bd82b7019226f42d785b50b4e16e4b4c89b700320f7c1f08ebf1e2e26e410b96d71e3a58dc4da40cd92f611fc4d580b7138a07442dc85a70b6a16bc15b89bd2d3226dc24187b3019a088c11390051e2e16f20b8c1ed08fe244cb4c891702e20aa44c941718a7605c4154898682e302840e8848305520f7c1f08999072a514c458934102e256544c08f1d131d245e304891382c2007c00980b10b4e16d432683db07be116a469c16102ea0a1c00f8013016220244698a1b06721f1c2dc80230032007c2da85af059e085c50c943d04a206d480d876b0799234e0f681610f7a1f1ca1a8e5090131f1c9c047bd803e16d43de95d7193a06d41cc825127f51ef62dc80230b6a1ef421882cf143242123dec7c7003e16d41ef83e10f7a0f341cc875704a228847a693fa8f7b19741dc81b5037228a497687ab062616f2338c9f51bd2295a0f6c1ed12765a643388565121d19c648b9363003e16d40098161016219c44a283990ed6094480d46718026058448b893f0b72008c2d385b50e5e18d4326892f01f61adc079968283db07b449f87d10ce2007c2da8013122e02c43de825127f606d41e6901b0ed60e9a3dec1ed127e1f449f3867107c20f7c78e857f073215aa2c4c39928a107b60f68ebf128107b60f689168abb247c6f4893283db202449183ad0f7a14ec338890f03aa11fc49584810b1222c446c9341116e22bc328857504fa0f4415589130862247c0f686bf128a23042ae8719126d2026338890f122e0f841ef8f1d126e051c1c79033125d19c623f892b0aea14ec1ef83e10ce2247c1d7880912821ee435f88d3127e194424090a7115e22f43878e1f126e1c4c2b48944a14f1ee42c184fd1efa24ca469c7d126c22f449f488d31289202629d867103be16d43e688b50b7a202484fcbd12dad20263e685690b4e007c2da8bd127d2245c32682510326406a338c1df0ce24cf44a0467187ba0f846f489330d7a13f43dc8431122611fc49583331e2e24fc240952f0b050a1e0ba82870ce23c5c48f88091d7e250435f86712d3224ec3dc847f125615d42dc802307ba0f7c9b08a1d121e24dc2a0909d06de57fc1cc8923057e52948eb846b23b942763e893e6901319c43e893e7128a3afc4a086712d3224ec3e885b90046169c1ef83e106de234c78e8bd1126e26a448782cf0d62075434f880922fa0b8c8f648d386de247c21f89228ce33afc23f892b127e19442ba83db07be25043db8a7d0862247c853909d075e1afc45e81e7115e234c49d848100f619c43168f7d0686204ca1a813b08be24cc9b887c7031a13f45b089451352160a84ed09d09ee25043db8575123e0ebc32886bf214e22f44578481213e160a853c5b900460f7c1f0870f0a6224dc38c8713124625141678a18a13f24bc7c1909da80e24ea7c1c54b0a7a243c7b58936850f05d41438f829eaf3d5c53a87bd14fd3d5e3db87b914e1363e28d89f497ab169c2da864d135e262452589ef149e0c94b71428797aa3dac0ef85b90032007c2da85af26c2363c32e87d117a24cec128872d2dae0c441468217037a072c1434d8f8b4e16d49b0864d1eae2f547b585b900460f6c1ef86b7213a0e5c1688d8f031a117a84ed3e90f9a29f284ac25105153d5e9b08ebf2dbd2f560ef9361116a2f5484a96df0b72169c9b081df116a1abc2188f6b00460d0caeb83c7072e06341698d8f87b60f847ab90792776363c4e28543136942569b081df0b4e16d432687d12bae2f44842c22f2dad2f567b5847f003e0f6c5ea4f899f1229e2839c36f102528de2418487146d412615b89469f1315045364f77a2fa449c16d91369ca325ec5bcc2b7137928a600f85b50f321c84128828c9443008c00c801f0b6a16bcb6b825102be085c9fd81b50396070c99d828786260a1a50ec3df07c2394250dc7c7286928663e383992d2641f24d4c9a90a8e153453249a992d214fc4b2495792ae153c2a68a4892af25742a48968900704342774175944a249c23f8a1907b60f7c7c48a210906286c22b81d90c5a19244d48a290f662de445888d902ea255c7b58a1d0a7e200a0bac54d02e92de6a2994b71eed286e23f8a19124e28947c48a210906)))) (q (q (ReplayFast.packedGroup 6 0x4a410f8ff8929713dc1ed83e109864e7c963918d0252087c7f647d789ee027ca5e81dd1ed60f6c1f08f230ace13e49548a650926432426392648acf05842dc80231ebe27bc30589890ace0e6c50182d1135e0afc0fb87d68acf13dc04f94bd149205847af836f1ed629146b2853f0e261814525856727da24ba2b3c635135d05d62b381748b2b3a2404f85b90b4e0f6c1f084fb0f7a29d49d586ae8acf3a2404f8f6b0b72169c1f086b51e6a13ec53a8a6b27562a0cb6f969082eb351cb3f8a56813f027c27b856702ea29c42ca890787b60f7451445958c16264c75f859482eb159c4a5817509f2292c2b384f707b60f74210807b14fa252c0ba84f91d7e26044934595856a249a2b3c605013e252c0ba8a2512963a240ba409fad3259cc4a581750b2a026c29d84f70ace2f542ac93510ac629ac4938a83149a051c0e993ff071a027a2b3c94b02ea13dc27d9351124e2604525422d92d25154506417582ea165400f8013016105d61168595032605d44938a5709d6351a116c5950326241c0bac17514ae39446a34175ace6165404d853b09ee29743dd8331045a159c0ba89612042294a116ca5d0b2a026c29d8a61045a382c4b0422d870e1a7c19887bb07be0f840e9822d093e05040a3870f0a72294a648cc91099212c490e4ecd83ba06540dd81389d1313e427e8a4c9a8f290427f8a5c93530d246a345959d1226a476684f909fa1652766c9a91d9a3a243028a25944a29d24d4c9a91e251dde1d583b1019a2772059c0b30eed3c4e7668e8914e213e452549a99d9a3c4c7c489a8a067299478e8a0c9f133b3478980cd057224ea7a6c6510ca63d26519847f13b93c4e74484fd1e260ae415280cd124e3afc4f14f1389f224ba744c4f70c2e3a2452b8ecd89ee5a641ed85af07ba0f7c22d9673084201ec9d049d185720a944e84e89948239fe27f8a5d047e3946302860b14b60ad44c64c35900e30d2705ca4114ba13fc7054e1fa47a12c49174e0b8aca295a6b2ca7909f2293a647c387124d2f562b2897296f30f6c1ee96991453108403d8a7c944b13ec52449d1819a27624d5c47f13ad260615c892e929713dc30b4907a6c6249a413ca071e3a294a0b7c1d3028e05ba3f2c7130f6a1d123ebc3dd07c2448c26e911e8c2f0f741f088028b2b1814526449d819a275a213c46529ae21b470643f782a20d921dec5730ae21272120c36f077908fe75f8926810b08fc1b780850b72008c2d385b50b5e0f7c21382410ace0e6c1ce96450ad20b444db89b5124e0fdc16b93350a7a26ba120c5b90b4e1adc99082410252185a213c23f010a16e401185a7002603ec21386b7130225745278241264204bc03d83210fae293453e95930b2a29223ebc321068e59cc49395f11491109e009802301f6109c30bc981135d109e11f83db07be1d9c3b48456848316e401183db07be090417882d723d64a1c93582d1198e0d341ac885513a246ea120c5b900460f6c1ef842723f60b44663834d06b2215496e8240884f4c048e24241a41609048d1423f810a08fc213861707c248ec1ed922b0046004c07d90bd097e26ba30bc3e124760f6c91585b90b4e058435b8569247e12dc7af4427a642490c17882fb23e604a485e423f847e021417a82f705d216e401185a7084a56cc85690e90d6a0d0416744258046004c07d43f787be0f848f491e50a32476a11fc08526420f7c1fb823f05d20bd4905812921ad0fde99083e105d20bd490b812921c108fe042823f05d20bdc17a93210b72169c2b486b721d204a4911423f9ed608fc28c89b4847f4c8417482f5243e04a48734085803e16d41ef83e122c645bc0429111047e451c1278251019a3c741c38385136a27144a585190ad245d21dec3bd298a249a11fc3db22a6007c11f8033006e405cab4907a847f08fc042911107ba45741f0916f07be458c1ed9153003e16d41e88907049e094423f8f1d06b226ac4da9125084e10941fb423f80460f6c00983e1273e382c07d819122e902161ef9163010a185c3f28827144a08fa1fbc0d707ce215443088890fae10b41fb94e6944b09f4990827f144a43ea3f2c3df22c6185c04283dd22ba1f94216846522cd289611893dc944300b42e38ecd03f527e63d9934287931f341e449d1a5ba09023c5d655043a1e2a4e0c3db07be0f8492984bd250126a649d82a513b9269615c80cc93431e5c3c6870c932f146473f49859cc2323c663498187b60f84844926b12ff43a425f929a92f727ec6f48a6092db15a422b49478f8e3672493ca25124e03344e88609053a2612489c64907b60f7c22b47bd89ee58e23a0c6a70e811cb61ee83df1edd05c608681708b7b05141c087151efd0c164aa89770a362542143c3390fc60d641e341ed93523e244bb41758ab62872066c175050e033439685bd0f7a244c0ef85b9060a008c16781ed12f64d8445a89c51382146c4d2893f872e3d220f6c5690aca077c0f6855f05622a044cb8a7114d2292c1c888b503b21c4c8508a7e922707b448981f716f1245e6b28d6092270c1410d8a7d0b7215a42d386b707b60f841a384eb0a2e2f540c890aa8f7b07b42de896d20920d0c0f685bd12da11fc4ac84850b720c1401182cf0a76007c2da80130f7a25dc50c96ef0ed609444a580b120351ef69f0896907c2078c99d88b5078e1e3c4b9836f064e) (ReplayFast.packedGroup 6 0x16e42d3809f0d5e0eb41ef869d087e295c3388a650476124c423928524f223042358f4d14661cb4538443f87ba0f846f48425045a1c542c2837d214207644994425845a16141be89050e2a42840ec8936865715947a5422d813e056c4bb8f7b013e056c4bb822d2cfe29e2116c09f14da161452789050a11079e195885282b7027c2c28019084a293c21f815b14f21ee40ea88a282b7161404f8425149e10fc0a2822d03ce1edc3dd8a81124e3e1c2ac8a6d02e200640ad81051e2e27ea116c3df07c21c3c38c96a514d9079e2c283ad013e1094527843f03ce0f741ef83e10c2e28ec23f872d2b42279c5408e83118a29b4329822d14c1185e2c2809f084a293c21f81e70c2e2a047c3855914da23944f380cd128a0ab44e248e58aea0eb432a88c1108e23940b8c17114c1185e3358513120d10fe1ef83e10a7615142a58a6d087e29e2212c16107be0f84212853b12ae151c2a78a45087f2d8429881b10f1a164a212c3810b0a1ebc38a809f069a00642dc8023084a02d4b6f82d10e8a10fc47a89ef11c61b9419887e3124d10962dc85a7013e1abc2c283810d3a05841a683db07c210941d393b489eb0c84373442582c2109204fc71f013d08b647d88e4816b16141ee83e109e9027e04f83db07be158c4e68458813f027c4da8937055a033414b89da813f027c2c280b50ce2192438c85710f860d341d683db07be115c22d853b0ad2026c30b87bb045a2004a1388bc8c2f249c0288946816b19242c2801907b60f7c05a861712ba27242a088b12682116c04d9401135d185e32483db07be25b205ac64907b60f7c4b68585120a02d47be8960816b14f42c2801903aa185c4e4409f8b0a027c5258a7114d224147be8a5a813f3d5c05a8a4514ca006404f896503aa152c451d3c10c2f22c49a09368813f027c15c8936816b02d430b480d82ea1d067be8a568c2f16e42d385b50b5e24ec15889b682eb124cb3740b59eae02d40ba44f58d7a1afc7a141758e3215c41d6858507ba0f7c1f0892f120a14f4499855d0d7e05d445e88af214e1204741892a82eb1944329892b08fe246a05ac14b0e3215c41d68585003207642439103115e02d435e947502e902d605a858482eb22f43288653135628aa05ac57113a2006488188bb115e07641ee83e10e82185c45e86bb09ea03f440680b5016e05d230bc6510ca605d630b847f02e91d0600c9103115e1afc45e86510ca626941ee83df07c23a0c4e945858b0a29fc3a089e3054a25023a0c58514fe27640664585929629d452683df07c2161478e871f14262a0c38a87b30e82157c4b981d5070205147bf4741929629d42c2871f15061ecc1f083df1e3a284c00c83db1ed625cc0ea83811e8a38aa2c2c72d1472252c53a8a4d00320f6c1ef8a6b0a7a16144518a830f661c4c22b862d0e8223dc45b919912811d064a58a750f661d0452648a39226161653585b90b4e28a42b486b512e6051c4a58a7503aa293429e872d1472006421280f3144e20049a0889f11624f042c287790402228c2328a1c944f19241ed83df144e05b2514c94b14d616e42d386af150628a42b54a5387b60f8492c84d5251d28a61f0894b14ea1cb451c8941090628a494786a7149928a63968a39129629d4acb88b111b2120c38987b3149a14f41ed83df1452063c22d862d0e8128a63968a39149a0f6c1ee83df1452130425f9250945329341ed8a25a1be12f48634a1d87b60f7486984bd218927b61ee83df07c2435486d846521a1252eb4c89ed17aa25040e88a7f0572249cb6189ed17aa156453581470ac62a0c389894b1efe29324f6ca7f280e249c4ecc2b91281273600f8013284202c24e4c7b92b5126f63dc95a911624d040ea8541028e5014175816c83cf0f741f086bd03cd0fde1cb83f693730e1c1988852933b0f7c1f088bd29b21c4c819498da31e52624c0c3df07c222f4a6c8713139a3c744ed45958b72169c2da85af137216544de497b8f1e50aa338c3dd07c21af435f867092971ec43d78a7e918b15cc2b88a528faf02dc05a8f488c2f0f741f089ed1bd228b22aec3dd07c215722cac99d0762194c46086bd0d7e23122b3cf1d142d14563dc801907ba0f84372959103cf1afc4bd417587ba0f844e48de913b1006627b86170031027e9b08926803313dc04f81e71ad6159c00c851514f100662b384f7013e079c6b58a49003225a40118013143a29942a281748a2b13dc04f81e71ad6159c52480190046004c4ab817483cf165428a84fb0ace027c27b8a49125e5a640f38a4b0572249a2cac5150032008c0098a4d01f616522b3c51509f213f4526851509f2182c4c48605125e0adc5254515948200644b0809f09ee16e42d383df07c239fc52b81e703ca164449385150f5a1e343e281d314ba14c453086af14a60e342a7869d2bb65a1a0bac0fb013e0f6c1f092a9219a12d4932401989ee05d404f94bd0032182c52b8f6b14a6290429e856713e2263419287d7068e249c30282b514b51f5e04f83db07c2486425891fc8acf182c4c68d210c0a4f7452d82b50199006627b809f297a3dac0b085b90046169c2da87d700323d7c2b3818d27b25a5c16886050736193200cc09f09ee0f6c1f084f914ca124c305899300320d0469093dd019a0cbc96392188033264c04f80190b5e0f844fa8217064a252c90c9171232a)) (q (ReplayFast.packedGroup 6 0x94c2a4815b117621444dc89270b72008c1ef83e105a63c7448f42d38032161405180b504a615240ad88bb10a226e449380cd1162236445988e3116e22bcb6f87b903da15d4169877f0f021e143898981060a1bac199898e860b5344534829913690b4e19c81e30e8a0dbc1c883cb0fa21652129d6df0afe02d405185b90b4e1abc04f858500320f741ef83e1142e3c74536853d02b622cc4718515064e0cc419989fb124e26646f4881314c20e5c249856b2539090600c808504ee45e2116c49309c606a49fa41ed82e202d405185b90b4e1abc04f858500320f6c1ef83e103da498494784b7097e4a54512822d0f5e094c4ff8a331e3a056c517856b1162063c46c845b0c5a5b12116c3dd07be0f8450b8a3b1e3a3a0c536849314c107b605a85850d3a28ec23f872d13ce25141528a80816b027c2c283df07c202d45018a4f1e3a1ebc52285710e26079c0f68a2b0c2e05c452441ed82e2079c52783e107be027c5018f1d148a1c4c2b885850f5e02d40518019149214fc0ad88af1176214445e865513ae26e406641e787560ec424e40a3813e16141ef83e1008e028c05a8a03149e3c743d78a450e2605c452481ed03ce28aa0f6c47f0c2e0ec44eb41e7890624ba051c0a302e3144c5bc40a383ce05c4051809f0b0a0f7c1f0856b1e3a25545068f7d140e1af447e41e78146161434e83e107be027c50b8f1d02e215ac0f385b90b4e1abc00c83db07ba07b423285130a2107b61ee83df1476310423b4171adbe028c0b885b90b4e1abc12081ed07c208b494e41ed813e0f7c1f081ed12ae159a116c17103ce16e42d386af045a119404f83df07c2094c4ff8f1d05a5094e1ee83df00a211da120c5b90b4e1abc00c8253060a12dc120430580320f84289929a84a716e42d386af0032133c120c5131ee508b61ee83e1045a133c25e9276845b0f741f082408147028c7a5822c848349e425b927c845b028c12996df1ed6079c2dc85a70d5e16141ed83dd07be0f84116877714ca115c2a196910c5a4a7452b82411d060b4a116c0a304a65b7c7b581e70b72169c35783dd07c2152493e929d08ca08b4169c305092628ba129cf4b128a5a2c53c84830e5a28ea051d6df02e2079c2dc85a70d5e094c169803701da0f8400c929b02c20f6c0518ffb0266303c177917281470f741f092790096028c82e8455253e171406589028147020c06380a285a705c41ee85b90b4e1abc1f0825324f2006494d816103ce43940c7905d010600cc0958ffb018e012c05142538abe15940b881e70b72169c3578585097e0cac169849304a50cae2b283db07ba0f7c2328f3721a6063c22d862d0482299424189368483119c28f84930a12011c3d796c511de22f435f8671090615720b8c1710482157cb6f85b90b4e1abc1ed83e124ce05c412083df07ba494416984930aca094e129872d0609094e12983059efa28b2129c3dd07be0f84741893304a6295a169c3dd07be0f8451785650e5a3a0c532893704a7121cb1d424182e2079c2dc85a70d5e0f6c1ee83df07c23dacb6f926f24a2499c28c8a2f045b1cb4b45417183ce16e42d386af0b0a0f6c1ee83df07c205c4116824104a61a744bb94a10a8a4994927849308ca29847418a3a84a70f6c1f0926f24ce14644b2854f294109062dc85a70d5e027c2c283db142e282c34e854324dd08b62dc85a70d5e027c2c283db07ba0f7c1f08f1d0b3e285c4ff869d24a105c62dc85a70d5e027c2c2801907b60f7c1f0817124ce498c34e8a171e3a094a0b8c5b90b4e1abc04f83db07ba0f7c1f0817124a208b42b58f1d13fe28343968923090e2842116c5b90b4e1abc0b8801907b6144c9354171813e16141ef83e10d3a285c78e8a6d0ad6124c0b841e78b72169c35783db07be079cb6f925683cf16e42d386af07be5b7c11683e1250a12dc0f384bf21b2064491a8019250e04b4120920c845b16e42d386af003208b418284cf05a62702182c22d0b72169c357801907be0f849429287096e0b4e0f382538a2615aa116c5b90b4e1abc04f858507be0f8478e8a1712aa1a742a792890ab228340ea8f7d140e1af495341e787b60f7c1f09255250612f4944415b8f72160a0a5c5b900460b3c9e3409f813e052c195822d0b0a056c4ae869d0b72169c04f86af069a008c1ed801307c203ec168837d060a4ed43f183a2829708b40ad809f069a16142dc8023029625a44ae823b124e0b443f18304829708b40a58f6b04a62924532854303cd094e0a58f6b045a16141298a450a7e0d5c28d89ee84a73dac2c2822d0b72169c04f86af069a008c00f85b507b60f7c1f0869d0a9208ec9dd8357019a0b4c12991ed237a0d3c923818d08b1052e29d855f1efa052a11dc71503b63c320f3c22d0b0a0d5c6c7414b86ae08b42c280190296079c52b867114ca27d4039c17500e608ea0f3c22d0b0a0d5c0a584250a3627c20a5c8c50b0a08b43d78715075a006405a8a49148a29044f78617029628ac272884f118219544eb80cd06ee079a1abc585045a1ebc38a83ad00320f741f08de9118a10fc05a8a49148a29040a5861714561394422884f118219544eb80cd06ee214c19a83570642262411b949289cb22dc44b88470b0e160ca0c81a308ca139230bc01908fe1cb44eb892f1496440c32993bc887f0f741f08de9118a161411687af0e2a) (q (ReplayFast.packedGroup 6 0x4438284f7283e1564283807301620b4a039c943123a248449a892d00e624c2169c2d305fe253c4a9896312b601cc4ba42ff85fe28244f48a01141e28541d786c50f6252e217fc5a90b6e19340f9901b1366270c4cf89ad00e71b1403942d3947e297c502895f14b2294438983810f6205140e88f7e84a7104422b4241a326452a11fc1f301de08068068259220d03be12a826b2049002600489cf123203bc159897c81df182400489cf01de277a078c5470fc903be15c8918801307d40f880091db6271a004cebf01de002410089cb0b7607d40f989e101e20afc19391cb2382467488c936f239209844cd40f193c203bc004820113960c841a1897d133607dc17f40ef8402272c1bd837d01de2792004c009047e2792004c00901df4d844a64009847e27943e381e32676002410089cb06720d0c4e3897d057e03bc0fb899a81df07d40f8906d21e204a41118faa801309044f086a30d3208044e5890903ea07c40f980ed01de0bec07882e705e6389c878911906720d0c4cd89c7001225f2120c1f504820bec17382f3068e4462120c1610402272c0fa802103e2004407d83471a42271c15f906d05e2424a11fcebf0d3e2782100c1f503e60fdc4a685bb0b5208048a8836506ce27940d8878d07260f2c11f82410d6e07d46b0914c8483279411f894d072616ec2d481f1025213ac1a186b112fa462c8a6821f1fd108fe34f834713c108064cd839913ca07d40f983f7129a16ec01085a90022275435b80fb01e61a9c98f41ed8e961de43a441e78f721cea0bacaab154613f455341718bca08c49cd416d8dde1bec3d5415ba796561a07ac03701ea0faa0a5d08911e61ef44bf410380261c9439492b2819b132425992648147131426184af24cd027e2a2854f0a963552042c387070a2e3a00ccbf11c0639e455040138026028c302801300320eec04f851700f6306c042409f813e004a05ac6c502e902ce2a59368814708fc009409f8a2e4c82011c7990ee1007e3d985868027028c38f8171013e16140098023003e283450589230f7214f40ec8f7d11e2281c45986bd02b5007e00980a302e216e42d3801f0b6a16bc9c5824f019a02cc49d82ad136d02ce05180130ad202cc108801f0b6a028c9c5824f02a20e6c39083b5004600642dc85a703ba052c684819902161ad44148f730ee20a04096897a8167028c0098569003e16d49c5824f019a008c38f8f830a7a0ab44da402382c2028c04f8a0307363d7a009c0a30e3e05c40098023148a25742a08a488047008c29e854b12c9008e4b4854514c9004e051871f02e2161400c80b3016a040c3bb8671127625a453287d70e82051c0e88571002627d40ba81051015004e0b8893b013e28340518201124e004c19e82b31325004e051809f02e2283410089270b0a16e401185a707b6004c1f086b501f60cc4607410380321ee447893c103b2243a05ac1710b0a0064522895d13922922059c0a30e3e05c42c28019016a07b40b6810303ce2914497895d149202cc65689ef0402233c493420183c60ce4100410382da02d40f680a30e3e161424989650d4a16140b880a30e3e299445988e30032564419088cf0206249a100c7c707320f2a0b6c09f1efa0b4c5208f7d126625840a380f302e21d040ec88b1268205b405089b083db028c38f809f1406282c2498f7d140d056e35288e30b0a0064370410387325bba05ac585016a22cc7be8a4112c21a940818a40816b22bc44f88b311c6028c38f81710b0a006435e80b5149225a453282010ef21b840b88a490d4a161205ac58501461c7c05a8a4512ca1a94051871f148a22cc081c8910032136205ac0b502b622cc00c88950b0a1af427181a9115e227c29185250c2a07b426a86a10f72040c0d180fd09c222c49a088e304a6090468f42538032007c00983e1251645bc23280b10f12020c82d4241883e0c84011801301f60f741ef83e121b627b47d18135120606d4063847902da25620f6c6970b0a1ee400c88950d7a138c07e84e111c622441ed83dd07be0f8493184d701da294c23286e90642107c09a81b503c611e44958a370c12333a0adc8af113e006445988950b0a1af427181a90a4a1c5c291861509c2238c1ed83e1125e25740ad9259090e120c525872d1455056e48585850f721af400c83d10b920f9442a886110220fd4374842d010626f205ac0191166161435e87b92cad028e051815b02e229e2051c171048202d42c2869d0f5e056c0f68575014616e42d386af013e0f741ef83e1141a1ddc3388f1d14ca5b1493988ef133a11ac93f424187be0f6c120853b1e890906120817104a50b4e1ef83e1104d094e05a85850d3a1ebc0ad81ed0aea027c00c83df07c228343bb86711e3a2994389874511ea23bc471899d0dd619544ee83310199090605a85850d3a056c2dc85a70d5e1cd4120825305a627d4647815b07c20f7c04f8a0d1e3a29942c286710eee1ebc0f68575016a00641dd80cd13ba1954460889710190b4e2dc85a70d5e02d42c2869d0a260902129c51307ba0f846f480b50b0a1a740ad80a30b72169c357809f07be283452b8f1d14ca124c947415b8032161405180b504a615240ad88bb10a222cc47196df013e16e401183df07c226e449382d3059e0c144f58f1d13e6531c49f8950860b1afc19386ea85a700642c280a3016a) (ReplayFast.packedGroup 6 0x5a0464948a39ef20bec72248919122552c70a4891ab1a55da43fcb11296a2a3a423c4ff278121161a08d210bca50a410a813b25824caa116c8f7108e23d444a822c906319043238586904f024c09795ee9023120c2428d3685a70ecc3e8868e853b061c9734299806e0f9a14bc2fb21250a5614a8009054a002414c8914852b0a5c16982950c120a7214ac29512290b4e14b87d1286a0b4a14bc93d00120a5c4dd429d801209f414e8982901f071c0e580608e47165409b44a38e46128cadf480d8b9e1932405c05d2b6905760ae872b297e12a41b447e58af215dc5fb8bf9028e1efc75d87e50c0a2fea3f2c48715451f5e3588196879f025c314824e86030c04a108bf88603202c9b08bdb13160774180832106462f3c0858d2127b2548c9c585e50e3e0914a148e348603543c9698bf710164d845ed869701da1f9442688310fae0c0415e93c727b22f4c1e78bce90174d845ed81db0afe543c9698bf717fa2fac0ad853d066258fc45d88510fc90f3e1e78cd085cf4534173911a8fff02fc01247e590a61f5e1c18bb08f7b076485047b186da073414093ee8f13121489447778ba21a1c38086b48e97203c1fe45b18b6217942f1806100490d8e1b183a28e931e4c3c881fd15ca073495a810b0b2a570410c4745a97e112c78e41a58d0e139c2f5805f27b65a0408a81a48e8317940f885d10df24bc4b66873b8c4e161a39ac3310ffe536a009c01318f91cb60098e748e4f004c772471f8026382238dc01316c51c5e0098d6e8e1f004c6664601802618020d2c01303491bee00987268ddf004c6da411580260452375c01311851b26009969c8d63004ca3645fd802617f2357c01326051a8e00986c88d43004cb4f4699802659e2338c0132545197e009865e8ccf004cadb465580265112329c0132665193e009937e8c2f004c6924615802651ba2dfc013290916ee00988fe8b73004c9f145b780264f222dac013219516be00988dc8b53004c9aa419f8026067a2d3c0130e35165600992d4804b004c0124587802616fa0f6c38d107a511c0f6440b88164f5212cc25904aa409a12cd10d04b24052292c5251979161600983b92b82369c6ab45838cde3b0a2b3c7390c71157614194808a4b09ac13690668a4707544fc40f1871a03c2059c1d50165033626280cc884f1714213451f86de3bd2143c1e3050d14563d38c10858300e46d640ff81fe0b02288c0bd137d0bfe54282fe821f16ec08745098f7e33fa272c7cd1e611386ad78cae89b319746a544d78a26351224ec5c91a2d11fe3e8931c88df0ce46bf446d8f7e3402235c08b16d9011e0238df888cf011c784443f808e3622212c0471eb90fde0238eb487eb011c76943e1808e3a421efc0471c7d0f760238dba87b7011c7b043af808e3cf21d5c0471ea50dc60238f6486cf011c793434f808e3d62195c01304fa00249ef42ff8c462b1a087c6d1021d06be1d781ae84ff1ee4a4e423f86e2426211cc7bb2d4d00763889668802307cc13f8009065608fc11c910700220bfc136801c8023004417f9361052a002448a82a513750cae0fa81f305fe45440048921052e268a13fc01105fe4d8413f837104fe07d40f982ff22a20024150892084ff07d40f982ff22a227f41bc89a68023004411f825704aa09fa11fc91500120a84ae78813134d004617f9451002200244d382a11229004600881f503e60bfc8a88009052e248200ec649235d00460f982ff0012007400880b120ae08fc48682a512d60cac32481f320564452195c2ff03e619245b5423f86fe08fa17fc32b05fe0a560048295052e2492195c2ff03ea07cc1b389c306560d3c1c6836502a22522195c32b07560d242dd85a90d620f6c1ee43ab87560caa13fc00903e207cc13f43dd801207c40f983dc87b70f6c00481f103e60b9413fd10704fe43d21eed18b04fe46c21edc00903ea07c40f9919f04fe460a1c0c0471ddd0d9e17f89a6869f0d3c4d3432b85fe574400442ff85a60d0c17f85bb03ea16a4b5742ff868a0f22169d5cf0011041608696ea80e70a243c881b5267500260048073020a0d9c17f848307b624f2082c381001204140f881f329a64d344888791127a50d449282af122904161c0800903e207cca69934d020a0b4c4ca41058012534c0f881f3269a041419582d314450eae0f890ee8657599ca69410580e60e0400483dd05720d341dd82ff07b6265419580b703b207c40f994d305121e7c3278799037a070c60c89f7020a0c8487741058f7e0eac429940328b2213c29d84f710fe11bc23683f3084613cc29b8a5914ce1b14082936687bb002415c81f503e207cca69934d05121e645de8a0e85ff0bfc0f881f3269a28d2039c07300120e044c883db14de534c49c8791057250d450f43db83e207cc9a64381801207c40f9934d07010f4627f95fa87635b1c1cf4381843629dc75f8381127a0acc5114381856a370a1b3c07300120bfc1c0836712710e06039800905fe121c2428a3086ef448489982d920ed0d9e240892886af0d5c53189670a8a291a1abc35712c614f44ad43578a82152c521434f86ee268a195c9bb14460dcc50742ff8182199c53940738012534c3c8940f0012534c0f881f3051206d43c880730b250b4e15880aa80e70024a6981f103e64d3414481b50f3e30640fa81bd0f320db43c8864f003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c35948ffaa4e11346ee82611c2123ee2bc8b0f1a6a0e741568ce091ef02644778e010e3215dc2bc857d11ee37dc28c8d2f1a0a2c3c2418dfa91ef026470a87190a7607040dc81970f361e4c2bb844d1c221db46fd87390d8a34ea477c0990af615e4a8e968111211c6604c857b0af219fc70096811c2a155e38c85568cff12bc25b867f1c0909662bb857904b1203e0e381b9083e04d239ac0990e32134c26887348e333854267867f883237ca2abc4c51c09099e33c867d0cfe4e6475c42599a7234cc29f8d408133099c2ab835504a6063412c809884cf0d54129818d0132203c13382598e32549c36282588e33094c1aa809926d60634a4d853b0e321164362841908223d6c26e8f28901f14ec80d952708b9099e129839d0c92598204cc5770132094c4078ce3072e33241338d3b0af615dc69585791a5e1e4c0dc933b064235d419c8ca8901f15dc04c8355055a2c4238cd5411b81099e2bb80990af234bca4d8253031a0d5429d879b0f260e7467182670eda19241578d3684cf1d9c13340998132155ea4d8253031a0d5429d8719095e12e425b880f0832155c792480f9b8e3e143b38f8104f24e7238cd49b04a606341aa8dc10e323db42628f790ece54e47ba4719a93614ec20c8f11099e3de42abc76708c10266a4d8099101e23fc76a85571ef2131426789068aaf526c0ff8e450d120b5c75c443d899e3c4204cd49b04a60d542bb85790a861a9c04c839719a610f438c855706760d146658cb517fe0afc0fb8e20887b526c21e8f79095e12dc7c2873588323c9221ed49b0a761acca9186ff273a0b5c75c84af1d7902662bc85770a86298c129818d0396071c0e087a1074233cc39a832106460cc41978cb51aa62ffc18d820d06b20b1432a8099087a180239ac5430d4e526c38c855711de12bc39a48ef825a1c047c245578396071c0dc81c11daa3b8425786ff1dad0d5647d835511ee150c2ab82530a761e6c3c98577157e31dc477839d188a0ae463986490eda4d3c70084c709a2241e7b684191e2123ee2ab835504a615dc3d0949b12120e744778c45120e3b541918331065e309c63a88fb1769241e2bb857b18ca241c63a87010e163de42628f6c920f13ec483490986aa23dc2a185570aee31da47fc8ff120f04b47b648ff8af615dc6a684fb098a1cd46ae48fb985a181c56948f78aae15dc2bc8c6a8e6b1c047bc47198aee15ec2bc92ad0d663b840968f848aaf0d5412985790a9214f438c855718e20e7462147198af615e4631455786aa13e43df853d04a60dbc2bc855718de1a94198898c8aaf15e42be8c4f0aae5164240860518d9155e2bc87a106460cbc6128bb3185a305c1508abc86ab15e41aa8c5889b3076c27e86bd0e690d562ab8c610aee094c62d836f039615ec1cd839d1862315c61f871903b61efc1aa8c2315720ae41508c5d18260acc26c8bae8aaf15dc29f8c5a84cb3ae426e8eb084a715e42ab826504a61cfc47acc610a7e316239fc5490a7a31c2129c55704a60994778873f0a9214f43c981b90af20e0c1e68cf68e7f06e42ab825304ca3bc43c9873f0a7e0e0c1e68ce88e7f15e41c88d3484cb094c13288ef0e7e3bc2477c5770af615e46328c6b0926316a39fc55704ca0e44407426584a614ec0dc81c10332526c7aa42538aae14ec0dc81c10332526c0cd85770d8a1cfc779826504a6316c1c88d3a84cb15dc2bc8c6b07223552129c5770afa150c6918c7704ca3d042328f2b04a6114c78884c3082a230a129c53b04a50996a93844d1d2609947ba473f8aae1b142bb857b0af215f439f8d192aaa344239fc557038214ec362880f0372066c05685770af21cfc6978b110a32204447a844d11de1ce439e8efa91eb15dc62d83911dd51cfe362880f0aee15e42a184af097212dc59084851aa223bc39f846511ea114c78a84151e0123d629d84570822106479748ef8a7615e42be844d0882181471c955c8e7f3bac782873f08a63d3a407c5770af615e46a68d55092634ea362c57d0d8a14f429f8d0d09062c5a362c5790afa16c4241955e8b632c3c2a48b248aaf14ec0dc81c10332526c0cd81610f361e4c3978773089a192422985570b623c547198ee7025a0ba476745b18a7606e40e081990f361e4c0cd877308a60584a4d872f089a19242ab85b10d8a21fc25b880f11861464472812d1dd60ba4768480f8af215f4a958d048d8b15e47788f3f1e163d547208519096e09a462c45b1838214ec0dc819b0f361e4c3b98453089a0664a4d85770af216c479f8f0b1eaa146425b8d2e8b6305840e0853b03720664a4d872f03361e6c3c98773089a1924229855710fe16c478a84b70d8916c629d81b9038206643cd87930ee2066c3b986490aee02bc05680110396071c09684150dfe107c9c880f70caa16c440793a104122b4a43fd49b1e223db472285cd00720fa40968415083e217c76a8f2b1b1a1fc4025822900d1155e29d84f70aae160436284af09863c42362c7930aee15f469b887f090a341a2abcf3f1e163d5472085cd0072130c28c855707d50d563628323057e0d541e0426791de23d4a938e9b1caa099c70e48f5aab209e447248f39dd63acc0c682e31bed23be6e58da51b82098428c8daa91cb38ec28c8e4491bb3de41728eb8918b392caa38dd491873d1c28c8f6c918315ec2bc949b2a3a) (ReplayFast.packedGroup 6 0x4f407d801b0bb20d5435a85b30882230c2d680b50f4a1e4c2a083731b3a4ce21b9c10f0aee02642bd857906861824b198d3705724b221aac7010141096604c8043014210640e381b9027a03ec00b801b0642176408785770af234bc5c381d50e0215e42be8d050af634a42bb8d2f0d2e1ad469985ad0b6613f48dc935308823cbc2328f46835f2cec5f7854117d9043e050809904b206bc25d84af021e1064208841d038e06e42bc857d1c0a3cbc0ab801b027a1c047ad947f08ca16cc2208f4684ff3acc75b84651d61043e0d784b7095e043c78a80a10a76174437f86b50b66094e37e8460835f02849a781af1e221344261887f1c0106be20e80a1269e026412c81af1c02010c07d80dd1d7209fc00d81c7037204f4129934f1eaa15e42be84651e821c04a3c844084ff38040968ed505ae39120d7c0a1013209649a79571083636347aa81af1b82111c7a08465081e3caa0d7c5770af205940638a930a7a2a42087c09904b202849a7810f035e3c442228f411eaa1194129c4111e5506be05a80a10ece4d3c0878ef30baa02643cd87930372070426884c31c023db409683cb035e0da437f9378835f15dc2bc8b690a7a152c5b98b5306e62d9a087c0b501421d9c04c8259097612bc25b810f035e19fc06e82531e2a38cc096956284a7104420c8f471eb6119479741af897612dc087809904b206bc20881571bf637dc2328df4835f12ec25b810f016a02843b380990af23b9c7828df30a3238cc0d792ab1b6d06be13a816916a5043e05a80a10ece02643cd81c12a4e1134222836b1d1a3b9c6f98db72a46098c0b495d51d5d028605a853b0f361e4c2bd85790afa1db408796ad088a006c25380a1035e3de425b8f24835f12e421e40a18f261e6c29d80b50eda19242bc80a118b234c41588b0e814302643c9879b0a7602d43b68649021e15f422681af0aee15046838c5b0142204458840a18aee02846de41af97162d3c1588a8e816b02640d780b52a5106be2bb8579013e06bc29e8543173d06be2bc8577013e2e642a48b96821f026408781af04a609fc12c433f8a7a150c2a28b9f0c922e6a12cc2590a8a0cfa129cf510972094a19fc5770af215f45bf854b1a3109fe232827f097212bc25b8f3b1f0a103c79242539e82526c129427f84fe1314267825329363db4795840f1e2109fe7bc95331e7509662bb85790afa2e0429e8b7e835f06bc7aa949b1ece094e2698556835f12e47b3410f81321e4c2bb8579016a54a4324810f17162d3c1579633055650d459d410f8f26026405a95290c9215dc2bc810f0a82316469882af2c660aaca1a8bec821f026405a95290aee192469b8c5b05622c4205ac0990aee15e405a8f69171102d62bb85792aad02860508b10813302d408780991ea21c6417d8e3a8133043c05a87190a7607040dc8099032e0d5422682530a7607040dc8099032e043c3c9879b089a1db40d78e551c82396c39c86c504b1094e17d958f04c23e2a087c0b50e3214ec0e081b90132065c9a7810f097613447a084471e21043e29d81c1037202640cb8253016a0dbc087844d0ece368c71d868911e5043e29d81c1037202640cb8253269e1c641aa857d021e096447d827f11ee09b4aac8db90d863d8c1ce8af10906335a13fc53b038206e404c8197021e096405a8e3b1b72168c2d98e410d6a160437f8e4a84b30d54129857711dd043e29d81c1037202640cb8253016a0d541b7872f0d8636e471d8f4f04c23a3c9ab88f2816b02d4460810f016a096421185790afa23946828b0f09063902087c0b504b21c642bb85791a5e146408788c11145096638c84bb2af206be38c87352ae5043e05a8423269e239205ac71901320d542bb857b0af2043c26380b50a92150c6a18b2105de07dc5ff81af19e6400c4d48d52835f1c6425d8099038e06ba05ac719021e131c25d809906aa094c0e3857704b20cfc05a8cfd05de07dc0d78c06816b0dbc0e385770af61e842bc839b073a32fc6798ced05de0b8c0fb932f17be210c44a80b504fe328219fc4c70976071c2bb857b0f4215e41568b2b16360e6c17781f715d22a9c8c88adf04ff0cf418d8f9b1da9096638c810f098e12ec04c835504a60dbc2bd85790afa14f412c8b1916062c941ce82ef03ee2bd44298aa528b221342328895135250bc59142598a7a0d5412985790afa096468e839d055a336212cc35509060ab429e87190976134c1aa857b0af20bbc0fb825919d62f7413f8cf50692241a12cc7190976026412981c70af20e7460081af88ea0d0c47f8734821f0d54129810f11f6043c38c81b906aa094c2bb857b0a32147447788f7035e0e7458b8d2d0d8a0bec17781f703b246e45fa88b504b106be2bd857d19be335c57882fb05de0b8c0fb81d9016e120c0d78bd92372327c673833f120f3b8447fd34f1da923de1b782ef05c6214c424883f265e0ab458b839b15cd23be5888d3b073a23da087c7190a7607040dc8099032e02bc056835504a615dc2bc88ef162234bc17781f70a322fbc08788f7855a338a087c57b0aee34ac2bc8d2f072e33246ba8ca9066e043c9cc8ed491df1cbc38c81b906aa15e429f86c526d62c3c17d82ef03ee07648dc8bed04b20ab445a8ce08e3314ec0e081b90132065c1aa82530af21c644778e0111ee375447f8df70a3223ec0fb872f17da)) (q (ReplayFast.packedGroup 6 0x39021aac1fd03961e941478c9a84b30af412c957f04b20b8c05a8e2504b203b415e809906aa084212cc2bd016a0264108835704b237941aad6cb1121096605a83551c4a0264108951f06aa396c1e582591b4a526c72284b3025235cc01486131c66576442a885f11121fc4ac5954d0d8b012403280c71c81184e6b98da5013208442be84430822390471d8e37018e395a12cc099042204a412c84511c6509666b9949b1c8a12cc01795d910aa217c44487f12b1655340fe804904b201a21aac2e501320844a8f8191016a3b840968f85057a526c46e85770af204a428e86131b9e15ac04c82112a3e1cbc3b58f8b04f2171c04c82110d8a3c9422184111ece3d441aa8f3a8d8b12c49ba950710aa1b14aa2461381320844a8f86131f160264108826d044e114437e4613813211541084541825235ca1e5c0b511890d5e1e583571c590f2e6f680b51d960264108812d1dee1c0471694f302523bec6c085c704da00b411381fb04c2206411787ef29c6399a1aac46510e909862bb857b06aa056c114cdeb180907ae04c821126da1ad43448ea8816b0c8405a880f0452150205ac0b50ba207ac10d8321013208443cd81c703821e8443f951f2bba0c6c18e86892a464de42f2858706d61bfc1228844845313dc05a8321038e06e42e88139016a07ac10d8321013208443cd81c703821e8443f951f2bba0c6c18e868926f2548c2f28587108a09141b540b584c2184c05a803d064207ac19783330f421e4c06e812b0e1a08a442143019c8a1374aa64229813208443c985770af606e407d81910796339c67884f919f502d6130861301ba07ac1998099042208a472d82ed1c5a064404c82110aee15e42b580fb0e5e009c02180b484530bc41148d9e816b526c7228e5b1c6602d425e88da83d7026410881eb06020984a4d861301ba1c647228e5b2a9a0bb471681910fca04ac07d8d73004e010c0258e3300d212f4a6047e58602098438c8e5b03d65534a4d8e450642071c3c9857b03721e84421870d09ba1b7ca748bfc8e330c04130861301ba0bc41748eff013208440c88f9329ea03ec7c58dcf008609e437ecc991e49184e37e87191d910c0619081c70f42174418086ff101e586443f43018642071c0dc830101da04e2180c1eb06421e840e38613063a0c6c04c8211269e15ec0dc83011c9639146ea954d2a3e03746e884dd1c5a53d472a8da504f62ec4118813c860315ec2be83210f42071c309831d27b60c6c34485d105d222540ff809904224d3c3c9857b03721da41e588111dee3ba4779937909ba0c045ed87e51679225619087a1038e184c18d85d10c164de2309c321038e06e443f813883d70c8404c821103d620441308769112a0bbc16b86131bc122560f58dd504c20264108832110221da416c8e210c271a240ff426184c2396c1798dd484c30bbc1788e1483d70c843d081c703fa0c740f58099042215dc2bc949b10fe1bf444a8415083222d417882e91ef23b2479d8f251dfe0f6406e8ccb0bba17340c88f93059e0d642b58f8b0cf23a7c397861304c24c4245ac87f0dfa0264108949b1c8a396c7108e3305da037466584bd1c5a53d41a683591f26369470e88231ca9225619087a1038e07f418e887f10860c843d081c703fa0c7443f86fd293622547228e5b09661b7c0e381b9027a105c71b84a72e0e4df244ac321013208440e381b905e20ba47648eff01ba064407d803d027921fe190809904224b14a8f95631c420b5471648439f0a0bc47254037908600dc0178d6c908737cc0158d82902320444218de505d237b2421c2ef05ea3b2a408ce252b02375239ac57b0afa19fa38cc2f11c411bf616d82d71cb51b16444958a8cff178c20645a389ba129ca7294e68aaf09b41138a208a83392c1778e0486af0d5c77f82dd1d9114766cf82e51af50f361e6834a895b36446bb8d8d094f137499244759e2a39dc6c8821f193110f630f87670c990d5e17282f71d51096612c8d73043a35da12cc223044e3862129c2a905262b620d7c5790af622447cd88a31c01043e2bd85791d8a3e6c7ba40b58cf219f42568e448133026412981af021e18243c981b926765982050c5f70b0d026612981af0142174412c87a503961c04117828f0d6a16cc1ab843d04a606bc05085d10e024de41ab809906861e6c05a87930a761dcc0e0836d073d10f629d95272aca117a1abc0a10ba21c0412981af045e4de4087823304b202d43cd87930aee06e40e085790ece0f341b48c331b02399ca618ee684a7129c10d80a10ba210f41298541021e028405a80990f2615dc0dc85790ece0f2cb19832f043a3892129c21b0142043c05a85770af202641ab8793037211d4129851d0a821d9c32183cb0e3e58cc2f2832f1cc5150612c810f0a761e940e587930372115ca93933b051a320228ec21b0c0a094a253c0b50f2619243d2867684a702842e88259016a14eca3f85ad0b66094c30644758142174421ec7010d6a028412c80b50a7616b42d9933904a719241294259838e10640dc8259083a04da0d7c10f013215dc2bc81ae86e7204468343558aee15ec0ad8bf284b31074021841901421764087934f0132071c2bb857b037215e42be813d01f6006c12c83550d6a16cc22088c306e60e765c48b8509fa2e321b9c41901424d3c12c857d0af2026402181c70372) (q (ReplayFast.packedGroup 6 0x16a2114c03525e1084601a92f883d700d499641e9806a4b920e6c03525c5036601a80d8839700d43d541c7806a07320e0c22917e506e624194111a2506be337855682af1674216410f80a608c4a1140ff871a500a069c48717cd02d621085e30c1902662d2860c80d3120c5eb40658c8219da01bc5ad0d6900d60ab8069025a01a420f80351baa072c0d78e5b098206e40348d73009600ac01b87f110be572c20c8e32806f01940658e40806b072c0d7803500d2106406984bd0b96107c01b80ff037100d60e58099042200d403484431ea211446e781b9035e15f420d810f2a6202d201ac1cb1c2a00d40dc80690382034c9db85cd083e03fe08783eb10be1fc407f41b980d2071c20a81b8838f01a420a8e368373072c6fa82fb1e75043e0e58d9f05f635b2069c1cb1e4a0bec6f940b584c237ea034c0d3013208440e381b903d204dc0c882770396055c03480b5021e037407d800b04b2099426481eb0e6a38da132c7351e75096639a8f0083d71cd406a8d852a0e39ba087c27703d207040e582591d92388475c851d1d5e397c2599506816b034c04c82110322096402180fb01ba1044758406981a6026410881c7037207a409b819104ee07040e582590af615f41f980b500d2110c02180fb01ba3b2475c826504fe12cc68140b581a60264108819101da07040e5836f04b202d42bb857b0af2396c72282fd096613744198d291a5630d45c2406981a6026410881c7037204dc0c880ed00d20fcc2bc8577013208442b5872f0396034c1b782590af615f47648eb90a3a3abc13282670966172c02589032bb234a46818d2b170a216c241814711a23aec3dc86a880d315e42bb80d3013208440e381b9026e06442b5872f1f26072c0ab80dd29ea03ec00580d500d2043c13c8dcf1ad250ec6d495071b6d043e6cc8f1f19f2541c73e406983960964034810f1b323c7c1808e7c80d3377c0f580691ad237046db8301843e0f320f5ce811aee39cc735804b2bb2137498288550b3a583a034c1eb1b063c440349561094d07ae66381eb10aa087c3ec84ac84ef07a4069815704b202641088ebd1c9609dc702819101ba3e4ca7a80fb1f02371c005804304f2035423a41e982ae0c040f481291c0907a61aa83010396055c1ab8891035e38546ea83d90cfa12cc0f485cb082e0dac6fa8dd9009a17741e58df3007258449f243cb882e37d404c8211089e110c7088dfb1bee1844232874a86af04a40ab435582ae04a41808e05039606bc26e84171be90c060e081cb114609dc20b830109ba3cec17d8e368603072c0e088a3096a15dc2bd857d1a0634ac1308483161909860e5826084ef072c7c282fb1c9509867b382fb1c8107ae13c8c988397034c04c82112d96055a069c0d30ba2055c0e5870104b24de4abf81291bc1072e069815704b2072c6bd86892db1072e069815704b21c042e881cb26f238820e5c22703d6034c2e881570e02070412c80990422072c13080ed26f20d5ca798eb91d8a09dc1e6426183d613dcab741eb81a617440ab870104b207ac9bc82f51d7a04b46f041cb81a617440ab870104b2072c9bc8eaf08323af20e5c0d302ae1c0404c82110f4a072c3c994f304c208bc1a1828f0cee466a069c15704b20264108835501a6396c7648eff05ea385406e83011f0a09a4a7a8dcf0252367c1e5849301f605841e68f25089e3e2c7b385c7018e0f4a249c0431e4a0f3625894aa8797034c1138e5a86033854096815681a7055c0698e2d05f637b4180812d1ded0c060698e2d05f637b40ab812906010dae02980d486030d5425980d3013208442bd8d8106023b9c20884511dd236cc77884dd018e2c32180c0d31b02576442f87f11c5a00b42bd857d00d2399c9ed8ee901ff089ca844069805a012410f806881a70d5417b836b1c660be46ea82591c42055c1e5830110aa1f6407f8e19045e1794186939b01a50c060ab95d90a8103fe17b82f907960d540698417094e38da06ac22f1cd9034e17b8d7306aa0bdc1b58e33005e12f417c8dd504b2388406e8d630cfa07040ab80b5013208442bb857b0ada53d46d288c52bb2215442f885b0fb222243f8889d0d8a553470c830100964df41868a3d194e12641fd8d2b01aa019435f80d301fe02dc0ec951a86d70bdc17c8dd502ae02d404c821108a204a446284b30c250d560e08e451ef20bdc77941c189224d3ca4d81ae82af02d40e08ee102ae3b2c17b8e2482af02d40e08ee104b23a8c04c82111c4a0bec6f280dd03220d540ab8ece86ab02d41b58edd0f2606e499d83551d0e026410881c11dc2389417d8de5032215e42bd82591d463e6c76a84bd079a36bc411834d073d0f3605a8e2504b23a8c0e08ee105f6379406e809929ea08421b5c0b5013208440e08ee11c4a0bec7c98de486ab02d40e08ee11c4a0bec6f282591d460d6404c821103221e4c0dc933b073d070605a82591d4607042e886890132084435b8769102107062e880b504b23a8c34481f5013208443cd81c7037207043d0951f258a548c18e836b26f21adc2f286ff0e3e091409e82311089096605a825905c20b7c16e8e5b1c4a0d540968dd486ab174438080990422392ca7983551c3208bc3fe93be86ab1c049a78e4506aa0af43d081c703fa0c7c380836f0f2606e41e643558af615dc2bc860906860d54956849329aa) (ReplayFast.packedGroup 6 0x247e9229237082210649189241123756f4232890a8be3032c48f42fd8076014c6ab81dd0b090b2604582670306016c17e40ef866e0044077861f059219742f88d950b9e19d448d92ed123b06f413b85ef0b0d246e33a85cf0116365432e861f077200442f286170b0e084413b86d102a202c40058609042d24460ee886290eb47d417d90a48be30cdc164865d01de187c1358269002221d4b6b92ed104a407c12181bd036a0874a2e85cf0cea17c413b85870bc2178c99496ad12362a7c1568bd690eb0cdc164865d01de187c1358269077200442e786750bca161c216835520611aae00886aa8edf21d491c46ab9b920a3c32580510c9e1aac3b7481d8d4609621a2c91d0f8e0d140288dbe8dfb1934ad585870f8e1b02164c0ef103a365430f85cf0c9a1c8422a845304d20cdc1dc80111222145430585f700a2161c1478939037a1dc483e87c714f60b2434d832b007e24d228acc87123a1f1c6df85150df92446077881d1b2a187c2e7864d0e42022c2298269066e0ee400882810506179439689330c1608bc10382092dde1a6c49c8911126e00fc01249398eb210b249bd2b9264e24d6a7b96609267321c9d082612ddd24761e396ef036a3722484c07b1aae321cb0e890892234ae406e80e92cc2303c17893b49213355c64381df0fe52076077861f0b9e19341358269066e411c40e90410822107420c8445089e51047c889091bfe246c82580cb12171604582481d81de187c2e7864d04d609a419b827d198e215442f881d0fe2242c7c8822701960002485c26b04d2105c821833b2da6407a19dc5e502e208c464393a106765bba077c25504d203bc19b890b0cba4fec9a695c1037a06d402b91ab08a646942e689110fe700446ab86550fe5242e13480ef04aa114c8d291ab04aa09a4077844d2352173466388550fb2242c488cfc5044e032c94c490b84aa09a420b91a72aa24604272c1710462179464384e52741179eaf685e711731c7c3b7473d809200bc102c0670fd21fc440e885f040a165c45c4337924e24cc30287d100a219dc499860500a2249c3e885ef0c120ecc485833700222444100864908a620c422a844d12460d5423a842d123a46ac12b8fa92226445c065873d04a62ab248ed1072292450488d9145229a133c4cb92db2a792446a2e81b10c3e24744888db09267249c4098ad4924f2a6c304919a9217242c11989269263095c1389114925f4504232913e8403080412b826f200d24b6097811f092524ae097811f038d248e89e82572211248680e82e120110cde493890b045e08cc10d8925066e09b41348921079e509491992371fce462401680cb1245248612a826923563f140658920924f249c492433784d609b413480ef209a505c30f85cf0036024c12689112a862b541a2833700a224aa488c5cf002217bc3e88673122124ae1d987c710862862494c08f0ca5249e84e8ad4924b2a6c3048d7c9247012403387e90fe21f6442f955124621044663922c924309b412a8269235e46ac7e29181005a012403387e90fe21f6442f8cc7234a111420891a92aa2469a48fc5cd253124762f28011282e187c2e78015012609342c392bb0e4a0da248dd04520861194823491585e64532485c90b0c12245248cc49301621ac43f94915a98a35f2489c519160517c600885f10b9e19d4488c2770b0d243e3a58654921b002c01f968f0431242e54d8c9d15a92426afb8e46920f1ac40e348ff81ba009247dc5d91a3523de2d3876c91e70a540588595261523be1938ca091cb1d541ab48dd8df614c246dc78f0f3e19da468c2ef05e645b2462c79d0a6d230e136825b222521fe80d887f270d230633780c9262e5bd424748b58b8e172c87645678cde159a451c0311c99195e44e850081230254048838c80cb195c0324895a5260b948f04891a26608748c348878442089487c487fa97e549243ac2fb2171211617d924290870d5416748338df614da414c3b50206072a413c3b30fa20d5a411ce9505f60b8c8f5481190220bbc16b909a902342a417191c2901f05640aa8024901708ac94c47fd8d4e13fc2a492a08fdf06d4a1c47e5876e042c0e345f386821b3428b87c10e1a17cc2ff860b0e3e096433088448d273b7c34947b1922e0b9c83847ab8dde2bb23d2c5d70e591e861ac93368f37130c28147938f8a158c2c8474b80b6015c0e3474187961cee0bb81c68e6b3bf41728ea48e331c6439a90e5099e432239ac4b70972433a38cd0e321d51bf639083990ee11bd632d882108f65a32379c5e502e219d430b85870da2072a362c0c126c91aa604981c68d430d2409d45af8b9e16bc41b468f87663cb41e683550e7500d601a87b085a700d4169467d806a202a32cc0350e81194e01a882682db00d40b64613806a5b822c2c0350b0916fe01a8df08b5300d45e4457d806a3b022bdc0351d5515e601a8f1a8aef00d470d4013806a004a2b6c0350de5155e01a8e42849700d4125406b806a01aa2a0c035110d039e01a80e68a3b00d4b6d44ad806a56b2253c0350d41126601a962c892700d432c4475806a1a3a216c0352d990f6601a909687a700d4b2743cd806a5b921e5c0352b910e3601a92fc86af00d4ae24355806a5182180c03529210bf601a865284ff00d42df4277806a518a133c0351051099601a939684c300d437a4259806a)))) (q (q (ReplayFast.packedGroup 6 0x452c12d91070502022c8a180cb227a1714405912d045e18f464381df27d20c043e68ab704a1059e04e815d009a03bc19b800b007e0104057816704ae09c48b591151f6e41fc8ab80cb0bca07bc15782ab00f245dc20a915f009618c42e482e7288217048bf84e50d0e4eba173d16b08f645942328a9f151a2bbc11783952dde2c2a03cc07926960002102ca8b072a2bf20f7ca9507120e541bf8af9165e2bacb7780d51431059e7d79143227a41c48a580cb0b8a202c89685e5045e035499c82e6813b013419b83b9013a57040b38281071602c422a82c903de08121c5c04d007e08140b3845503df187c19b8281009a027422980ef077200442e785e50b5e550c0f789330ee2081c3e38299264e147a14cd0792cc10816077914302ba3ebc065804d066e0274229913d02ce187c14083b90022173c2f285af2a8607bc499914d045e1724405912c82cf013419b809d2b82114c0ae80ef23560a34491844d037a06d40b380b1065611540cc80df0a660a6412b910b1f52444c102910e85333ebc8a09149228a081606584b70a322c3a0b3c337009a1c4407784531246057401f820504ae3ea4065803f20d602bc22a911302ce13445474205889a441c838820508aa4522102d14109a20a6442a885b10c22274a788997125e45149ed84db09ce451c2c0879a813b004404e80510c32179a0aec04d01de0cdc13e801100760e2c12b827102ba1974ae086c9002e08149a692ed25ce06f40da826f22d643fc20b915f067619548b2844b033109be3208514840b1974ae0801104de161488a415d809a0cdc1029605104a0e2c138825701de09f41ea85dd22d643fc2f8821b082e457cb0a833b09b6459431493870882112c0ae433b88ca0cea2f8c04d066e58146ab8c8726c20e4460545dd866e03bc026838b04ae09c4102960507aa355c6ca815112110f5600891150516027402886190cca22e4af6420580a6013401d833700220814973828105060f521f2d06f05f244ea102c38b04e2095c077820522290e2e026803b01de0cdc008838b2296096c883808b07ca1974364841d083e033c00b913d228e17146ab81610caa17722c2c28105f90f96077858521ea01341c5914b04b6441c045833704fa355c20e8417083e44f489f91470b8a17c410d860b04663984b0a9383103e1a6c42e84fb07c917c60268d5702c200ec0778337190e4e0ca57832b0252033c2eed071099603d22c2c04d01de0e2c8a5825b220e022c19b801105020a0c17e44e5811618a49c3874508810f5603d803b190e077c2c2438b81de450c026833704fa105c89f844d228224bc19d90f509ca09be32e95c100a6004417e81bd04dd0ceeaa8886b10ca1f9c4428e6105520aac246426f836a1fca102c07b00a657f4a629451067259f410b420196720e241c58b42809b03bc026826f202a578c2e782010c3e0cdc1dc8011040a403c20e841108323e34808944101960f5480b90150b9e11143269013089e37fc232890b20310816077804d04de4054af185cf0402187c19b83b900220cec7c680cb040a0f5632e86750bde161c21683551241081601780ef009a09bc19b827d07aa4014024822304090f5607795e30b9e080430f864d009a09bc19b83b900220a0414185e50b5e07bc499901d0436172494c433b81de578c2e7804d04de080430f83370772004420b901128820cec32e86750c1217bc28a86f30b0e4e6c140825106aa1b443299432867703bc026826f202a578c2e782010c3e0cdc326833b07aa401413e8e612c2a207c26d88692aa217c480943d581de578c2e782010c3e1934a2888ea83df0ee40f74269955a0e2c54e41ef8baa1c9c49c864c809b03bc8069143019207bc87a95e3066e09f40268faf0092088c39e96ed227a1fa420884450fb244fc4979534809b03bcaf182010c3e0cdc0f78515228643d4412827d082e44fc02685dd04d2398440f886907a914562e780110cba4bb433a891d2dad09a6155821b01de403406495e30b9e0cdc0f788250402187c3268b07125e4e1c224851483df03bc1348faf0dfa03bc8a1900d00520314af18201066e44fca20804b03de019c3f487f10fb2218442f83d50b3a165ca6b913d088a45044978e3c87ab44fc1ff83fd09b617c449741ef81de44fc02583d5201a00a406295e30402187c2e780110bca161c19b82830772086c155822b225a18f4383835508ea147488d91450be207bc06b9141125e020c24688850fb91bf60779143201a09a47d78029018a578c100833705060a042088415227a451c37e84631042122c224914889171604261848b2d9e0f9a37ec0ef082a451caf182010c3e173c00885e50b0e0cdc14183b927b6235c2d7864d0dfa24cc40e8939045e1a6c8a686df2259235e20a86750c1211d446b47078b9e1c1c33a93be84d308c420b817101de578c100861f0b9e00442f28587066e0a0c20f80ef201a450c0648337288244fc10095e3228e30e42f8892f153e0a9c15582688be3025cb56938708920572134cb0716022bbc26e82d3228903be136826904aa03bc8d7826b209a0cdc2f88825246e24d49168041083a111c9738fe724661144065891e926b462410e827d0b9a24d47f38049126f032c3184935882e261491845f18022022c140828305fa529c7f39237019617c4916804125ce111c228847b2466) (ReplayFast.packedGroup 6 0x24861ab9338861f186c384830f06d9247e01f813a923b19dc48dc7c30751244e2e485cd28e645fa312c36d0e4a1892456c0511159243e2f283d889171c241d0426d84da122a394c28304691c363cf87910e19180639287290c011c261da81cb03d61c22485c7a3038a13ca100c20104951f763ee905e8c4f15ec326424d8c4e0932484c72b17c123beb2c85a886c310b46a7424d86c20932475c475271d10de21b882091870ecc1e581c1068604ea3a5c00b2cb21d2a3abc42d0d6a168436c41c182b607022e0c7570b8122fea6e81b52d1a16ac1ec48b9aad209a2435c65d04fa00241dc88698c7e1f0c32287550fcf14bc0e542a79d4e0a9c1548af685571f9c155962a90af0e64273404d802a0132411d65d2275207e2868142855b0ab415382a915f90e961af9387074a060422f480b84fa00241dc81cb051e14bc2f482168fe7197413e800907721f2435181ca80d301a454e47f184ca085a156cbe5055a2ab23f3caa70562300a3eec26b22e91ef626884d523790f561ea915509a645621eac4d109aa45f2136c3d509a61344938826d22b10f5646183d525491e6e26887188ec71c6426a93ba8e8b142c588473d81d60092285cb9120f21c64171850a8c37186c384c7250b0d0136005804c8da71b0436985868e0f23bc67d46fd8d7e0c9c74e46f79d2a208cb5091788de716cc12846e583b2158236ac1d90f7a1dfc75046ab962e2c5456e851b15cd19965458af1117e2bea329c10127b516c62d8853d0a7e2c5a318d43106da189639485868be3078c1e545e795fe120458845dd818a00021a2c32706620d122edc5292a4917063b181ca8b5f0d7c0be83a48b0b064c672457d88ea1b6229bc47501d514be36a86d10b0d145613e80090772090c1af8595038d139e35982570a49136e37d81150a6d122e847946688c718940e543e78d661d7421686b4866f0d1435f86e511be20d4a588cef05622bca157d309055e0cda1eac4d509a649b21cac1dd0af90e2e6d8828a8713187c2c3437fa07e09ac89d434595b60ac4651433785622bda173c69b04e31a94b30426f838606f40f783f101d60caa134d51104ae40b212dc1cb06da0d5436c425784b6095c58a82b11a79096e35386a516620ac46af4257990a0ac469f424187720a342ab820586be024caa7420186be071a0f7c27d00120ee43b086430c9611d42c34189815e0e9a0bfc6f70e12072a0bacb7706fe33020b3c11d024e071a0aec5e9130d045e40e864c81df07f45728355062a15ec2c3404d802e1b22015c1bd036a0662013c04d066e0044015865d2b82009c97681b528ba045c0208453016219dc76c94490c12104420c878f01dd045e0138257004e0cdc137802a804f0cdc026802b004e114c020865d2b82004433b8ed908fe182420884190f1e1f3c077caed00f203bc8bb8271228d01e603c82ad05522f7c5f184fd17b501e67298175054e3712013c02b03de0cdc12082810c1217942fd804d0cba5704335815d01de0ee4b3b802700f23ebc8a5913d2286032c017935b10ae220c246848f08c60814497841527b64b3c8a381170b0245240c4817f038d01e6013833703de090414085e501de09c48b5815d1f6e032c8ab802f00560cdc32e86770f8611fcb3b86090bf6090402695c10772096c13482050456115c89c818902fe1262013c02b066e19740f786770f8611fcb3b82410c1217942fd804d2b8219ac0ae80ef029202c40b3802704023ebc8a5913d2286032c9ad8857110612342318205125e10548a3807909960a9c57842058c521104272852f05cd080610082a705520812173c629270e139453d8368848303bc49882408593145c36c41ef866e00ac32e815d009a03bc1dc80110bf6113422a847b03de3ebc8a091432292032c2f286751062235c23a892f11ba244c8a241ef809a00ac19b865d2b820ee400885e50cea20c41aa842d0a3e05240c18177121d00ae19b804d005607bc22380ef04fa0b2487a914122860cec208913e8593114c13e827121fe459496f833b0822457a0f7c02b03de095a14cc0cb0e79095e0ae80ef066e09f412b82711f5e44f487a80490446176c2ef4257a2ae3edc87f82230e7a032c8b541ef80560574077833704fa07bc7d7913d21ea450c06582230e7907be0268455066e00ac31680ef04ae0f5430f8d950d5606f40da828503de066416485f70b9e550c1a2907d14f60a62164cc87167e36fc1ca87c7181507be35580bd2c0a004432a8148834b08bc9df416781de41fc1389070813b022c1648148805702740ae804d01de0cdc0b381a504ae09c48b591151f6e4b9c065802b088e114423d916522f6104420c915f123645da015c15d013a03bc0d282711f6e0cdc1dc804d04ae4454140816725ce0b2483f802b22d6032c8ab825b03de0aac03c9177082a457c025863100ce165c3f487f10fb2217c1fe83e708ca13448b2844b22f5096e8b5846308f65104225841522f6122c8bb41ef8bca4b9c16480cb0116004458381ef22be11948b28629270e110422584e502a21cac9d281c706d2077c53d86032bf907be02f93db0d6224420d2c167013a057402680ef066e0ee40088faf2286452c065825b0cde441c14092e7059241c40f783ef088e1144589847b2292134c2638b07097645348a3892f034a45120f7c0ef02ba3ebc19b804d013a)) (q (ReplayFast.packedGroup 6 0x40209ac3cf08b103f601a86730cea173c14a802708aa03f4129827d07725704229956904aa04d4a03844d0c1207e420a841f03c63c5caeb83e7048206f405e8833262a0e2c9a6824506b20e642c382d304e60aa43a285b112623fd4149cff11fde0cec7e0427389c6142c55042558bc2179412a4135804e00d42e786750ce6094c30495c12ad203f414a813527f64d340de8337017a4c544358257861e0e8209ac027006a173c33a867304a6182407e8605083e5704ab482950c3e553c2c387090da20d2c2358337026a202c005829c84ab095c035425381fa009c01a84550ce619d42e79425124a0ecc30481e31d7e4cec56b812d08320f9c12586a5263e0f5412a87bd23690626095893c81fb00d4339802701fa094c320818884db17bc33985cf0e5a235c976425788d64d320fcc3b304ae575c99e81f90e964c52129c027006a03f422683b30ce619d42f781e3267609b412995690236124a136c417007601c408f847711dd094e0f181372992070c0848821081a3252125cac905520a4c56740fd806a19cc33a8295004e182454d83b92b8255a415881430bde03f401d80712cb2009441883550a6d03f62f786732b8255a4158814308a60ee42e78295026e10840da872d27f64bb42d988d7089a1bd201ac02701fa00d456a8c8707723afc55b824b203617b4129841f0a26105420c82731f32510429080cb155208ac111903d08b611842ab812d2a4a376c2948281210d094e013803501fa321c75f8ab70496406c2f6805103c62b541dc82530286071c047885704a1094e1259061006a03f46438ebf1812078c81e933b0dbe1f1c9f58524849700d407e8c871d7e2adc604805103c62b5401395c12ad2062427b841f0a26106415585210f7204d419086a50dce239c45b93c1167e064c9b083971f86567c1364135866e04d46cb828e83135704ab481e305620ce40a18137007605c4b29828a8287070c31e828e806b22b401a40698d3e094cb3d40358c0a03f454d865d0772009c0348143024200d480d84190bf619dc3e1818905020e942ab418981fa406c54d82950312009a01ac069028604c409080fd153619741dc80270bde092c3a580d50069092e07e8a9b0cba050c33b87c30bf601a40908295004e4d340c4c34b03120e8201ad6770cee1f0c1d483a102fa00d20a1c06901fa2a6c1dc8295004e092c80d90612d3201e414c828109460a9c48d814302f22442153c0fd263a2a6a14cc10d0bf6197497681b5017202f414c81370caa0d2c0c4839e8533105c03b829915d9092e03480fd153619741dc80272b8255a42f785fb049618f4153874b026e035401d96770cee59643e1803507410a9e32e81dd1239092e32e95c12ad20a54976934d104a06d40e18137083a355c2c2824a80d303f42488a9b0cba009c17e903d09ce107cb4c84150a1a3e64153867704e6510411587c3019601a41568aa315420efc35e8549293d17b6049960a89cf009c07e8a9b05fa40f424890610dbe1494b4c807929f24bdc5e644a3882e30e40b844919cba394a17ec65d052a5704ab482b1066e4bb42f282fd1b264e5448e4337883e1fba158c8f3007604ea14cc78f0ced09869fd934d017a4c5212bc1b50f9a0a542fc85ed0cba4fec976868f053a002c98a424bab8202bc22b871b0c52110425193ae81fb182c07e41f987720984235828a81fb03f428981f90c1203f4a21869b03ca01441258295004e095c117828f038602e405e87a90caa0ea4b3087c50d4a1644b65852484af07e430480fd28861a6c81e84d7068907e607e81e500a2092c14a80272b8255a428987a9038616541478075045e04ea0dcc45b08c21564a9240fd80a2092c1dc8609004e03f40dc860306860b9c1f385248373092c02880fd045e0a3c05c81c3036a009cab487a90832009c125805101fa08bc145833d03f20a3c41281c3036a02e4ab487a909ee18241a182af0d3608cc19083b904fa086c1b7860305ce143437383e711be23a40b99105106a2144065959b10a62b6c0dc94b083f30d6416685b32b3d06e60b98b91053244120c4c24506b214bc18f40fd81fa0cdc30494350f8e139a07ec07b066e50d43e381e3004e014412595c12ad20a5411a87ef275217943a48189004e014412595c12ad204ec3048337286a1f1c21882350bca1fbc14681e3026a4ea414a87490082180c12b86b3082a510407e83b910c613dc3c6878f0f5a0e5c12283590b0e1a5424880e703f206e415884e382e6032c88242b195262cac5888adf164e18d40798327215d07e658491048373092c30481f905622dbc37088e7116e225c55784e3037107e647e907502e62e44882804b120619bc0fc917e91fb2dbc54a88fd16250cde03d8337207a182434d824b046a081c1a2433780f61824013805104965704ab4869b178a0abc1b78235027607f410384f7068a1434b3086a50dce463c19b424b80f618248cd8343121a18248cd83b3004e078c11a901b1282250c08e824b050e0d7c4874943a7525a3c487494183c60ecc9989371121d2436304919b068618248cd8295004e078ca1a82350bca2434b2c8749010e55a43f7493d825a08d249dc1b7038a04d249ac90f0469239664b87612bfa0ecc472493381260942472c8e5192d22b675f88ac9263089c11190fc83ef07dc88049238b9e189a472c8e52741) (q (ReplayFast.packedGroup 6 0x16e614a872c8b6b0a5439345ab80221baa253c1dd094d0aa61c196b2806b00d41544585850222fa2bbd4d30e350cde14a85b48577003415d422184420cda194c6910651155e3dc88468a0f0a54418440b8a0e102a160c00d0581144608485108a8f00bc3bd453f8f6e1e1a29bc1511a1d14b636b8c388a530df45d0452583ba5aa21e9c61907a502ae00680aa8a4730fc5d782b31571148617a82f72161142e55c82b3187d0bf617e845a8a0b03f4a66424d849a116a273cbef17ea148c59d44e38f9e4f32075c68901d5136e1138ff2894712ec3cd9266893f3f441139132872733a41c98b70893316dc1e644918f5e127a235c47509e1110689682271f9910f607281c6881b0b5c8f0422184422b9219bc33715c9056600d81592ab51026ad990bd228e0b8c8e7423f847e37ba203c47511b90cfe19f937687cf4eec3b193d70e310f561988bb8877f0c8c5d343b1a3f6326489a43a58da6072a1bfc3b70f86009c33b42a985524d146254361870e18ba1aec3451f5a088c879431f876e19d432088310a5e0d5418f40eb8d0e03aa1a2c21d044e08947dd433f8f2e1b4a19dc333065e312219bc21d1c450ca61ae82cc861f221c44843039ffa089c8ba42fda70e5a8c9d742e792623f0410e8fb485a71dbc8a142b19fa6089c89a42af885a51fa156c7990ee50aa61c3838516b50a9e15382a918ea13ec63242a9855213e463442a798be0a9c62d42ab87620ea2132d5b118920ca4615421383fa084c5728264855313fc153c4fd18ad07ae2d585b30db207aa14ec54318d50a661b482430c290a4e203840909b509ce0df88c484c74064131911284bb09d412e902884e312a40a5426fa35a412c12f914884db0b3c87b409f84da0cfc04f8b9684db34ec697853f0a8e0cfc5c4426b8a3a44742c342698cba5662130c6a31051095e1da81c684ab00fc1e5405d80ba04342064253ada2535a126c4410a5a118204ac095022a1102125c91f0ce10916771935a8433165401280d90271084625985a282bb0c4c38440698126094412781550cba1b2201ac383071e0e445bd40278c7e19142d387e6801b009c01a800d00d2321c75f88e481fb592c46882f121bd01a603d800d006a173c013806901fa50d475f83430f221f1caa1828d017222e43f740fd80d20ee400680350b9e0a54013836f02ba0c84117834900a21a6c145838b051e17dcaa1843d0c36090c1ac81b5283e1d843b581ef05ce0abc5e281cb0d761b8c470882f042203f4076812d0606598413584ff20c503f60f7876b04de03f2108c4532ad203f20aec60b00d20574a49800d004e014434d828d01721fbcab48345204505763058295006a173c30f8027001a550c3b0806907721d541ab8587087a014434d81ef03960d5411a852f02ba0d14138837e82bb0a0401a80270b9e0034aa1876b087a0ee4229809d01fb142cb304069801a00d42e78027233601a41d9943503c63afc1a187c7046a250c4a0811d04d201e6249956880d3550ca25839923350036006807929a23c5c13085ef001a03f401a807929a219d475f83b30ce62b5c034842d205a1a94125406995ae003407e8035052a009c2dc936f00d240b2006c079076600d433985cf052a009c102861f001a05741e181430932023caa78b6d06b2209c2c382d3042204a407581f88423009c14a803500f200341d9815d040a0f0c24c808f16da209c33985cf0c3e161c169954f06b2050c07e8211025a106407582448423009c14a803500f200341d9815d040a0f0c24c808f16da209ca6886730b9e187c2c382d32a9e15dc37793470fe60e5c140969904fa03f43358421089e1114a5f821103820aa496492ad067e14144988292842300d42e7802700f20ecc0ae800d040a0f0c24c808f2a9e0e6414a8b6d104e534430f86730aee1bbc9a38421089e0a04b4c80fd20a61e2c3ee8aad154e152455041f783c6575a006c0350c3e009c1028079076619cc33a85cf052a505ca25968d159609340068015072e0e6410888270e2e14bc3778361043205741e181e9038e5344090811f15ae4f3437b910502e6032c4618c8503ed057603c80350cea4e0203cc0350ce619d42e78295004e24940ae86090c0a17bc129807927f64d340de81c3017a4c5443580ef06361e5cab342538ce6050c1a58125041e21ac25383a880f300d433a8925077219cc14a85cf0bde187c2c3842d06aa009c10286050c125a6412096dd16da1b0403c8253179a01b2129c9250c1217bcb6e815d077200d414a802702ce02f432a9552848314bca19415d924a00d433986750b9e0a5401386090bde05749fd934d037a02f498a886b04ae073e0e181b50fde107c09c415d8bde24941dc80fd006a19cc33a85cf052a009c102861f0b0e0d5423a81cf028603ac0fc815d08320904122c045065505764928027006a08140e78675077219cc14a85cf0bde187c2c3847506aa050c07581f90c1210b4302969901fa0574208880300f21bda0fcc3b900ee04bc195849882bb17bc30483b90ce619d42e78421008a0cac38d826d00be05740fc41cf806a19d449283b90ce60a542e785ef0c3e161c23a842d06aa009c10286090c0a1244b4c80fd06de441412284f7083e1fbc0b992ed0196364c0e39395039e0e7c1d4870910d61aec3328bcd1785091609d86f7082e200c03c41f98e12) (ReplayFast.packedGroup 6 0x1c9c29083e48a5f13e429745938b263be417682f122850d169df83448b273be43a4913285d30bbc17482f12185038607082ca897311dc23c87910b25101e25c84c52475100e201866308ed09ce2d68273080d211685e8845228d134e44384d30972436a487c2b916b9234632f88208983221c94684c121b9221e86f928f09764a52419cf9d02a620ca030c887257a01822d8c5b111a11b3e3679376921b4a4494984b9251524263ff847c92070ed41654481822a14e221bc0250ffe10da1d1c48115f10d8e1d183b506c515062a0819486c7071c1b181ca91fb322c58e48f38b2e583c3f44001ade200022c9c1b50b2523be3778cc291d3088c10e8fb08903120457b48e1844e326246ec74d0eb22482318cad3191213fc64d42f58c620bd416e909a91af0cac14448d196222cac2a18b20910f00444438524918b41540628ff48a3f147c70f4547800e151a461c6210d6920ce9c98f9d0b5a20ca45fc32b051922e69bb87a309e108fe1d983b5047d0b7e16f9076847f2d94570823e890312042438aee912f121466d489186ea1a7c58447ff81761ffa011c79100451dc62408a8c8e6b59d41a546938e6a38a2348c69319a91a3e2d3877087ab332c35c86912899033680680c72285028e06680a30d1e133c1ea468f81461a3c935487583ba21d2278c10d09e20e963c783a4819b3dc4066926f09624a721d2c7970f3e0e92443c19b029e195243ac19d271254ea36fcc9923a91a4e36f8cdc85c31a4c43a82e11e6521d68f582dd22f11a4e92191cf05ca451a29ac645152612145c043d58972498a17cc6931cd10b4e169853522da0be483b433b86760f52405c655272918de40586368a5314a45d745398df614e219fc605067d21ae1d983b915351f763ee8331064632aa3eecc9f064e339a383c0152a9d08b611696c48da3031497945e18f7257e43dc86e087ab0f545d5452f99660c8c67844a38e0e0c8c1988cb686c314bca15433f846a07dc1a2809d09ee0cfc3168649001a2eac5dc8a991776075c1b0433f846a07dc2f08bcd068a0cfc81e877b15310cfe251823503ee0cfc01f80f70fba2a6a251c23503ee1fbc25145e1a8561b442f0850711b51f362ca93948d53023c3544789801e4f3a3c3c4610f9a116a100c7890f0d02beb468200815b02bc056859490af0474423c4930291210648483cf1e3920c60558676905f17f498c48298b6e19da241cb55150e120c5a644ad8f920a5430a84ac904f003454c480ba5fe0fa23f9c48317591fc664896c088d7465c2c386ef08d5129623a84a48f974b243e58b1b09f62ca225ed243245612f491d47e7844a08ac7d847dd8cba15da3e6c4330ad51ec624187b109fe13e468a47cb89fe13e458f47bda3ee326489947b19a16120c27e8d0284cb0994b04409d813a4f843d6d6992bf91e962f482288e8b1d148e143cb80860f2a3cdc0430ce10cfe0a4801b2555027604e833f1d7e57f219fc605013b0cfc04e879b08821c769fd8a9a813b027419fc79b2bf9027619f813b0882099c04e800d0e39099e0f9803f011639942ca82668e3b2ed45dc8bb1153213f4829433f8276110438e81b703ba149c3d285fb0bde07cc30f86750ce6161c23a833e8f4b0434a0588db09e64ddc20885da8f3711040f19331027a4cec08487910fa24c5414796168f0f2ee41938ba6888306d49f942fd80ba108204ec3450bca364c09e81dd013a005c00580fb027502763c3809d05331814afe409d813a1e1cafe409d868a508c98a85e51b2604f40ee81b526e207c409d87870bf6197414682fd013a010c1bf96770f360a640068c3b0676110217ec65d0bca07c433a85b901de1b44a19409da6e20d142f28d93027a06d409d94230cba0a3404e85fb262a07740f887872cee0bf43cdc37f07511e26199832518551e1e0f1813d02124cc498a83448e5b0ac4396822b05610d7623e80bf28450d161ae83451f4d1dee9bd88408edf0d5c2c347638ba64efa3a5c5e51acd044e089938c8c1b174430646538ca659023a4c2f723e11d1690a82e5226517fe2ff82598df21bb412c842d03fd17a6342874f03fd13be97b92cf09da13bc2f48fb88e5b08947d9472790ea44b21c9c65f08ed021604283928ccb16cc3324631a39a0b8c85c453585ee3ef21bac3750a6a2cac2428d228a6b12042438b0a8a3f13242599228887b147c3d84439880610e20c5c483187906060c58181038d0a7e006829e82ab055431841878df614d20bec18702fa071a1bacb2f1ab6120c693429f801225e414f89ba81c3038421e417586ea05d4ae14719abfa128e9768a9a87cf0f9c38c84d309451c6e3e587c50d651c5e390835684af17542bd874d0c990396658868901ca038412b82cc8da7175436946f7801a1bda36bc6d722cd1bde1128c98861f47dc899830f19311bd63b38e988dd70264a3f4621ad7210b2231c62108c51b8e9308c9922d91b7e17082f722411b661e687f08daf326492d46c18d822ae2369c6c30c9909aea04826a8d933c84a2046c198b6121c62e46958f3e1e6434a865e8bb7116c2ed8460813316b404c468f896e4a6a332c5a50c9919165c18a9509062e6a069caa917d22aa43c480d28c6b197c23e462f98b62ae42418c4c8c37043c4a0409da9ba027230cc2950f4918563e488288be70edc2f9422d8a8608b22c1c00d0b05))))) (q (q (q (ReplayFast.packedGroup 6 0x122e16582cd00361bca1e9c3d3101911ae44f93f887b3003464c42ad8f220ab2128c13b03ca1e6a127c69d278657ea0f9c1f30b2a0944127832b0af10f0e2c387172b3d030e2b4819c809f013c06143a38f8a158c325868e871f15a43ba437b8f1e393a1bcc45308a21dd21bbc4532b45095e5b9825686b7134c260433790f2311a194c37b070a30ba18fc6ff0dd507360bc81cc86274fac0ff86f90c410c4625187dd09fe14ba17cc4af098a4a3a17ac8e9178d0b9e0ff874f04510b7e16f854b0a922d6a09fc913027d0b7e63b854f16a90b4e1bc8915166509c63ab81ca84d707f4572968f27520f6212dc32f064a308201bc5a1006d095e59a8b7484471e54a4441eb86460cc465c417390220dda0aac5310eaa58ba0a5c7970f1a095a0a0c5cb1781048617a912105be450a03cc7b30b15009e0068c1c8047009c03d80270692009c1a18079004654443ac874d0baa1ad43418130804701e40118121028237fc9e6966b03ca19943c78559278a53220a0c0270242180c2fb802326a2108403c8dff2a8600748cd41218a26008a04fc0ab1a96466a011c079004e0a540a0814b084217dc30185a7013e008c3b0876b0242598409884e901450486013833d0282008c3b5809f0296180c2fb807902421dac3b082950b4e0552011c09f052a0504013814b0c0617dc2d3822f00f2086c19e864302e61bbc9bb82f903d6008c48e919a83d71d7c09841738bce057600682a68297050403c8027013e052c3b087550ed60cf4286812d0bee05560559661233604c41f383b90af9052e04f8079025a1054006919b28821914169414180f2009c117860306861994aa18337233502be0578ac2826302ac8cd83b90395048600680ab2cc2466c15380a30772037c25488eb0ec20b82057c00d0c6631e204fc343004d02161d19643090e225a03cc609004d01a6481884280bb0034b5b4027804e1814afe8347004d01161d983b9124d009e022802711ca5144afe4045992e009e3398045052a1acc3b38026808b192402240278bde009ca28834a808b011402e811f025e01e414a834b0c8e17bc3398313063d017603c805d008a0ecc1e1811f00e201dc19c8171010a5964226864100d25b5c2d484171edd021602e804500f20ce403b8071023e0f0c3e883b302520a54320864700d20e9c3eb855f082e09ac33984a5029600346118c5f18c2146c61840698c8e190419c87d107660a54034932706b60d6419484f10bde19cc12d40698252191c320807700e2047c3e883b3052a17bc33985070c2e11d4042892900d21cf2042c36d02aa581c0124079808a04a414a909d025e047c038807706960edc48c804500ba04a484e834b00ee01c409796990b561904323843d061a14b41388085001a0a9c422405d8266011614a85cf0bde19d4339809f084202bc090804502160c7a022c2950bde19d4339809f084202bc09085cf2d320d2c1d981e3008a046c2358079001a0a9c3c59053153101160f183b30ce60a54a169373026e19f4083805d1c921134022843682430c4428e893a815f027c21086730bde173c14a909d0696042c18f86730cea17bc2e7851d02ba194a04fc6730bde173c14a8131024224f4189809f063e0d2a04fc2950bde04c449e8313025a0484286841509ee19cc33a969907660ce404f8bd10c2600341c78173220a089c11180cb20d21aaa04fc6730cea17bc2e7862d052a0e9c30b81eb0e12161c3458355013e1b14b0688ff07ce003462f862f169e316c46a8c60813f0e9c0f5836f0cd602bc420825b0ad605040de960707ce4d9462a809b09ce0b9c04f800d25950c4e33986750b9e1f9c19c831309151f9e3398217271a1d2c00a87e72a9d24f609681210ce617bc2e7909d06960c7c186843c927717ac96796410ca60ce41d493470af111ae032846a8317062c622423b95662afc55a8ac504762b0a28ec5cf03fa0c4449d8ae50b0e11ac20a851c927707f4572861f0af60c4c3a54931801a588462e438f97522eec5d3851b17710de61c78379166d1f9e10b800b002e02f428a88be86c30dd434e837281df03bc1b0449f8fce127a391c0710e451a8e7fb80c520b101ae38f86a300d523163a488c481df03bc12049258cfe108247fc4490a7215aa2fcc4ff09f62e4a130c5f904c1009e1db80268f93043c4924155804205521c8c391187502fe05f947c8c470e5ca2d4585837a1612142c62305091ebe0fa88fe871307cc1c447318f5e1cc218fc295063d096e1da825a8eaf1e3c3ab42618f920982013c7c3004d249649d894281df07d40774741807e1d0236bc4ff1f7d17c61d985f08bcf003436b882523350dceabe83730bcd10162028436906720cc2d29392923f312c5d18c7a8daf191436b477185d21ae495c4405880a2422322ce2f2cda2afc2428c5084df1164207847684c7003460f8ac5054a31ea12ec25d04c609ba29ac6450a6a121c32287710a692476147838b037a41f217cc2f90c3e29ea1b9c48706e5246eb3e86650b7124561bd8ba88d631ac40cd439187060de41c88cc49223116430e880c910f00345a282a516ad1d2606580c91f2d1c9e5a58b570cc70ae4543452181560e2c8cd43e5904a5a3423c42ed81560a2c8cd42eb957e31cc15c8c44850b0a14b46425d84ba09ba174c3e505d20bac48a907085d70bb4175908087cb) (ReplayFast.packedGroup 6 0x1a84afe41598a2e013c08381c302060774791811f02e226843868159072e0e6c124829104da1b1c13b424980ee145c0278103023e05641cb870d0386077414a85950a2a0924130919a82b3047c14a80ad1d99040e02781dd0a2e1c0409c813b1e4605c40e185d102a20ed414a80e5278e1b0c64685370d6e189412c841703860a5430280770b2a145404b83e52d7102462218324809f013c1a480f901ee046c2bc832b068e2a6a027c0f901ee145c0a883b503ba0a54173801506ca051c027810f1a41013e1da815106ca0e3402781dd0a2e03dc07c82e7010e4af431182950ffe024400a814706064e2c20e81591342040c300831282b30ed414a815921ee16b42d985a50d121a3438684ad022e117a1b2c51708d50c0e0ee83b502a2145c07b80f905ce013c045808f04861f941ca84e685cf0a5413f8670809f03e407b851702a20a540c8830306ca0b9c1b492c50e1a13b4202804e89db063c0c880f901ee05441da81dd052a0cac12185410ce1013e0c88365031e05441da81dd009e1504273c9350139013e220808f009d0b9e1da879913421c94173436582a20f541b2430381f203dc28b815103ba348496087e50656043a142c477050a11e213bc295015618548cd42739fb20b947e341d583aa153427e8560843f1824032c6750ce6173c14a86050bde0034324821f00ca008c20e84111872113c22284530a0e5be4139830280cb087c2f786750ce6173c14a8064843f19242f786750ce60a5410f809d02e21904283807103ee1c6454d81bd039e051cb6b83a904ed087e324800d0bde181410f86750ce6173c14a80232d3210742088641089e1114229850704e611d41d28303854e414c2d883031531019603280ee874b0e942764427a62a1c1c3a5421f8c1221aa07ac00d044e2f02024c0490a5a4762024c0f5230a139c7e580492256087c01691e3084e475429780670fd21fac3ec88152aa2477c222844723de4c5c81a452f89ce14bc7e5452d81ea46142738fcb009244ac10f91e3082247542e6893689cf109c20e91d4898300340658bc0884f03d48c2912b043a0f6207ac0f5206a109c2738fca884f109c20e91d5001a14c2213c231082e17946c9810f04fa10748ea805301ea40d40f8912b1d8e08948e584c1025e47bcb23885525ba57348d08281038e476403b91e328820454213952523bd03d600681f122563b1c2968fcb083a014c01d91d5083e17348f58531044a472c094892d2146009426580cf01ea05846ab4531993244aa296c00d2256089c29691d9009614c48f784530dbd14c68958227001a171c5e0852f8196478a296d12b044e003420886de8a3b0034470450b89ba012c5e088f300cd049e093885689e303dc3c444e98ff24c4a273d12b001a089c36f84e723de03148958227001a17743f687f7114611148ef44e7818a44ac113800d005a171cb2688190ff202940038bc089a7171431b44c1883a008a254d4410c8912963e387c32bf9120e006850a88e7106401144379752076438a90a1175d108e2e886ff056a4fc21f7c1cb02da51e40cf43cd81064b84a349456864b11dc4108413081e50b20a6c0f702990ad63ad874f085a1dba109c3b7025a084c19f42a9ab3e17b40cb42a18ffe059a10acdd728d218ea0a3c119094d04463e185d10e9a18fc33989390edd02ee0a393fc816f2d3c05b8b5501762d3c05b8b550cc620145a54105820a044410a8b4f054202dc5aa93e10e4d0a865ad8b4f05420d241a18b59006a0ea434f8e1685432d5c05b8b5516664f5405b8b550fa60ad45a54215969e02dca5d8b5482232d3c05b969916a904160658a8681775a645ab40b7950e15fc05b80bb090e2d5a05bca8703b215fc10a84ff09f22d645a88105021a04441f98b4d016e0a845ad82df10fa19443028b568543143c36580ab12921f0435783cd03964c9c5a383b3076a2d2c5a482a9073e0afc7524239917621444dc4215842a2d5c15082391e2e2d2a11cc2391e322cca150cb4704722ccc543832505662d2c75f8b59155e22cc47181e6847308545ab94d11696142445988e30f7e2a1c1508b450c0e2d64a688b4b04722d1c61686bb06621ba210ac66b0e4e1cdc50d821516b22a1c0ec935d117621443358b5b07de2d1c4dc8b4b084610c459f4423950e19ac44343ef96b608545ac8a8703b21bf210acebf084502ee5aa80ab1292085424183f1017651dc21b878907dd09c6359875104e1108e3318b4a81772d5405d8423042a2d5c2438a8688d7182c04e44238886111c20c8b4f150e121c5ab860516b213fc064905e81772d544108477150e02ec2438b57080208545a883f1081e104c5a780b109f23e5210acb550906196c4a48423169e085429d853d05be2d4c34c8472842b145c5ac850d16a21af45aa87b909ee2a1c0ec963f1166238c27b94770c1217bc20a841f0dd21b141908215067d108e32d8a8703b21294302860916b212a420b95c708ee108c219843516a6196c54381d91292181430485ef0bf62d642c384a900ee105c48487ab08fa1b145a8968d09fa50c4b1f8b4908d622ba254c7b908420274200832116a213f45e544a58cb6252429d858107de001479c81491aae04eca1685ef0046329472485fb259610d42c387c3085a23da1f7c53b0cb62524252843308b22a5c20183ef0df512965a9853d169d)) (q (ReplayFast.packedGroup 6 0x2af44828ab280c310741b28295045e1c042e98411297601843b387692bc251e40cf845d06ee2afc1ec905286ef406c03f887e80c3003405b8569258601821b2c37707de1d3c3ad883106c9062e0c58ab486ef19241bb43ef8e020fbc3ae88310dd50fbe38082ad0dd60f963e182ae87b30c2c15343d381560a348cd42e3a42a48340ab9208852f208c14b811f05c6012214bc2e5052d0f2e05b81d303a22ad21e4c5490dc90116022892a85cf011417343c3808a1aa2138c04504e10ee602283ee856b011415a43b7808a0f4a1dac045084504460228110874b01141d243b3808a0f0a1cac0451185073602281cc872301141e54255808a09521c6c0451269038602280e086ff01144344377808a23721b2c04512410abe02282ae86c701142ff4181808a06020bec04502f90d76022846286af011436c4219808a08621aac0450b81059e022816682ff01140bf4347808a24e2197c0451039045e02281168583011433e416d808a05b215dc0450af50ac6022856c81cf011407342a1808a124a142c04508e90a0e022842c84ff01144314269808a0e32129c04506a90916022827e8453011411441e9808a07a206cc04501b1072e02281ca838f01140e34213808a0a0c32c41af8c0a084c27581ae84273afc14a8213009e17cc1d44213852a17cc1d041afabfa587c8cd417b85662b120b8c04501ee03e40bd82a0829701140ee8906820b011409d80750431004e085801281ff153407f40c7801a0ac41d840b1808a0d5a053d3af04260f3a052c43911a1020e02285cf0df21bb42fa857b0e3e189a040c8752ad501fea2083cf0509014e32d944106b900ee01d90b32172020c8608053216e1844838841d035e3e7a029c03b2166111c01d90b32002014c20e8f9e80a741c404190c12c9a020c860907104f2171c40c87f92172031c989800701e900ee0528f9f0076105c85a403b87e602947cf8105021e09f404190c10b8a0f8c6f390b928820034337803b200200cc04094d70192134c846885510be0914a4782530b3a176c3ec87fb105611a4003807f08c242ec05382bb07fe14ec26f87bf09ba4bd201dc105014a3e7c11885e502e2043c02980110076107c0a582c104d218141bf95c101620dac83886b3122d02c6085801301610b060528f9f217204141188171277e0d041e49673214a034c1978084829704140528f9f0ba241c448b836b05d10416841907100720b0440c885d01064d6c86040a58a3a41c2041d0b90156041400684550892113c80090b7216600cc0648083014a1fec42f8347008a535c2e4811f0eca052c1149510868f041422a90012172113c85980330192112485b8083001a02943fa88830cd6087c246841508ca42d2082c347217e42e40828f9f082642d4055800d08a6111480090b708ee03243a14105801a032c2298445033a041455c85450a96153c55e8abf19062b121a3d0b30046429437b9070810300340404345805a142a089c5e502250c9625785a286271ffc23c4303881e0d9a16fc0cb15810a7644d850285231c2c10f41578096055a002c0050e8102ee2a280ba847f368411f42218c1208820a6c107029909de01f80b10306001439d406183ba0182136c21b0689098600886b0849b0014423423f8f4a4db2119d00b193240da112c01103ba1ac20fbc04325b1019645681f729a20192050c603014101962398064844702dc16f8c610a9a316a110c41900c908760068522842720942f59440825f0dcc1ba85490a8616c468c84851aa1047e08f90cf210200341098c98823f0874109811f1f4a1044869804b21be032c840802d0982019c2cb87e90fb204ba10ec2130822434c86f811f1f4a420402588b5098104be1fe8465025d084e08f8fa5044e42020abc0830052031c0ab9600840b11cc10f412f888a436208fd081001a047c20e90cf082e510408796271931047e109841d219e173401c90df1c26105c869811f21b211941f4885510b21f6443088c92aa253c48459091021e1794140800d0dee364c858836b025e10f40e38205168243b208fc41d219e0f64112821d2162422c097811f06d6043c0b887e30b7e10f401190cf0072173486f83e910b223241ec821d21160034876866f28e218dc31c90910c1e1cbc14087e50b5e0932109c41d219e08cc37b90b084071734a6b41c985ae01220e2c1bd036a065a0e0d4cb0fad06fe81d8165215106de213838a82af21843ec804b08ca055c1fe4127800a049a0c7c71100f6561433f409b96ee243c5454005800a080c0c7809b07b210ba0c7c4e102520882002c1bf07720ecc41d94ef025a182c0df8005038a1e743d381c90f2a06dc3d183b30e0a063c223882106ee08fc1b18efd11223bb20c7c79508a653ec002879d031e06343b683b507660e4434941bf8f4e1e540df821f0ced06fe57281fd083e04b419f4005800a06fc1dc83b30c0a20ea002c213037e098420b890b044608840028795036e1c140e04261837e35e4111c3b7258a2b940fe87a307661cd2109c1bf0f3a1e541dc841f0dfe084c37541bf95ca07f487783b7258a1c040df84f129ea1acc111825988a6008a0dfce65037e0ecc0c682aa84931cfc14e8c768207040c9bc41958f4e1e443cf867312450566acf89330329013e0ee8517009e056409c87a9068e0a620acc605009e145c0ac813b068e) (q (ReplayFast.packedGroup 6 0x4caa019d5230d1255ac040839b009e1aca010c09101520f6c2e280550042011c1ee803300624d6c65d8855075e222406b83f706e2034206bc3dd012202a41ed85c519760ebc06b80310042011c02a81f5258a1a2436686f906ba1be40ff85e901621c7a06bc03101ae0fdc344947e81af0154018936d07020b741ef40d18e8e0eaa054c03100aa53cc2b98163075615c40718031004201546e883f701ae125c445889b01520e042b786db01a214041a7416380420154054801100621d942ea80470d0e537c738852b0525038e010805501520e040188dd107ee0244258834f29e60346018870305aa0fd2054c0310eca011c34b8783035a069c3be85730ade0dbc37a936d0322143cb398d4d17265a146954055812200c42b8857300aa0f6c05480d107021d9c37a83df075631fc42a8889092a19e46d140d18152109404883dd0ae215bc0b483ff0aa502a602a83db084a024401884b707561a1ca868425012212dc1d584c3069e008402380310d0e53ac1b383dd070205a41ef809107ba15d42b985cd04ea331c0548855000e5c2a02ac09107c6506a010c3dd012200cc2b8856f00aa0f6c010842509a210e41f64021806203441d583dd012201541ed85c50d0e00cc2e8802109960d3c37f8e710e5e1d3c3ad8769016200441c0858702c609ec10a83cd07c218a41d740218062174406883ab07ba024402a83db0b8a1a1c2ba8571085a0ebc25595130042038c25084350cbe1bbc2c383b50bc613ca02ac03101a20eac343809107ba15cc2b78165089254541d786db0dfe01541a788730996195a0b2c3dd012200cc2b8856f084a13440b2855311525482068c3dd012212fc068888d0fc221c4453885b26ea0f6c2b8856f00aa0ebc224970108490a4e333822881230a741ee8467008e0c0c048842502ca00c42ec85750ae215cc2b783f1077a2e044b38b97172610cc149859e877b109401885d90aea15ccb7494bb1ce20eac25d8b7d08162e12048c0470aea15bc1de8091170203cc6834091888600c42ec8091080211dc74182950d0e197a048c443017e100c1f880310bb215c42b9856f1a86295424086870cbe02421dec0310ae215cc2ac83bd081634a4b4083ab096a144c1a743bd8aea15c45bf80f31a090c0e0b0804707ae0d3c1f58425083610fc1de88a50fb207ec18143bd806215c42b785550aa61cbc25d83bc87d700c4221855f0ad2103c47d85650aea15c42b9856f1a323a0c6a143d7808e00c41eb84252e120eac2b488fa87af0f5c20e843e87af13dc29d80630a490a761ee83d70822119a067c5730ade07dc06783ab111612bc14e43d786ce0f5c23340cf808615c42b981f72ad603ec1d583f7019e5bca1ebc0430ae2106420e834f087e07ec43388650fc222a44388055075e110c21283d702c207dcab583ab07ee12bc24d43d7806215c42b785530aaa12bc39783bd91f60eaa1b8c68101ae0ef21a2c8711cb10656046808b07ad01f62ba85730ade140c44c889d0fb2216c21e403186e20654018846709921354213403180620f74228807c832b01f401883dd032a0bde2288466832b01f41b8819507b6170c01883dd07be00e41f5885510c2396422583ae80fb0dc40ca83db084a0bdc1a2846700fa0ffe454885b07fd0d1601883dd084a0bdc0ca83db06e2111c24483ae85ef0dc426784c508e6119a018c371032a0f6c018842507be0bdc1a78739085e119c1a2830285ef11a41d584c500fa22a446582f711da0b941c083e10f420fda1a2c739085e119c2ba857308320d3c262807d114a10743ec96f7087d00c61b8819507b611a41d583df0062119c1a28423075d0d162e18575068a10b2018c44300620eba211c2e5084500c62ba8e0d10ee1fec23483ab006209e417d8e7b08c6011a234c46908ce11d41d785510886109223ac46908ce15d470688730fc25c44259847388320d3a234c0332e19118e0b081f6868b170c13c88c6832b0dc41a2846308ce17241ee8033197638c41d783ab0c3a1124212842f0e5e173c4068195052a17bc33a82850b0d118e20c834506e215cc2b783dd069e111422783af084a0154262970510e50f5e74583d71e05117e2ba857310de21843ed8855087b55ec1fd443990b605946b8442f8ae215bc24e84cf2c5110b602a886d2a09109e1ef8047069e04b417883f48847362c1fb434586e20d14226845508a60f841d78467084a0f5c267886110aa0ffe63f83de87df11341d74345801a50942ba8571089a11ec6278d9508aa5032119c00d0da107ee2ba85732ded05060068d9a81eb40f43bd82330822106407a9133226a3eb4898900b227219bc0258029165a2c4c03384ff0fda221424740f581ea3f5c7e98fd11f1e2304337963d165903d607a9221240e012c1a281412436578491340f5805a171c07a81fb000e012c40c920309d240e2119c23307de0ffc64c887b23fd0ffe89791390b8a151c2ef43f3809613021f7cfcf19323eb21ecc00b002a1c8a03ac29500ea01bc0a54383a8421aca029c41500a6107c19f4377801a304a1b2c385070602da030c41d29761044030800d0e021a5c190836520a62ae456186e711c62afc459855686cb1c041ec878f0f3e0aba030c00d00c2174c1b285f7083a0a542d3870126f21044a5d80b70ad24f1c14a95e128f2067c1d295bf07b2414c55c8ac31576) (ReplayFast.packedGroup 6 0xcc404240758c1651fa017c68900561e24167875d0ea207d401780750d5a126203ac02f0d1217ec35a402f805600bc3c48689059e0e643ae875100ea0c54098407587320d6417640338d120b3c2ec81af0d6900be01586890f120b4200ac00b002a005c173400984fa0024327402b805600cc046402b80ea096401785d50056040c9e3402b80ea00bc3b3876500664d846ca808300560342041c07503ba00bc019817701ee020c08c811d0139020e14a82a10c92091418f824a80eb077401787670eca00cc9b092bd03364e240a7954f01a100ce0418295005e00cc3b287590e9a1d9c2ea92c3257a021c3cf868303ba01d41dc953f0d69021e01780330e9a1d6405581ca810700bc0198295010e18140414087805e00cc3b3876503ba021c2ea8759052a024419e810b2926038c15080f701f209dc32487ff0729024601780330ece1d94043938b052a033c0708091041202b4071d3a7274a00ac03a40ad815a129a070c0cf03ba00bc01987670eca01ec9d381770719033e12c80328187046c2534091ac924d240e184a70055021e01780330baa1d6414a8d950c3e4f1c34483b28007000c398407d800625ba037c003117901063ae8751039500ce0558033005e1d443ae807c806715a401981dd052a0ab4a35806f02ee024402082670fca09a4146838c808305dc07c80f703ba021c1958655048a0102048c03300de03e407b936100420cac493406f8ad20ab401781dd26c2066401593a502a201d49d3834928f205641468926806700cc2b4819d005e039c1a4816302661d7419e80ab103e09c2019c56903ba00bc14a80f701f200cc1a49479006e01bc15681cd06561ffc304866880df03dc07c8033023600bc1a4947900d64d8445f80e3055d01ae0ee83c303e500ce07c8569005e00cc9e381dd00de1d743a8806b203601f49c282ff02321ca2035c06f005e1d443ae806b0f3e01f2035c06f02f200bc3a8875d01f215a401981dd052a4d84a1981cb00f6086c1c685d10cba1984035808080df03e42b4802f0066077410d829526c251ac112800d2866005403786710dfe17443048081a2b603d203ec229055d0106106838c805f00bc9b0919b0c1201f2017c07d0c1202442b4808100fa0a54061959d005e033c145402f80fa02042b4809101861dd49c3964501c2010403d802e808301f404085690122030c3ba938701c2039c0ee82a9048e01049b083e72cc1010614a804100f61f32070c18d08b902460ee8569052a05449c5839b048602440cc94b30ca9030e06180ab01c1039e0ee81972b7606f403a93a881c3020403e82950716033e1468209038602e403d880a8187030c0ee8569010201f414a93612842187c6ca80cf292e17b40cb826901c21d543b0827f02ce02c439485cf065e039c006915a81cf1dec3e5806c818707742b4808100fa042ca498c2d12e20f0c9dc954f01231c84ab640818ad2039c061839b0102052c048959d03ba065c0de828d270e1172073c0e726c2466a0b1d5bb03ba04dc0cb81bd00e90206048814b01861dacadd87550ec2039c1cd93610a42466c0ee8197010206f41e940e78c92039c061807d052a574c1aa882e8187052c04880c2829702449b094210296058c1cd819302ca05a499b800d23360304322835b2cc105a60b2814b01224d84a10800d23360304322910482cb058c14a80ad02f9058e12c838e829719243e1807d052a20bc2fe952c81cf15a49dc409181220e3c0c2856900fa4d8407b80f9039a0cac14a882f2335038e3e1919a8123008c071844f0c92190c22980e701220774a4b40e7a6c20f4a071c02326c2192402180f70656466a06bc33b035e096c1df8baa81a31c74afe40cf811e553a054c043004502460c281cc811b4d84046408187360f0c140954f03021db203ed3612bfa02ac54d807d07360a54040808dabfa12944184089957e0acc5da408186fe06da03ec38f26c2016632495fc808f042c0a54031a44a44dc17291c6805f07749ca87ef021a039a012c321001a2afc2a58025156a0e14a0140258642003475f86d71585008608d81250009001e2e882830b0d000e003834f082a000a003c3df004a008426580068043119c01280210ae615bc2288425098e140c44c8453088e21841ed8e59075d00960238021004a060c017801b25560082017c021036a06cc13b4025804a000c27b8021052a00bc018817705821952018c0250062119c067842480630bdc010402f804200c4043808d01121f9413f92c52a1e00bc22881951e1e0204756402f8ae215cc2b785330b1e350a001c00306cd009601780470042037c012807d03064aaa012c021052a037c01f8003010e009402c836680fb008403e81bb000901f6018868704fe4e4a017c3df007200bc1d540078ae615bc003402f8ae615bc25885030ae215cc44c889d1112216c2cd8494800f540c63f4003800600bc048802108ce0d3c1ed85c501520ebc2258425098601f2001c02f012200842ba85710ae611542268467069e10941d784c3000616642cb8429111e0fe2001c5750ae215cc001845f07f6001c21540a98aea15cc2e28e59000621841fd88552cc900be20f809108ce10fc01781fb10ca1f644388855004215d42b883e90b32171421483ef07b5024620e8021087e07ec229844710ca0f6c1a283ae81034b6c1b84055acfe)))) (q (q (ReplayFast.packedGroup 6 0x3400f8a9900be2ed488188b12682016438a8bbb005602dc0598bae80b3016403583ad00a6003400f8a9900be2ed488188af107e19ac24381d918121edcb0b806f0cda19442f0853f175a0b6c1a9871080b301ac029800d003e2a6402f8bb5220622bc41f866b090e585c055877f035601640a280b7005614a45dd406b869a007c00682d306fa01aa02cc01f001a014c3358c090d7e2e9c3bf86bb1532017c5da91031166238c45781d9000e01640158bbb0d3e0df427a807c80b30d3445781d905a60ce403e401f80be003402982b7157e19ac6049617053e001c055833303c60244562869f011202dc05386e711ce237c45b8835003e2ac419c820f02160164253968e803f078c00686bf0a362acc5e88397127e05441e382bd29660c2406181a3033214ec00f40a7801a014c15b805f157e19ac60484ff126102260068053056e19ac604833300be022455f4091801a014c15b866b18120ccc02f8abf005602dc044c6d7126101ae0158bba80bf20140034053801a002c0038065176d002e009805f000e014c005962b078a4f52005c00d0016004c0038ebf00a62b0463c8333073231ec1b786d518b9017e0038ebf001a002c0098c7900a60ccc1cb80b7073231ec9f08c732c62564a029c0071d7e0034005801318f2014c614832d0156017c63d806b127e02dc9f380892c2e1e349678369037a0a3a044c00d26c631cc9f3878f2b260c2c27e8c6680d70af4006801300be31ec0038ebf18f2014c614832d26c631cc9f393270f1e1a7c5d28c670fbe4bacac8405f801616240034053800e0ce4a62400b8026001c006800b016e00ac75f8c79186e31ec029851b067230a2029c00d186e002c05b802b18f6001c75f8c790a3630a434f8333052a02acb0b8ac1041e014c02c93eb256101660a380d280a7001c0ef83c727c206340689617000e3afc00681010c8a127c17a93bf0bca381c2e8910480270194003400b800e01940038ebf001a585c604801318e6040402c8053001501660038ebf06663022029c00d2c61004e0b0800726c6504c1d3400b800e078c0068ac103a23afc6048c730c8a1ee42c588b311c6002c99d84a52b2631ea005c0071d7e3024006833903ce30a2003d5fd001a001c14c800b106212943e78053031602240ed801315322b145618335043a13fc1274053801a57f400588310f9e2a6c8b082992882105423d87110bf6029c20b809d094a040436482c50156050c15380c10af20ea404882e08027003415987f2801757f400980230cea002a009c2212bf9002e02c95fd0156087c27b92d1000e0a54006864100a617bc20f8507067e0a1412987ad0316035c00980b701de364c0a693150e96002c0354013801a0224af88bbb001a047c0bd4007abfa2a6c009800705223b62003c05f09ee004c19095fd001a001c41884a50f9e03840908c4918962ad462281d901fd048627b800d056605ec0448ac303b603fe127848281c3003402f801306421434098405f81562a6c0098143064257f414a800d043e20c425287cf01c2017c5d58bbb176a03fc05b81230186083c1a5405f81c2004c17a95fd043e236c0558a9b028604cc279805f058e13bc41884a5052a048406194f907521a42090c12307520482099c0e101d657f410f88310f9e0572075c4db22cd0386afe821f10621f3c252967711b602ac54d801302860c8414a800d082e04a4279813102660dac882812101c20e8487b835f01d607e2099c21f11b613cc41887cf001a0a9c60a413197562a645dc8bb51762075c5444013abfa2a6c055800d000e3b64098804d083a004c1329315061d004e09895fd0bf6001c54d8ed911b620c425280ab009a107c14a943300260ea4ac18592826357f400388310f9e129454d8ed9001a027424f84f717562ee45dd8bb504721422003d5fd0c0a0a54003411fabe20222003c6750c8e1904055800d040a17bc283800704a60904132874480a7087c102805282330ff42328445241504468de906504be45f2081c065001a1f1ca1a962281fb0034062890081cf00342b340e1a7e217443e181111051034e10d80d183c64cec3e38ebf0d66039c75f94c500ca4f8406980d101c20d64006871101c7191428240d181a6039c07e80e30d92034207ec1e326761e4402680e7059a0b2c2d685b30036085c84a40e783c64cec3e3810b027253b406980e701fa040406840d380ca585a068c06527c2034c06840e9823e012416c829681cf078c99d878f28563afc03280e901ce03f60f1933b0f1e50cc3c882c3050e01dc45f40e780ca3afc0f1933b0f1e50aca1980e9021604e49f0933701a2040420d80e681d350a42d093be81cf2c241b98333181d038e0f1933b0f223afc9f08065039e0a5c20b833301fa11f458440e1852e003410040d183c64cec3e38ebf0d661412067c82703c64cec3e394c506de3afc9f08397001a2ed45dd8437177102b60eb823c81230f94359408d8b9257d2019c90f054500be3b38033005e383a043c435072500ce3448033059a17640fa85f30d6900ce01986890bb207d42db875d0ced00ce3448769006603741cc83590bb200bc3ae8751005607d404380410d6a0ee40cf86f1297618ac21a901b016e1914046889301ad02360df9212810f1a2447c8769006603a4974801b0bb200bc0fa865f2b721da422e40839612) (ReplayFast.packedGroup 6 0x272027d03f05c63f62023c29507b10056003807b000a5a5430580f701f2077414a802b0d6600541a1881326764cfc9b882e703220e5c3c882cb071a22fc1238097014220cc1bd401581ee03e4033832b00d20034002807b03ba04f49b8801501f2182c14a90ef008e013a034c0f701f20cac0ee82950186046c11783012691019e305802b00f60014b4a860901ee59fc3ea86b300a223f464d8ad3191218c403487fd03220b82002c60b00f61824b3f84f7023a143420a80fd005603fc00288fd19362b4c6448ad10d4e152423684d90d7a1b8404294fe800b00ac08e80f701f259fc0ee82950ffe05c40b380050602054c006806681ff00ac20c8609102606440c6891108c103f614a8511094d011e023915a80cb16940324029805208ca072c02d0281002e10d800a81c7055429940a98ba20ad200fc01f05d1020616d82f320d901c60f885ad042e01962d986890481018e56183271561015603893708047022c566401180221994071800d0c5a598436986a700c60c8402a80b7006a008c094854f03da1e247f48ab5018a413a031d19b000e003c95c877101ba0cac04f4055801e048402a81e10aca09641304023802259f4332919b000e003c195809f0c3216d435c802325710046003919b00c6081c00840638156003c2bb80dd12390046321864b001a00ac1e580b72336001c055800f01da004407d956b2cc2036c48e907d03fa082c19481170b0e456c34d834701fe0e8c083403f8946121c01ec1eb0cf5003e031812d0156003c00386092336018c117828f036a04343c9800f000e1824b3080650d361a94031822f007a010c01f86b3015204fc07c803507523fa4827914d01fa462a032c10100c70194031803d000e08d4304800f001a466cb308107040e182c34d84ff22b6012a032c063000e00f43048235001e466c1038007007a1824007821b001a00fc30580890c060202031c51300c6001c304800f2cc2182c352869a80c713dc01e8007046a1824007800d2336041c10380e50c16105434d94410d7e19142f080f90795003e007803f008600f400680070686078c0328ebf01f2510ca1a87c710260e9c07086b300c6086c37187870c89018e332880d2b0a18749c78f1d00c502be00680ae814f029c3a2406388b2116c03a856a8063018c0184123831a4caa090c00702330d0c086c007021a0d2434d410d8232043407140e5801a03945584119820e0c8408c838710a6076c42788b707a2598208fd1610c890466083800d156a07641908007067a3084b1a9660821b0c84003800d005602dc05886092cc2041c30586d70d35041e00682ea82030d2400340ff8a9613fcb1f93d3266a22cc0d48c211072528a077c5850555039661082b91851038e006891e81c357aca5640d788ee0c4c06e869481a712146a440d1883a11aa017c689005e1ada067c1f50d124b149bc85f30d6d01be015806e818f042caf4407180e201dc407406f8046175c1029543076e0d0c11782ec80cf01bc462806681630d0c00340758c921d7c3a980b10ed600443b2806d274202ac32180a104a64ae2036c60b000d018e19080a71eed012e0258fd300c610748fd406387c60034003821b0761012e031804b00c6031a033c23b1571012e9088fd3082248140259135005a1cb406583f300ce165c2e387e924421f6408c404f809e18f46cb81bb036608c4085838d021a182410d81c30c06182c03a829725720034055811d051a01b4ac480f501a202245618abf09fa2aea03acd97009e18f40dd81b30462042c1c681c30c16180c304821b00ea1acc06780f501560d1a067c02b04aa507c09d8415001a033a027c63d1b2e08c406b810b020e0b3c2d282cb038606cc07281bb071a182410d802b009e246c07a80d304ce06341ea40d79b2e08c431e810b020e0b3c2d282cb038606cc072932703760e34304821b0c16034c9558391023a03d43f8891b0b125982069c1bb0366042c1c68609114204ec20a800d2882038a068c0d12562031481782e5201503461398fac819f12a40b940c9883a106404e40c182f206140e340b383620aaa053c2f103910226b7d844f0046087c6ff9673192e022403d8440811337fc2e7821f2bda193430e88212df6113c0118c9703ca0224048c07b26e10226b3e81c700f60bf2013c00d0c89009603e8007001a008c2278223004e0d0c01240278046003411180b7000e114c1a18023089e466c1488026804b008c229800d004a2ae402e88c4804b008c222847b001a02dc316832100ba231455a8ac5004a07b4322869d05222b0a02ec07b000d009e0068321004e01745df808909fe024406487490836417a048d6ab15690226006802700ba2efc01284ff118a106c948407d8046113cb7d406f849223d462d406b85f24a34259929480bf18041584059801a19bc16f40138c12004a029c50d0591007e1ac8296800f001c75f80530cd6003402f8c09003e2ed402c84ff175d016600f8007001a01645d4806b003e003454c805f176a0764029866b1812121c37e8ba70d3e01bc0038339298a033c1b7829b016d01be006801f00b22ea4029866b00be2ed454c848703b23024003877f00de16245dd8e9d11aa0c8406780b680df1e143c0877f001a007c02c8ba900a62a6402f8bb5220622cc47188af0cd63024003800300d716245dd405980a6)) (q (ReplayFast.packedGroup 6 0x127c17a841901d641dc010916d005a13341a586050031014620e80028083000c020841d044e127c7d08021008b0bec7fb4041843641dc20e849f05ea00849c6916d005b0c349ac40038082001c8a7806124be171c02291b300a208bc8fb82311fd6019440b88c9001a1824026863b0e5e466c9f0961b0006497439c854d24c202dc46986b2800701440038609233601148d98041229e08bc8fb82311fd6019440c87f9005a003400181612706375c0c99050800700340038609009a0144020822f23364f84b0d914f00c2497c2e391f704623fac0328817119201148d9863b0cda02ac78380b728a622cc45788e303c6531430d8ebf0f9208fc27b80af24c21b740014061800e01048a7822f23ee03c4030404580a2001c020822f0c1201ac2e7954300ea0112035c051079e01042f28007046208bc304845b0116115c8cd8dd303c609aa028c041000e08bc8fb914f04623fac0328051249600b410d8e8480cb039417885c724c203c492f4051808202ac02881b5051a078c0038207045e47dc8a7800d22b6084c030c2f124c101460208007041208c411781f100a2105403080ab051a11ec04b8219001e04ea030c041000e08c4117958527b501460208007040e08241178585031d010600380ab0c12453c028882505160a3c0da81c3017a023c02080250042048493081b901d20bec8634041a29e47dc17790c7001e010416b91d280a3001c87780070c120d0c8cd404784da03d2022d425026900fe0f28bcd15c60c44304803f23c20b6c949404181ba1ebc1e188d68067087c369402380e60a2a010c70100a21c0435980210e0203e2010c5d10e020a5400280230eee51e445c8033002a4cac0948421124a0094230845708e20082019c0050e02008c359801500d60182011c5d10e02004c0d2800500660114359802b00820a24011806080831c042e88005008e1ad434186b3068659ac9bc80130081011e38080130dd50106028863100821022022d6fb002601140f1810c808b009422b96fb0066004c00280470232004c14a8701000a174404c8ab7016a029403b8095008900ce3808013000a06d40e187a90dd5009e061839c800b00cc07b8415004e571c20c80f100ca1184002814880cb1bfc35985d1052a03dc20a802700ca16cc02880a88067105401386ff0066073c028847c806753b428980f70c12105401394410dfe0c841a1802b19362b4c01986d71911019604380a0804f009c07b86ff14361aca013c6ff01660e0c03f841901ee1824078821b052a1bfc2e88027013646dc3de806522b502ce03f80f701e2182437f85d10166009c07b85d10dfe03c403f80b30136106435a868901fa4db495b40fd88c21e24955817281671ad4359871b0d0a1a242b1941f01661dca04dc609021901fe37f86b300fe1bfc3ad809a81f31d6c157407f9bfa106407b841501e2115c230807f09c903de009831e81e719bc026407d81e2001a037c0152729006675f8018804b01bc0128649000e01f408c40d389f6034a063c01503ed02fe2898088816302fc0e0405581620154449800680ab078c99d87d110121994b3e878d0f1e0f1c14a8015074e0154063836d0c3e2032063c6b9018e037418e93310fca01ec03b85ba81e3182430595110eb2026e05582ae8067026c0198b5e81db003c05640e9802a0522069c7cb0f62034c68840c38bf22e7427c8b948177147c25e406580ca378a056c0dd002a03ea052c0a50c69013602680c318e6135c003404d800e01341a480ad01da1c840618c7301764d8c6238c790f76508405b81d3009a0c841b2831901d2213c62e855b100e4abc63640ed98f2030c63980ad284202dc05d9363188e074c0268321185205d461b8dcd109a212415f8839107e0c1c1a881fd046e0bb205dc0c318e6001c05d9443188d02ee1b780c318e602b4a1080b70f8a013419080ab0776074c1cf8721039603a429d855b18ba31b4079816f10024d0444f884b078237343bc8c7901761b2c63340e98156030c63980ad0f8a072c35d9421016e074c026832101d231e42c68c5d09ee1a9411e40e9815605fc6b540ad81da03a402680c318e65ba463d8c47070e0c846148c790d7e1a7c28d967f03ca30dc56083cb016e0ea405694db09ee212c2c888d922d203c463640ed8186201463940e9809a14ec63d8321018631cc003967f06920d0c1e5833718f2311c34f84910e26314a026cc29018631cc9f08c470646030c63993e123362b040748c5d01f201342b180c318e603a49f08ac12336317407c93ab009b03b405b80c318e64f8462380ab052a31ec19b854f107a213c40380f702de05ac63680c50ab21cac7ea94bf0876013438740f9818631cc450800681ef02dc63d8c470f6a074c2de8c3681d3030cb3f8c72818701b462e80e9000e03dc19080c32bcd03de63c80f701f2311c62e80e9000e01ec0f19435158256143e381d918ce31ec35e949e81f30eec8cd40f798f2317407c833101ed03e60748ac103b223c445988e309fe001c62384311852001ca1a87c7060a31ea07bc0c318ba03a62a5854901d202da061c0c301ee319c27c8c5c81874cd406195f281ef15fc1dd919b023e500c1b2838701d300ac63d40c3a66a00ac1b240a78e8a029cb094081852e03a41788080810b1114055847680d7049408d824c80d301ac48640678c12) (q (ReplayFast.packedGroup 6 0x2bc00284f7286a1e3ca6280ab002e000c085831b01da0042001d3e12c360dbc001800d00321b9c913959311ce19bc05b88b7105a0e5c88180790e662ac40d08ab2803300340318327054a3032009c019001253140098359000a020200cc00900260a1ca62835f000e078c095816703120a041c6401380122024a628013002b00541d34013800e02ac0048011000a006a008d4350f1e5254237810f1d2d002600386090156466c00883d3013e0a3c0048209000a004c00c801b8916020200cc011000e18241e98009233602ac14782090026001404f800d0052456c00f4013801e00540b3809301b60064010815e8023001c304919b037a070c05e80b900ba11043f7806f000a003c3d782352572081c0774009800e18241e9919b01560a3c118813b04ce027c006806d0012180c8ad804680130224001c009002600340268007000613dc31685170a1a01ec2e7801b15862afc55d87b70d7a0074b3e86650c9a2b1434e80111ab208b455e4011800e003431680b7002241cc0ea401d801a001c01580b70a96286c0068ac3119e2ad200dc00700f6000c28b800900260034026801b2336041c34d8487003a00ac05b854b0bee00ac01280ab00220d1c03a86a525290046009919b004a173c1c485b9037a1fbc00780112ad60aaa00ec0250b9e145c009967d0cca1934aa187d50576524c029401b8026003400380030a2e002440994350f8e544407080130b9e550c332967d06de003402684f70c5a006c13183c92c35006e003802500f6173c286800d002616e400e944103861fbc322806f024e1a8a004c013001a0134003800309ee59843608ab918b63afc15281d918be0ddc2188c2302061bf463040038026000c02a96608007001c012802d00360f8c0048003112500b60038025002601540088892803701742e7807d000e00944498091088200542fb802d01461dac224801b0ad500b602a80ab0026466c0f7891a80530a5402f4027852a0412010c295101d006e14a853880330a5408a400b9f5e3f7c00c8fdb0072009c7f3801b1f9a00847f4800b1fca023442c88c901cd002e0148fdf004e3f9c7c8802d10be206c98b8fe70cde002a016c0191fb6080c7c8402980323f6c7ef80271fce006c7e680211fd2112c7ee803905f600ec2c184c9025a3f8a013c0251f9a006e00c86f71fb500667ef801900123f9a00cc0191f223f7c13c801b000a008403380f28033114c7f3800d1fbe19bc2e38fdf08a2111c7f28fdd261e233445580271fd200847e6801905de00ea013c2fb007610640638fe3080e3f842c085192e1d006e7f4841d05f60b9401d803d1f9100667d785d305ae0bc47e480cf1fd1005e131869f015d00062088001229211448a1841d1f5e40342219141125e00a2000d1430832451c20e8faf0002033400b914d0042019c02c40178a7618b434b84c50e721dd458b40018832451c8a18581082210747d78447125e005c8a68021225a08ac0658000802f111c29d8697098a1ce41bc8d3b09723432004c013001252ec2eb80250c86106406484110c16021400b804b01060094404401786e62c2414a88ef01a5002600b80bf0011005e229844f0bae57b42228025002e09bc23b88210826110200bc0bf08a6113c2eb9543106e57b41b983750c8a14d400b854f2a2205b4019825c8013175caf683f108a6113c22282950da6005c3228405016203740044017888a175c41b844f002e507422995432bda006441081c5008602b4004401986e60dd409786a70221005e229844f08221114012822101921074042837306ea14d410d860b0a9e2c241b090651ffe49f40ab92888013002420c8017083a113c0128031014e4ae406380430442175c044841101a20a5404e844501ae086c0718b0908a60dcc09786a50c86012402783a505ae034c8bc40178832009407880408013009404080f1000a0102001c003003200b4004805b00ae03049954009801210648b380170042035444a40178012106402591670ba6005c017840c802f106417892928013002427b80c70822200a004c015008603ec06d801b00121b6c27b81f1002e07a4134825102b9005e2e980090db613dc20e8441045e0694271815a8013002411780068013107401f800900860054ab581f1014e13dc02185d9005e4db435986b5006e031c44086830d9e50cc00a844126e2009c2f881870622484c9d895488013005c2ec802f03e2179430586ed06c6044c004855d024601c200bc4f700861c344d0860b008a005c02d8057018203ea022c357262a1e3c00a956b286500fe20e84f7007d00ce3b38032807f00942f2821f007e03c4235860c807f031c227802500d20274006860b18bd00b60168002807b010c056402d805a011420c803f2cd6182414a8015018e174c021860b083a55ac208844126e217dc6c383170be2061c02887dd062200f457192910572095a028d1870096483c90991c3064a480a01fc015018e1064021860b083a55ac07d841126da11046c3831701b217c401f91870096483c90a91c30422480a022c02d0191010620e809c805b001c20c801506860ea46ff809a80330064001821b005a010400a804506824cac98a404580261d8a020c003083a0bd2016c41d093d0066020800300a2127c17a8025004200b400c8227008a3e82016c21b08fe3afc3b140198436) (ReplayFast.packedGroup 3 0x70c12001c001822f0006001c1a1810d0a26001c001834306921a6c8cd80ab051e070c086805d2cc21a94145967f03ca04dc2938793001e03ec06f8025000e086c006803507521acc00580bb2492413c062887b0001000e00380090006001430d90ee800b001400880070012531400188090156070c1478231002a04ea008c0030012078ca6280ab000e00140e18109051a090c28a800f004d00160018009000e078ca744003800e0024a1a878d1012531405580130006008c1468231037a070c3f7806f001e0e9cab5836c8007001c30480091012098c006804d1d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35733 : (runProg 6 (evenMask 217) (s35733,get4 s35733 0) p35733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z6890,(R u1 Z3 1)⟩,⟨Z925,(R Z4486 u106 106),Z7651,Z925⟩,⟨(R u100 Z1796 100),Z5306,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2688 116),Z6148,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3689,(R Z7052 u82 82),(R u1 Z200 1)⟩,⟨Z1167,Z4728,Z7803,Z1167⟩,⟨Z2038,(R Z5457 u106 106),Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z529 15),Z3883,(R Z7187 u82 82),(R u15 Z529 15)⟩,⟨(R u26 Z1311 26),(R Z4877 u72 72),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2263 u36 36),Z5751,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u116 Z3112 116),Z6536,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z707,Z4208,Z7296,Z707⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨Z2465,Z5988,Z2465,Z2465⟩,⟨(R u63 Z3238 63),Z6684,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z6930,(R u65 Z31 65)⟩,⟨(R u24 Z975 24),Z4540,Z7680,(R u24 Z975 24)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5341 u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6184 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3735,Z7105,Z261⟩,⟨(R u24 Z1190 24),(R (R Z4777 u72 72) u106 106),Z7845,(R u24 Z1190 24)⟩,⟨Z2122,Z5604,Z2122,Z2122⟩,⟨Z2979,Z6402,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z601 76),(R Z4002 u72 72),(R (R Z7220 u82 82) u104 104),(R u76 Z601 76)⟩,⟨Z1394,(R Z4894 u72 72),Z1394,Z1394⟩,⟨Z2315,Z5833,Z2315,Z2315⟩,⟨(R u127 Z3154 127),Z6566,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4264 u86 86),Z7422,(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5190,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z6741 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z6982,(R u65 Z68 65)⟩,⟨Z1048,(R Z4652 u106 106),Z7725,Z1048⟩,⟨Z1923,(R Z5367 u86 86),Z1923,Z1923⟩,⟨(R u102 Z2782 102),(R (R Z6208 u82 82) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,Z7126,(R u79 Z346 79)⟩,⟨(R u26 Z1238 26),(R (R Z4796 u72 72) u86 86),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2146,Z5660,Z2146,Z2146⟩,⟨(R u63 Z3031 63),Z6436,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,(R Z4044 u72 72),(R Z7240 u82 82),Z618⟩,⟨(R u76 Z1430 76),Z5071,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,(R Z5852 u106 106),Z2352,Z2352⟩,⟨Z3198,Z6608,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R Z4308 u86 86),Z7567,(R u79 Z750 79)⟩,⟨Z1629,(R Z5215 u106 106),Z1629,Z1629⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6775,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z7029,Z139⟩,⟨Z1083,Z4692,(R Z7753 u104 104),Z1083⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5402 u86 86) u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7158,(R u65 Z446 65)⟩,⟨(R u26 Z1295 26),(R Z4835 u72 72),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2210,(R Z5733 u106 106),Z2210,Z2210⟩,⟨(R Z3092 u52 52),Z6492,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z671,Z4168,(R Z7264 u82 82),Z671⟩,⟨Z1482,Z5100,Z1482,Z1482⟩,⟨Z2384,Z5883,Z2384,Z2384⟩,⟨Z3218,(R Z6647 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z788 79),Z4362,(R Z7613 u104 104),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5265,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6120,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3324,Z6833,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z6904 u82 82),(R u1 Z18 1)⟩,⟨Z949,Z4494,Z7659,Z949⟩,⟨(R u100 Z1800 100),Z5310,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6155,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7063,(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z4753 u72 72),Z7814,(R Z1176 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5462,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6310,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3915,(R Z7192 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1364,(R Z4881 u72 72),Z1364,Z1364⟩,⟨(R u76 Z2275 76),(R Z5820 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3116,(R Z6543 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z712,(R Z4228 u106 106),Z7351,Z712⟩,⟨Z1514,(R Z5174 u106 106),Z1514,Z1514⟩,⟨Z2478,(R Z6003 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3242 63),Z6700,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,Z6942,(R u1 Z36 1)⟩,⟨Z984,Z4552,Z7691,Z984⟩,⟨(R Z1892 u38 38),(R Z5349 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6190 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3746,(R Z7111 u104 104),(R Z272 u38 38)⟩,⟨(R u24 Z1194 24),(R Z4781 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2133 u106 106),(R Z5634 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6408,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z605 76),(R Z4018 u72 72),(R Z7225 u82 82),(R u76 Z605 76)⟩,⟨Z1399,(R Z4899 u72 72),Z1399,Z1399⟩,⟨Z2326,(R Z5838 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6576 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4272 u86 86),Z7436,(R u15 Z731 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5196 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z6040,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),(R Z6749 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z6987,(R u1 Z91 1)⟩,⟨Z1069,(R Z4660 u106 106),Z7732,Z1069⟩,⟨(R u102 Z1958 102),(R Z5371 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),(R Z6215 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z369 24),Z3813,Z7131,(R u24 Z369 24)⟩,⟨Z1280,(R Z4801 u72 72),Z1280,Z1280⟩,⟨Z2150,(R Z5689 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3049 127),Z6448,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4126 u86 86),(R Z7244 u82 82),(R u15 Z632 15)⟩,⟨(R u76 Z1440 76),(R Z5076 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2360,Z5857,Z2360,Z2360⟩,⟨Z3202,Z6615,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),Z4320,Z7576,(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),Z5220,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2549 49),Z6088,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),Z6807,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3649,(R Z7037 u82 82),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1087 24),Z4700,Z7759,(R u24 Z1087 24)⟩,⟨Z1984,(R Z5406 u86 86),Z1984,Z1984⟩,⟨Z2855,Z6254,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3864,Z7166,(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),(R Z4845 u72 72),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2229,(R Z5737 u106 106),Z2229,Z2229⟩,⟨(R Z3096 u52 52),Z6500,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z691,Z4176,(R (R Z7274 u82 82) u104 104),Z691⟩,⟨Z1496,Z5134,Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z5956,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,Z6654,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4422,Z7623,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5289,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6126,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z6838,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z6908 u82 82),(R u65 Z22 65)⟩,⟨Z964,Z4504,(R Z7668 u104 104),Z964⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5316 u86 86),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2706 49),Z6164,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z7081,(R u65 Z233 65)⟩,⟨Z1181,(R Z4763 u72 72),(R Z7823 u104 104),Z1181⟩,⟨Z2083,(R Z5491 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6323 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3982 u72 72),(R Z7197 u82 82),(R u79 Z551 79)⟩,⟨Z1375,(R (R Z4885 u72 72) u106 106),Z1375,Z1375⟩,⟨(R u100 Z2285 100),Z5824,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3125 63),Z6548,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z716,Z4238,Z7361,Z716⟩,⟨(R u26 Z1518 26),Z5178,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2503,Z6012,Z2503,Z2503⟩,⟨(R u127 Z3250 127),Z6720,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z6960,(R u1 Z41 1)⟩,⟨(R u116 Z1006 116),Z4634,Z7703,(R u116 Z1006 116)⟩,⟨Z1897,(R (R Z5356 u86 86) u106 106),Z1897,Z1897⟩,⟨Z2762,(R Z6195 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3759,Z7117,(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1198 24),(R (R Z4786 u72 72) u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2138,Z5640,Z2138,Z2138⟩,⟨(R Z3013 u90 90),Z6416,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4026 u72 72),(R Z7229 u82 82),(R u76 Z610 76)⟩,⟨(R u26 Z1407 26),(R Z4903 u72 72),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2342,(R Z5844 u106 106),Z2342,Z2342⟩,⟨Z3182,Z6587,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),(R Z4292 u86 86),Z7443,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5202 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6059,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z6994 u104 104),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z4674,Z7740,(R Z1074 u86 86)⟩,⟨(R u102 Z1968 102),(R Z5393 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),(R Z6226 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7139,(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z4807 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,Z5696,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6464,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R Z7251 u82 82),(R u79 Z647 79)⟩,⟨Z1468,(R Z5082 u86 86),Z1468,Z1468⟩,⟨(R Z2369 u38 38),Z5863,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,Z6628,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z760 15),Z4328,Z7587,(R u15 Z760 15)⟩,⟨Z1659,Z5245,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6102 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨(R u127 Z3299 127),(R Z6822 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3665,(R Z7042 u82 82),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1091 24),Z4712,Z7768,(R u24 Z1091 24)⟩,⟨Z2016,(R Z5411 u86 86),Z2016,Z2016⟩,⟨(R Z2880 u52 52),(R Z6266 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u26 Z476 26),Z3874,(R Z7175 u82 82),(R u26 Z476 26)⟩,⟨(R u26 Z1303 26),(R (R Z4852 u72 72) u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2238,Z5741,Z2238,Z2238⟩,⟨Z3101,(R Z6508 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z695,Z4183,(R Z7279 u82 82),Z695⟩,⟨(R u26 Z1501 26),(R Z5141 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,Z6660,Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4448,(R Z7636 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5295 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u116 Z2680 116),Z6131,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3359,Z6859,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R Z6913 u82 82),(R u65 Z27 65)⟩,⟨Z969,Z4524,Z7674,Z969⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5323 u86 86),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u113 Z2727 113),(R Z6172 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3725,Z7098,Z244⟩,⟨(R u24 Z1186 24),(R (R Z4768 u72 72) u86 86),Z7835,(R u24 Z1186 24)⟩,⟨Z2107,Z5503,Z2107,Z2107⟩,⟨(R u26 Z2969 26),Z6336,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u76 Z593 76),(R Z3990 u72 72),(R Z7215 u82 82),(R u76 Z593 76)⟩,⟨Z1389,(R Z4889 u72 72),Z1389,Z1389⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z720,Z4252,Z7391,Z720⟩,⟨Z1530,Z5186,Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6024,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6729,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6973,(R u1 Z45 1)⟩,⟨Z1025,Z4644,(R Z7717 u104 104),Z1025⟩,⟨(R u102 Z1905 102),(R Z5361 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),(R Z6202 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R Z7121 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z4792 u72 72) u86 86) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,Z5650,Z2142,Z2142⟩,⟨(R (R Z3017 u90 90) u106 106),Z6428,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4034 u72 72),(R Z7236 u82 82),(R u76 Z614 76)⟩,⟨(R u76 Z1426 76),Z5062,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R Z5848 u106 106),Z2347,Z2347⟩,⟨Z3194,Z6599,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),(R Z4300 u86 86),Z7481,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5206 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6763 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7021 u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z1079 24),Z4682,(R Z7748 u104 104),(R u24 Z1079 24)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5398 u86 86) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6231 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7151,(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),(R Z4812 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2159,Z5727,Z2159,Z2159⟩,⟨Z3068,Z6476,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4160,(R Z7256 u82 82),(R u79 Z658 79)⟩,⟨Z1478,(R Z5086 u86 86),Z1478,Z1478⟩,⟨(R u102 Z2376 102),Z5869,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3214,(R Z6635 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z767 15),Z4348,Z7604,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5261 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6108,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z6828,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3680,(R Z7047 u82 82),(R u100 Z183 100)⟩,⟨Z1095,Z4720,Z7786,Z1095⟩,⟨(R Z2025 u104 104),(R Z5415 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6280,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z496 76),Z3879,(R (R Z7181 u82 82) u104 104),(R u76 Z496 76)⟩,⟨(R u26 Z1307 26),(R Z4856 u72 72),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2243,Z5747,Z2243,Z2243⟩,⟨(R u116 Z3108 116),Z6520,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z703,(R Z4190 u86 86),(R Z7286 u82 82),Z703⟩,⟨(R u26 Z1505 26),Z5146,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z6672,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z882 26),Z4464,Z7646,(R u26 Z882 26)⟩,⟨(R Z1786 u36 36),Z5299,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2684 116),(R Z6143 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3378,Z6870,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z6900,(R u1 Z4 1)⟩,⟨Z926,(R Z4488 u106 106),(R Z7653 u104 104),Z926⟩,⟨(R u100 Z1797 100),Z5307,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6150,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3690,Z7057,(R u1 Z201 1)⟩,⟨Z1168,Z4732,Z7804,Z1168⟩,⟨Z2039,Z5458,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6298,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3885,(R Z7189 u82 82),(R u15 Z530 15)⟩,⟨(R u26 Z1314 26),(R Z4878 u72 72),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5817 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3113,Z6539,Z3113,Z3113⟩⟩,⟨⟨Z708,Z4210,Z7321,Z708⟩,⟨(R u26 Z1511 26),Z5169,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2475,Z5992,Z2475,Z2475⟩,⟨(R u63 Z3239 63),Z6686,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z6934,(R u65 Z32 65)⟩,⟨(R u24 Z976 24),Z4542,Z7681,(R u24 Z976 24)⟩,⟨Z1871,(R (R Z5345 u86 86) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6186 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3739,Z7106,(R Z269 u38 38)⟩,⟨(R u24 Z1191 24),(R Z4778 u72 72),Z7848,(R u24 Z1191 24)⟩,⟨Z2128,Z5605,Z2128,Z2128⟩,⟨(R u26 Z2980 26),Z6404,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4004 u72 72),(R Z7221 u82 82),(R u76 Z602 76)⟩,⟨(R u26 Z1395 26),(R Z4896 u72 72),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2317,Z5834,Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6567,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4266 u86 86),Z7429,(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),Z5191,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),(R Z6034 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z6742,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z6983,(R u65 Z70 65)⟩,⟨Z1063,(R Z4654 u106 106),Z7726,Z1063⟩,⟨(R u102 Z1955 102),(R Z5368 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),(R Z6210 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z349 u72 72),Z3774,Z7127,(R Z349 u72 72)⟩,⟨Z1273,(R (R Z4797 u72 72) u86 86),Z1273,Z1273⟩,⟨Z2147,Z5661,Z2147,Z2147⟩,⟨(R u63 Z3036 63),Z6442,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4046 u72 72),(R (R Z7241 u82 82) u104 104),(R u15 Z619 15)⟩,⟨(R u76 Z1437 76),Z5072,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨Z3199,Z6610,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R Z4310 u86 86),(R Z7571 u104 104),(R u79 Z751 79)⟩,⟨Z1644,Z5216,Z1644,Z1644⟩,⟨(R u49 Z2546 49),Z6082,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z6778,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7030,Z141⟩,⟨Z1084,Z4694,Z7754,Z1084⟩,⟨Z1977,(R Z5403 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6248,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7159,(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),(R Z4836 u72 72),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2212,(R Z5734 u106 106),Z2212,Z2212⟩,⟨(R Z3093 u52 52),Z6494,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z688,Z4170,(R Z7267 u82 82),Z688⟩,⟨Z1483,Z5125,Z1483,Z1483⟩,⟨(R u102 Z2388 102),(R Z5886 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3219,(R Z6648 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4364,(R Z7617 u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6122,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3325,Z6834,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z6905 u82 82),(R u65 Z19 65)⟩,⟨Z950,Z4496,Z7662,Z950⟩,⟨Z1808,Z5311,Z1808,Z1808⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6156,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3699,Z7067,(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z4757 u72 72),(R Z7818 u104 104),(R Z1177 u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5463,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6311,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z3946 u106 106),(R Z7194 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1366,(R Z4882 u72 72),Z1366,Z1366⟩,⟨(R u100 Z2276 100),(R Z5821 u106 106),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u116 Z3117 116),(R Z6544 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z713,Z4230,Z7352,Z713⟩,⟨Z1515,(R Z5175 u106 106),Z1515,Z1515⟩,⟨Z2479,Z6007,Z2479,Z2479⟩,⟨(R u63 Z3247 63),Z6712,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,Z6944,(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R Z4624 u106 106),Z7692,(R u24 Z987 24)⟩,⟨(R Z1893 u38 38),(R Z5350 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2750,(R Z6191 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z273 u38 38),Z3747,Z7112,(R Z273 u38 38)⟩,⟨(R u24 Z1195 24),(R Z4782 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2134 u106 106),(R Z5636 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z606 76),(R Z4020 u72 72),(R Z7226 u82 82),(R u76 Z606 76)⟩,⟨Z1401,(R Z4900 u72 72),Z1401,Z1401⟩,⟨Z2327,(R Z5839 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6580,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4284 u86 86),(R Z7437 u104 104),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5197 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6044,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z6751 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z6988,(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R Z4664 u106 106),(R Z7734 u104 104),(R Z1070 u86 86)⟩,⟨(R u102 Z1959 102),(R Z5372 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2796 102),(R Z6216 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3814,Z7132,(R u24 Z372 24)⟩,⟨(R Z1282 u90 90),(R Z4802 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,(R Z5691 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3050 127),Z6452,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4128 u86 86),(R Z7246 u82 82),(R u15 Z634 15)⟩,⟨(R Z1442 u90 90),(R Z5077 u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2361,Z5858,Z2361,Z2361⟩,⟨Z3203,Z6616,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),Z4322,Z7577,(R u79 Z755 79)⟩,⟨Z1655,Z5221,Z1655,Z1655⟩,⟨(R u49 Z2550 49),Z6096,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),Z6817,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3651,(R Z7038 u82 82),(R (R Z166 u12 12) u36 36)⟩,⟨(R u24 Z1088 24),Z4704,Z7762,(R u24 Z1088 24)⟩,⟨Z1989,(R Z5408 u86 86),Z1989,Z1989⟩,⟨Z2859,Z6256,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3866,Z7169,Z455⟩,⟨(R u26 Z1300 26),(R Z4846 u72 72),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R Z3097 u52 52),Z6504,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z692,Z4178,(R (R Z7276 u82 82) u104 104),Z692⟩,⟨Z1497,Z5135,Z1497,Z1497⟩,⟨(R Z2397 u106 106),Z5959,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3223,Z6655,Z3223,Z3223⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4424,Z7626,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),(R Z5292 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6127,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6841 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z6909 u82 82),(R u65 Z23 65)⟩,⟨Z965,Z4508,(R Z7669 u104 104),Z965⟩,⟨(R u100 Z1848 100),(R (R Z5320 u86 86) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6166,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z7095,(R u65 Z237 65)⟩,⟨(R u24 Z1183 24),(R Z4764 u72 72),(R Z7826 u104 104),(R u24 Z1183 24)⟩,⟨Z2084,Z5495,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3984 u72 72),(R Z7198 u82 82),(R u79 Z555 79)⟩,⟨Z1376,(R (R Z4886 u72 72) u106 106),Z1376,Z1376⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5825,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,Z4240,(R Z7378 u104 104),Z717⟩,⟨(R u26 Z1519 26),Z5179,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2504 u104 104),Z6015,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),Z6721,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,Z6969,(R u1 Z42 1)⟩,⟨(R u116 Z1016 116),Z4636,Z7710,(R u116 Z1016 116)⟩,⟨(R u102 Z1899 102),(R Z5358 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,(R Z6196 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3760,Z7118,Z300⟩,⟨(R u24 Z1199 24),(R (R Z4787 u72 72) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2139,Z5641,Z2139,Z2139⟩,⟨(R (R Z3014 u90 90) u106 106),Z6420,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4028 u72 72),(R (R Z7231 u82 82) u104 104),(R u76 Z611 76)⟩,⟨(R u26 Z1409 26),(R Z5057 u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2343,(R Z5845 u106 106),Z2343,Z2343⟩,⟨Z3185,Z6588,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z743 79),(R Z4294 u86 86),(R Z7446 u104 104),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5203 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6060,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z6759 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7017 u104 104),(R u65 Z117 65)⟩,⟨Z1075,Z4676,Z7743,Z1075⟩,⟨(R u102 Z1969 102),(R Z5394 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),(R Z6227 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3826,Z7144,(R u1 Z421 1)⟩,⟨Z1287,(R Z4809 u72 72),Z1287,Z1287⟩,⟨Z2155,Z5698,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z6467 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R Z7252 u82 82),(R u79 Z648 79)⟩,⟨Z1469,(R Z5083 u86 86),Z1469,Z1469⟩,⟨(R Z2370 u38 38),Z5864,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3211,(R Z6631 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z761 15),Z4340,(R Z7590 u104 104),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5252,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6103 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨(R u127 Z3300 127),Z6824,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3666,(R Z7043 u82 82),(R u100 Z177 100)⟩,⟨(R u24 Z1092 24),Z4714,(R Z7781 u104 104),(R u24 Z1092 24)⟩,⟨Z2019,(R Z5412 u86 86),Z2019,Z2019⟩,⟨(R u116 Z2886 116),Z6272,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u26 Z478 26),Z3875,(R Z7176 u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1304 26),(R Z4853 u72 72),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2240,Z5743,Z2240,Z2240⟩,⟨(R u116 Z3105 116),Z6512,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z696,Z4184,(R Z7282 u82 82),Z696⟩,⟨Z1502,Z5143,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,Z6667,Z3227,Z3227⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4452,Z7638,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z5296 u106 106),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6132,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3372,(R Z6864 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R Z6915 u82 82),(R u65 Z28 65)⟩,⟨Z970,(R Z4528 u106 106),Z7676,Z970⟩,⟨(R u100 Z1859 100),(R Z5324 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2731 113),(R Z6174 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3726,(R Z7100 u104 104),Z247⟩,⟨(R u24 Z1187 24),(R Z4769 u72 72),Z7836,(R u24 Z1187 24)⟩,⟨Z2108,Z5506,Z2108,Z2108⟩,⟨(R u26 Z2972 26),Z6344,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3992 u72 72),(R Z7216 u82 82),(R u76 Z594 76)⟩,⟨Z1390,(R Z4890 u72 72),Z1390,Z1390⟩,⟨Z2303,Z5830,Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z6562,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z721,(R Z4254 u86 86),Z7397,Z721⟩,⟨Z1536,Z5187,Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6026,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R Z6731 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z6975 u104 104),(R u65 Z62 65)⟩,⟨Z1031,Z4648,Z7718,Z1031⟩,⟨(R u102 Z1906 102),(R Z5362 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),(R Z6204 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,Z7122,(R u79 Z341 79)⟩,⟨(R u24 Z1206 24),(R (R Z4793 u72 72) u86 86),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2143,(R Z5656 u106 106),Z2143,Z2143⟩,⟨Z3018,Z6430,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z615 76),(R Z4036 u72 72),(R Z7237 u82 82),(R u76 Z615 76)⟩,⟨Z1427,(R Z5066 u106 106),Z1427,Z1427⟩,⟨Z2348,(R Z5849 u106 106),Z2348,Z2348⟩,⟨Z3195,Z6600,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),(R Z4302 u86 86),Z7482,(R u79 Z747 79)⟩,⟨Z1606,(R Z5207 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z6075 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),Z6767,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7022,(R u65 Z128 65)⟩,⟨(R u24 Z1080 24),Z4684,(R Z7749 u104 104),(R u24 Z1080 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5399 u86 86) u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6232 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7152 u104 104),(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),(R Z4827 u72 72),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2189,Z5728,Z2189,Z2189⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R Z4162 u106 106),(R (R Z7258 u82 82) u104 104),(R u79 Z659 79)⟩,⟨Z1479,(R Z5087 u86 86),Z1479,Z1479⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨Z3215,(R Z6636 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z768 15),Z4352,Z7607,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z6110,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z6829,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3683,(R Z7048 u82 82),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1096,Z4721,Z7790,Z1096⟩,⟨(R Z2027 u104 104),(R Z5416 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),Z6286,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3880,(R Z7183 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1308 26),(R Z4857 u72 72),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2245,Z5748,Z2245,Z2245⟩,⟨Z3109,Z6528,Z3109,Z3109⟩⟩,⟨⟨Z704,(R Z4192 u86 86),(R Z7288 u82 82),Z704⟩,⟨(R u26 Z1506 26),Z5147,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5980,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z6675,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z887,Z4468,Z7647,Z887⟩,⟨(R Z1787 u36 36),Z5300,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6144 u104 104),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3380,Z6873,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R Z6901 u82 82),(R u1 Z6 1)⟩,⟨Z940,Z4490,Z7655,Z940⟩,⟨(R u100 Z1798 100),Z5308,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6152,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3691,Z7058,(R u1 Z213 1)⟩,⟨Z1171,(R Z4751 u72 72),Z7807,Z1171⟩,⟨Z2040,Z5460,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6302,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,(R Z7190 u82 82),(R u15 Z531 15)⟩,⟨Z1341,(R Z4879 u72 72),Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5818 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u116 Z3114 116),Z6540,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z709,Z4212,Z7331,Z709⟩,⟨(R u26 Z1512 26),(R Z5172 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2476,Z5996,Z2476,Z2476⟩,⟨(R u63 Z3240 63),Z6688,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,Z6935,(R u65 Z34 65)⟩,⟨(R u24 Z981 24),Z4544,Z7684,(R u24 Z981 24)⟩,⟨Z1885,(R Z5347 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R Z6188 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3742,Z7107,(R Z270 u38 38)⟩,⟨(R u24 Z1192 24),(R Z4779 u72 72),Z7851,(R u24 Z1192 24)⟩,⟨(R Z2130 u106 106),Z5606,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u26 Z2981 26),Z6406,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4006 u72 72),(R Z7222 u82 82),(R u76 Z603 76)⟩,⟨(R u26 Z1396 26),(R Z4897 u72 72),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2318,Z5835,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6568,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4268 u86 86),Z7434,(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R Z5193 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6036 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6747,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3595,Z6984,(R Z87 u82 82)⟩,⟨Z1064,(R Z4656 u106 106),Z7728,Z1064⟩,⟨(R u102 Z1956 102),(R Z5369 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,(R Z6212 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u24 Z365 24),Z3810,Z7128,(R u24 Z365 24)⟩,⟨Z1274,(R (R Z4798 u72 72) u86 86),Z1274,Z1274⟩,⟨Z2148,Z5662,Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z6444,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4048 u72 72),(R Z7242 u82 82),(R u15 Z621 15)⟩,⟨Z1438,(R Z5073 u86 86),Z1438,Z1438⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨Z3200,Z6611,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),(R Z4312 u86 86),Z7573,(R u79 Z752 79)⟩,⟨Z1645,Z5218,Z1645,Z1645⟩,⟨(R u49 Z2547 49),Z6083,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6782,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3645,Z7033,(R (R Z163 u12 12) u36 36)⟩,⟨Z1085,Z4696,Z7755,Z1085⟩,⟨Z1978,(R Z5404 u86 86),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6250,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7162,(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),(R Z4838 u72 72),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2214,(R Z5735 u106 106),Z2214,Z2214⟩,⟨Z3094,Z6495,Z3094,Z3094⟩⟩,⟨⟨Z689,Z4172,(R Z7270 u82 82),Z689⟩,⟨Z1494,Z5127,Z1494,Z1494⟩,⟨(R u102 Z2389 102),Z5911,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,(R Z6651 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4366,Z7618,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5267,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6124,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3326,Z6835,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6906 u82 82),(R u65 Z20 65)⟩,⟨Z951,Z4500,Z7666,Z951⟩,⟨Z1817,(R Z5314 u86 86),Z1817,Z1817⟩,⟨(R u116 Z2695 116),Z6162,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,Z7071,(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z4760 u72 72),(R Z7819 u104 104),(R Z1179 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5484,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6312,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z3978 u72 72),(R (R Z7195 u82 82) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1369,(R (R Z4883 u72 72) u106 106),Z1369,Z1369⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5822 u106 106),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3120,Z6546,Z3120,Z3120⟩⟩,⟨⟨Z714,Z4232,Z7356,Z714⟩,⟨Z1516,(R Z5176 u106 106),Z1516,Z1516⟩,⟨(R Z2501 u104 104),Z6008,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3248 127),(R Z6714 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z6945,(R u1 Z38 1)⟩,⟨Z1004,Z4628,Z7695,Z1004⟩,⟨(R Z1894 u38 38),(R Z5351 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,(R Z6192 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3756,Z7113,(R u102 Z282 102)⟩,⟨(R u24 Z1196 24),(R Z4783 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2135,Z5638,Z2135,Z2135⟩,⟨Z3002,Z6411,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4022 u72 72) u106 106),(R Z7227 u82 82),(R u76 Z607 76)⟩,⟨Z1403,(R Z4901 u72 72),Z1403,Z1403⟩,⟨Z2330,(R Z5842 u106 106),Z2330,Z2330⟩,⟨Z3175,Z6583,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4286 u86 86) u106 106),Z7440,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5200 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6752 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z6990,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R Z4668 u106 106),Z7736,(R Z1071 u86 86)⟩,⟨(R u102 Z1960 102),(R (R Z5390 u86 86) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2801 u86 86),(R Z6218 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z375,Z3816,Z7133,Z375⟩,⟨(R Z1283 u90 90),(R Z4805 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2152,Z5693,Z2152,Z2152⟩,⟨(R u127 Z3051 127),Z6454,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4130,(R Z7247 u82 82),(R u79 Z645 79)⟩,⟨Z1447,(R Z5080 u86 86),Z1447,Z1447⟩,⟨Z2364,Z5859,Z2364,Z2364⟩,⟨Z3208,Z6623,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4324,(R Z7581 u104 104),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),Z5236,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),Z6098,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),Z6818,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3661,(R Z7040 u82 82),(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1089 24),Z4708,Z7764,(R u24 Z1089 24)⟩,⟨Z2001,(R Z5409 u86 86),Z2001,Z2001⟩,⟨(R u24 Z2863 24),Z6258,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z459,Z3868,Z7172,Z459⟩,⟨(R u26 Z1301 26),(R Z4847 u72 72),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2236,Z5739,Z2236,Z2236⟩,⟨(R u116 Z3099 116),(R Z6506 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z693,Z4180,(R (R Z7277 u82 82) u104 104),Z693⟩,⟨Z1499,Z5136,Z1499,Z1499⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3224,Z6656,Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4440,Z7629,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5293 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2678 116),Z6128,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3353,Z6842,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R (R Z6910 u82 82) u104 104),(R u65 Z24 65)⟩,⟨Z966,Z4510,(R Z7672 u104 104),Z966⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5321 u86 86),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u49 Z2717 49),Z6168,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z7096,(R u65 Z238 65)⟩,⟨(R u24 Z1184 24),(R Z4765 u72 72),(R Z7829 u104 104),(R u24 Z1184 24)⟩,⟨Z2104,Z5496,Z2104,Z2104⟩,⟨Z2961,Z6330,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3986 u72 72) u86 86),(R Z7200 u82 82),(R u79 Z556 79)⟩,⟨Z1382,(R (R Z4887 u72 72) u106 106),Z1382,Z1382⟩,⟨(R u76 Z2287 76),Z5826,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3128 63),Z6552,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,Z4242,Z7384,Z718⟩,⟨Z1520,Z5181,Z1520,Z1520⟩,⟨(R Z2505 u104 104),Z6016,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3252 127),Z6726,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z6970,(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4638,Z7711,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1900 102),(R Z5359 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2768,(R Z6198 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),Z3761,Z7119,(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),(R (R Z4788 u72 72) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2140,Z5643,Z2140,Z2140⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6423 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4030 u72 72),(R Z7233 u82 82),(R u76 Z612 76)⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2344,(R Z5846 u106 106),Z2344,Z2344⟩,⟨Z3186,Z6595,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z744 79),(R Z4296 u86 86),Z7452,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5204 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6063,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z6760 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7018 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1077 24),Z4678,Z7744,(R u24 Z1077 24)⟩,⟨(R u102 Z1970 102),(R Z5395 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),(R Z6228 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,Z7146,(R u1 Z424 1)⟩,⟨(R u26 Z1289 26),(R Z4810 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2156,Z5705,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6472,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,(R Z7253 u82 82),(R u79 Z656 79)⟩,⟨Z1470,(R Z5084 u86 86),Z1470,Z1470⟩,⟨(R Z2372 u38 38),Z5865,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3212,(R Z6632 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z762 15),(R Z4342 u106 106),Z7596,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6104 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,Z6825,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3668,(R Z7044 u82 82),(R u76 Z181 76)⟩,⟨Z1093,Z4716,Z7782,Z1093⟩,⟨Z2022,(R Z5413 u86 86),Z2022,Z2022⟩,⟨(R u116 Z2896 116),Z6275,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z481 u12 12),Z3876,(R Z7177 u82 82),(R Z481 u12 12)⟩,⟨(R u26 Z1305 26),(R Z4854 u72 72),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,Z5745,Z2241,Z2241⟩,⟨(R u116 Z3106 116),Z6514,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z697,Z4186,(R Z7283 u82 82),Z697⟩,⟨Z1503,Z5144,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5966,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,Z6668,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4456,Z7642,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,(R Z5297 u106 106),Z1782,Z1782⟩,⟨(R u116 Z2682 116),Z6136,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3373,(R Z6865 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R Z6916 u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z971 24),Z4536,Z7677,(R u24 Z971 24)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5325 u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2732 113),(R Z6176 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z249,Z3729,Z7101,Z249⟩,⟨(R u24 Z1188 24),(R Z4773 u72 72),Z7839,(R u24 Z1188 24)⟩,⟨Z2109,Z5507,Z2109,Z2109⟩,⟨Z2977,Z6346,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z595 76),(R Z3998 u72 72),(R Z7217 u82 82),(R u76 Z595 76)⟩,⟨Z1392,(R Z4891 u72 72),Z1392,Z1392⟩,⟨Z2304,Z5831,Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z6563,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z722,(R Z4256 u86 86),Z7411,Z722⟩,⟨Z1542,Z5188,Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6027,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z6735,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z6980,(R u65 Z63 65)⟩,⟨Z1032,(R Z4649 u106 106),Z7722,Z1032⟩,⟨(R u102 Z1907 102),(R Z5365 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2779 u38 38),(R (R Z6206 u82 82) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,Z7123,(R u79 Z343 79)⟩,⟨Z1235,(R (R Z4794 u72 72) u86 86),Z1235,Z1235⟩,⟨Z2144,Z5658,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6432,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4038 u72 72),(R Z7238 u82 82),(R u76 Z616 76)⟩,⟨(R u76 Z1428 76),Z5067,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2349,(R Z5850 u106 106),Z2349,Z2349⟩,⟨Z3196,(R Z6603 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),(R Z4304 u86 86),Z7485,(R u79 Z748 79)⟩,⟨(R u24 Z1617 24),Z5209,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2539 113),(R Z6076 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3272 63),(R Z6772 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7026,(R u65 Z129 65)⟩,⟨Z1081,Z4688,(R Z7750 u104 104),Z1081⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5400 u86 86) u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7154 u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1293 26),(R (R Z4831 u72 72) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2191,Z5729,Z2191,Z2191⟩,⟨Z3075,Z6488,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z660 79),(R Z4164 u106 106),(R Z7260 u82 82),(R u79 Z660 79)⟩,⟨Z1480,Z5091,Z1480,Z1480⟩,⟨(R u102 Z2382 102),Z5871,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3216,(R Z6639 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4356,Z7608,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z194,Z3684,(R Z7049 u82 82),Z194⟩,⟨Z1129,Z4723,Z7793,Z1129⟩,⟨(R Z2028 u104 104),(R Z5417 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6288,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3881,(R Z7184 u82 82),Z512⟩,⟨(R u26 Z1309 26),(R Z4858 u72 72),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2248,Z5749,Z2248,Z2248⟩,⟨Z3110,Z6530,Z3110,Z3110⟩⟩,⟨⟨Z705,Z4194,(R Z7289 u82 82),Z705⟩,⟨(R u26 Z1507 26),(R Z5165 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6676,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z917,Z4470,Z7648,Z917⟩,⟨(R Z1788 u36 36),Z5301,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2686 116),Z6146,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3395,Z6874,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z6902 u82 82),(R u1 Z8 1)⟩,⟨Z948,Z4492,Z7658,Z948⟩,⟨(R u100 Z1799 100),Z5309,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2691 116),Z6154,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3696,Z7062,(R u65 Z221 65)⟩,⟨Z1174,(R (R Z4752 u72 72) u86 86),Z7811,Z1174⟩,⟨Z2050,Z5461,Z2050,Z2050⟩,⟨(R u113 Z2946 113),Z6304,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3910 u86 86),(R Z7191 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1363,(R Z4880 u72 72),Z1363,Z1363⟩,⟨(R u100 Z2273 100),(R Z5819 u106 106),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u116 Z3115 116),(R Z6541 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z711,Z4224,(R Z7336 u104 104),Z711⟩,⟨(R u26 Z1513 26),(R Z5173 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2477,Z5999,Z2477,Z2477⟩,⟨(R u63 Z3241 63),Z6696,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z6939 u104 104),Z35⟩,⟨(R u24 Z982 24),Z4548,Z7687,(R u24 Z982 24)⟩,⟨Z1886,(R Z5348 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2744 113),(R Z6189 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3745,Z7108,(R Z271 u38 38)⟩,⟨(R u24 Z1193 24),(R Z4780 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2131 u106 106),(R Z5632 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2984 26),Z6407,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4008 u72 72),(R Z7223 u82 82),(R u76 Z604 76)⟩,⟨(R u26 Z1398 26),(R Z4898 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2319,Z5836,Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6575 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4270 u86 86),Z7435,(R u15 Z730 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5195 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6038,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z6748 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z6985 u104 104),Z88⟩,⟨Z1065,(R Z4658 u106 106),Z7729,Z1065⟩,⟨(R u102 Z1957 102),(R Z5370 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),(R Z6214 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z366,Z3811,(R Z7130 u104 104),Z366⟩,⟨Z1277,(R Z4800 u72 72),Z1277,Z1277⟩,⟨Z2149,(R Z5688 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3045 127),Z6446,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4124,(R Z7243 u82 82),(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),(R Z5075 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2358,Z5856,Z2358,Z2358⟩,⟨Z3201,Z6612,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4318,Z7574,(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),Z5219,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2548 49),Z6084,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),Z6806,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,Z7036,(R Z164 u36 36)⟩,⟨Z1086,Z4698,Z7758,Z1086⟩,⟨Z1980,(R Z5405 u86 86),Z1980,Z1980⟩,⟨(R u127 Z2852 127),Z6252,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,Z7163,(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R (R Z4842 u72 72) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2217,(R Z5736 u106 106),Z2217,Z2217⟩,⟨(R Z3095 u52 52),Z6496,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z690,Z4174,(R (R Z7273 u82 82) u104 104),Z690⟩,⟨Z1495,Z5133,Z1495,Z1495⟩,⟨Z2390,Z5947,Z2390,Z2390⟩,⟨Z3221,(R Z6652 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z794 79),Z4368,Z7622,(R u79 Z794 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5288,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6125,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,Z6837,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z6907 u82 82),(R u65 Z21 65)⟩,⟨Z960,Z4502,(R Z7667 u104 104),Z960⟩,⟨(R u100 Z1846 100),(R Z5315 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2700,Z6163,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7080,(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R (R Z4761 u72 72) u106 106),(R Z7822 u104 104),(R Z1180 u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5489 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),Z6320,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3980 u72 72),(R Z7196 u82 82),(R u79 Z550 79)⟩,⟨Z1371,(R (R Z4884 u72 72) u106 106),Z1371,Z1371⟩,⟨(R u76 Z2278 76),Z5823,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3124,Z6547,Z3124,Z3124⟩⟩,⟨⟨Z715,Z4236,Z7357,Z715⟩,⟨(R u26 Z1517 26),(R Z5177 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2502 u104 104),Z6011,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z6959,(R u1 Z39 1)⟩,⟨(R u116 Z1005 116),Z4632,Z7696,(R u116 Z1005 116)⟩,⟨(R Z1896 u38 38),(R Z5352 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R Z6194 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z291 102),Z3758,Z7116,(R u102 Z291 102)⟩,⟨(R u24 Z1197 24),(R (R Z4784 u72 72) u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2137,Z5639,Z2137,Z2137⟩,⟨(R Z3012 u106 106),Z6412,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4024 u72 72) u106 106),(R Z7228 u82 82),(R u76 Z608 76)⟩,⟨(R u26 Z1405 26),(R Z4902 u72 72),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2339,(R Z5843 u106 106),Z2339,Z2339⟩,⟨Z3177,Z6584,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4288 u86 86) u106 106),Z7442,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5201 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6056,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6753 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z6991,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z4672 u106 106),Z7737,(R Z1072 u86 86)⟩,⟨(R u102 Z1967 102),(R Z5392 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,(R Z6220 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3817,Z7136,Z406⟩,⟨(R Z1285 u90 90),(R (R Z4806 u72 72) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,Z5694,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6456,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4138,(R (R Z7250 u82 82) u104 104),(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5081 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2367,Z5860,Z2367,Z2367⟩,⟨Z3209,Z6624,Z3209,Z3209⟩⟩,⟨⟨Z758,Z4326,Z7583,Z758⟩,⟨(R Z1657 u88 88),Z5241,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6100,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u127 Z3298 127),Z6819,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3663,(R Z7041 u82 82),(R u76 Z175 76)⟩,⟨(R u24 Z1090 24),Z4710,Z7765,(R u24 Z1090 24)⟩,⟨Z2002,(R Z5410 u86 86),Z2002,Z2002⟩,⟨(R u24 Z2875 24),Z6260,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u26 Z465 26),Z3873,(R Z7173 u82 82),(R u26 Z465 26)⟩,⟨(R u26 Z1302 26),(R Z4851 u72 72),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2237,Z5740,Z2237,Z2237⟩,⟨Z3100,(R Z6507 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z694,Z4181,(R Z7278 u82 82),Z694⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6659,Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),Z7632,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5294 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6130,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3357,Z6852,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z6912 u82 82),(R u65 Z25 65)⟩,⟨Z967,Z4512,Z7673,Z967⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5322 u86 86),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2719 49),(R Z6170 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7097,(R u65 Z239 65)⟩,⟨(R u24 Z1185 24),(R Z4766 u72 72),Z7833,(R u24 Z1185 24)⟩,⟨Z2105,Z5499,Z2105,Z2105⟩,⟨Z2965,Z6334,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3988 u72 72) u86 86),(R Z7201 u82 82),(R u79 Z557 79)⟩,⟨Z1388,(R (R Z4888 u72 72) u106 106),Z1388,Z1388⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5827,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u63 Z3136 63),Z6555,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z719,Z4244,Z7387,Z719⟩,⟨Z1529,Z5183,Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z6972,(R u1 Z44 1)⟩,⟨Z1023,Z4640,(R Z7716 u104 104),Z1023⟩,⟨(R u102 Z1901 102),(R Z5360 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),(R Z6200 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,Z7120,(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R (R Z4791 u72 72) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2141,Z5648,Z2141,Z2141⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6424 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4032 u72 72),(R Z7234 u82 82),(R u76 Z613 76)⟩,⟨Z1425,Z5061,Z1425,Z1425⟩,⟨Z2345,(R Z5847 u106 106),Z2345,Z2345⟩,⟨Z3188,Z6597,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z745 79),(R Z4298 u86 86),(R Z7472 u104 104),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5205 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6064,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z6762 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7020 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),Z4680,Z7747,(R u24 Z1078 24)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5397 u86 86) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6230 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z7147,(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),(R Z4811 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2158,(R Z5725 u106 106),Z2158,Z2158⟩,⟨(R u127 Z3063 127),Z6474,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4148,(R Z7255 u82 82),(R u79 Z657 79)⟩,⟨Z1471,(R Z5085 u86 86),Z1471,Z1471⟩,⟨(R Z2373 u38 38),Z5866,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3213,(R Z6634 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z766 15),(R Z4344 u106 106),Z7601,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5260,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6106,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z6827,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3670,(R (R Z7046 u82 82) u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1094,Z4718,Z7783,Z1094⟩,⟨(R Z2024 u104 104),(R Z5414 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6276,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z486 76),Z3878,(R Z7178 u82 82),(R u76 Z486 76)⟩,⟨(R u26 Z1306 26),(R Z4855 u72 72),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨Z3107,Z6516,Z3107,Z3107⟩⟩,⟨⟨Z702,Z4188,(R Z7285 u82 82),Z702⟩,⟨Z1504,Z5145,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5968,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3229,Z6670,Z3229,Z3229⟩⟩,⟨⟨(R u26 Z875 26),Z4458,(R Z7645 u104 104),(R u26 Z875 26)⟩,⟨Z1783,Z5298,Z1783,Z1783⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6140,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3375,(R Z6868 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z6921,(R u65 Z30 65)⟩,⟨Z973,Z4538,Z7678,Z973⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5326 u86 86),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2733 113),(R Z6182 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z258,Z3733,Z7102,Z258⟩,⟨(R u24 Z1189 24),(R Z4776 u72 72),Z7842,(R u24 Z1189 24)⟩,⟨Z2121,(R Z5601 u106 106),Z2121,Z2121⟩,⟨(R u26 Z2978 26),Z6348,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4000 u72 72),(R Z7218 u82 82),(R u76 Z599 76)⟩,⟨Z1393,(R Z4892 u72 72),Z1393,Z1393⟩,⟨Z2312,Z5832,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z6564,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z723,(R Z4262 u86 86),Z7412,Z723⟩,⟨(R (R Z1547 u86 86) u90 90),Z5189,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6028,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6737,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6981,(R u65 Z66 65)⟩,⟨Z1046,(R Z4650 u106 106),Z7723,Z1046⟩,⟨Z1911,(R (R Z5366 u86 86) u106 106),Z1911,Z1911⟩,⟨Z2781,(R (R Z6207 u82 82) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3769,Z7124,(R u79 Z344 79)⟩,⟨(R u26 Z1236 26),(R (R Z4795 u72 72) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2145,Z5659,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6434,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4040 u72 72),(R Z7239 u82 82),(R u76 Z617 76)⟩,⟨Z1429,Z5070,Z1429,Z1429⟩,⟨Z2351,(R Z5851 u106 106),Z2351,Z2351⟩,⟨Z3197,(R Z6604 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),(R Z4306 u86 86),Z7488,(R u79 Z749 79)⟩,⟨(R u24 Z1623 24),Z5211,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2540 113),Z6079,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6774,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7027,(R u65 Z130 65)⟩,⟨Z1082,Z4690,(R Z7752 u104 104),Z1082⟩,⟨(R u102 Z1975 102),(R (R Z5401 u86 86) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R Z7157 u104 104),(R u65 Z441 65)⟩,⟨(R u26 Z1294 26),(R Z4834 u72 72),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2204,(R Z5732 u106 106),Z2204,Z2204⟩,⟨Z3087,Z6490,Z3087,Z3087⟩⟩,⟨⟨Z669,Z4166,(R Z7263 u82 82),Z669⟩,⟨Z1481,Z5099,Z1481,Z1481⟩,⟨(R u102 Z2383 102),Z5872,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3217,(R Z6640 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z787 79),Z4358,Z7611,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6118,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3323,(R Z6832 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,(R Z7051 u82 82),(R u1 Z199 1)⟩,⟨(R u24 Z1130 24),Z4724,(R Z7802 u104 104),(R u24 Z1130 24)⟩,⟨Z2029,(R Z5447 u106 106),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6290,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3882,(R Z7186 u82 82),(R u15 Z524 15)⟩,⟨(R u26 Z1310 26),(R (R Z4876 u72 72) u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2254,Z5750,Z2254,Z2254⟩,⟨(R u116 Z3111 116),Z6532,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z706,Z4204,(R Z7292 u82 82),Z706⟩,⟨Z1508,Z5167,Z1508,Z1508⟩,⟨Z2454,Z5987,Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z6682,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z922,Z4484,Z7650,Z922⟩,⟨(R Z1789 u36 36),Z5303,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6147,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3420,Z6880,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35733 ok35733)
