import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8560226102284798001212) (lf 57349)) (node (lf 1384489) (lf 963864884028997656) (lf 1384489) (lf 1384489)) (node (lf 7315480645) (lf 81370235961356) (lf 7315480645) (lf 7315480645)) (node (lf 108807751456828358694338600) (lf 103358656905228) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033517067) (lf 3449251) (lf 1099005860212736104) (lf 5033517067)) (node (lf 90673421238059478307602444) (lf 1134992876326256668) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080987069898670224) (lf 122606687453222) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662547) (lf 9002857866071852417044) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371656237074) (lf 13086818356) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135252212596902) (lf 1008900880973856812) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354475983060) (lf 936823494652559368) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846250203) (lf 1098968476817063972) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 6862963493724590800912) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 1008922871206674484) (lf 138551150198956) (lf 138551150198956)) (node (lf 12986944728738600452128) (lf 7674755336560062316552) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 127550328700976) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 945866977925742660) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1080963973643681816) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094292082700) (lf 122608834625548) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7315742763) (lf 945864778902454284) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973575) (lf 878296495001272336) (lf 1140973575) (lf 1140973575)) (node (lf 3288703017) (lf 7600833269868454576168) (lf 3288703017) (lf 3288703017)) (node (lf 133604958691475) (lf 122607492759602) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 8560226080294565445652) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 8120606745) (lf 1008900880974020652) (lf 8120606745) (lf 8120606745)) (node (lf 9224371956933029675162) (lf 738665110243147784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 1098968476817391652) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830105) (lf 1008885487811067920) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115941660810297348) (lf 1080963973643829302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 846758097832804364) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 1044949469739221040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3318163) (lf 127550597431364) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1117010363385823256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 1004406080929234964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 115455969345548) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 116561319460888) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213631667) (lf 1134999473396023336) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 14966161476) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 7674611236765148987428) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127819) (lf 79168327057424) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393267) (lf 8265123224305089069100) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389402717) (lf 74771354484744) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 801734196724121642) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 1080987063388209224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852597349) (lf 990882084149297164) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 891810587452407858) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 8117513259410799607882) (lf 40134926016521)) (node (lf 24741897609229) (lf 8264898035527627112476) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 1004418176631062564) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 81368424251412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10134659219) (lf 94568939159596) (lf 10134659219) (lf 10134659219)) (node (lf 7852236853) (lf 9298113868637915480104) (lf 7852236853) (lf 7852236853)) (node (lf 1761367) (lf 1099000918718709842) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 7305712384087305895972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 8043483056850111528976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 1080966172666970164) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520916) (lf 8117414143935113560072) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034801) (lf 891810587452260400) (lf 8658034801) (lf 8658034801))) (node (node (lf 1026915284316102818) (lf 819747494782369816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6107553867) (lf 9298240000213807661152) (lf 6107553867) (lf 6107553867)) (node (lf 6912794663) (lf 93465736462348) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 1098976173398786098) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 990895279363031100) (lf 1106053)) (node (lf 57727112241189) (lf 1116987273641295896) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480589) (lf 91265840758796) (lf 7315480589) (lf 7315480589)) (node (lf 136905372803301) (lf 990895278289027084) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 11611226276) (lf 954848888547246108) (lf 11611226276) (lf 11611226276)) (node (lf 63227757764691) (lf 122606955561002) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 945837291111743508) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 123158389325876) (lf 117108525670547) (lf 117108525670547)) (node (lf 450613) (lf 819749695013699628) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 74774038544392) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 891802893421166628) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 7895981161854204739600) (lf 1319067) (lf 1319067)) (node (lf 499761) (lf 1008923970718318644) (lf 499761) (lf 499761)) (node (lf 15101305041) (lf 8560226073697495678984) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 945864778902454320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 1098989367538040900) (lf 2483101701)) (node (lf 7046766601) (lf 1116994970222805016) (lf 7046766601) (lf 7046766601)) (node (lf 100948774286038799349235726) (lf 115455096930316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1098987168514752524) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 9731956871) (lf 9731956871)) (node (lf 3288670225) (lf 9150359772062875484200) (lf 3288670225) (lf 3288670225)) (node (lf 8043744303020015894674) (lf 122608834625604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 8560280123490093989908) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 14429905047) (lf 14429905047)) (node (lf 8120508441) (lf 7896134299634698403884) (lf 8120508441) (lf 8120508441)) (node (lf 53332555817045) (lf 8560027915313891016712) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 1044926379994775590) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797329) (lf 819734301850910736) (lf 2214797329) (lf 2214797329)) (node (lf 43435608825863) (lf 8855392018564662329398) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 936830091722391564) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 115455969345584) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 8117477228414757322822) (lf 4765048839)) (node (lf 102815948431499) (lf 1117015860944044056) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465225) (lf 1004413777510744084) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 127550597431308) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849072136) (lf 123156241842200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089971177395601554) (lf 8855256902879259574312) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308438262509764628) (lf 1004418178912763974) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880279) (lf 846766893926055972) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 927820693310210064) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 9298167914032467279916) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 945830694041813000) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 936842186350690346) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 9298239956233342550032) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 8043744299713359953998) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 91262686642188) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 990889780730953778) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3408241) (lf 1044946171472969802) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 774704902646890524) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 1099000915631702052) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 990873288056373268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 927836092177694764) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 8855446054063609479208) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134423) (lf 127558314983528) (lf 14430134423) (lf 14430134423)) (node (lf 1153058410315284712) (lf 846766894463025188) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730843) (lf 6346436645261274316816) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094074925) (lf 116553870278708) (lf 4094074925) (lf 4094074925)) (node (lf 1135028616763703452) (lf 909801896486141960) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056881) (lf 103358656905264) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 954855485616750616) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1004392885984198664) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 108856349163532) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 945859281344299068) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 909835981346619460) (lf 1597573)) (node (lf 2751782921) (lf 116553870114840) (lf 2751782921) (lf 2751782921)) (node (lf 7315628113) (lf 14965669900) (lf 7315628113) (lf 7315628113)) (node (lf 1117024664621465828) (lf 111055641018380) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957189) (lf 3506557) (lf 1140957189) (lf 1140957189)) (node (lf 11476983951) (lf 8043735265026314502172) (lf 11476983951) (lf 11476983951)) (node (lf 102157552558725185994768402) (lf 122608834625584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 1098959680724041748) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747794) (lf 136350381572148) (lf 116558702747794) (lf 116558702747794)) (node (lf 450601) (lf 8855256905078282829868) (lf 450601) (lf 450601)) (node (lf 138003542139083) (lf 666607516205088776) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 8560226089090658467876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 9150359758868735950864) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 1080987063388209204) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 8560280116893024223240) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 1098987168514752560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 114356457701444) (lf 4630618117)) (node (lf 128104447385737) (lf 136347495497752) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967755) (lf 127550328922124) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389533805) (lf 1044946171204288524) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 92363808997416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 122609505796164) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 9003056024455457079316) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1677893641) (lf 1135023667417153620) (lf 1677893641) (lf 1677893641)) (node (lf 32439015923739) (lf 9150512896649229615148) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 747672309497905160) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 936839987327434790) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509830161) (lf 1080943082922901520) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 8265123232001670463546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 747687700647411724) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1098999263142838320) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 9002947965552190685254) (lf 13355786375)) (node (lf 15771984011) (lf 1135043453861691416) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412361) (lf 122605479493652) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958095) (lf 738671707312914452) (lf 1958095) (lf 1958095))) (node (node (lf 87970662170760) (lf 136350381572120) (lf 87970662170760) (lf 87970662170760)) (node (lf 3557187621) (lf 954855485617012776) (lf 3557187621) (lf 3557187621)) (node (lf 134705007206611) (lf 1099000917913403462) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 936838887815643172) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1008885487810838544) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450858) (lf 954863182198259764) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890977949) (lf 1098953083654111240) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 7674737340853250474026) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044227608610) (lf 85766739034136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 8855419056655101018196) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1044926379994693644) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 8560181060790966075442) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 1044949470007853136) (lf 79174032212100)) (node (lf 33538393350157) (lf 9297933718055750565916) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353743) (lf 1004406082137194534) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 6936777493816350752788) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 963877534184423468) (lf 14161436819) (lf 14161436819)) (node (lf 3691405335) (lf 9298239969427482083368) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 738665108095467528) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 9002857874867945439268) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730837) (lf 7600815242275805528080) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107757) (lf 136347495497780) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1044909887320522760) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 1044938474622779440) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282306727) (lf 1080956277062172696) (lf 12282306727) (lf 12282306727)) (node (lf 981897982089117834) (lf 74773166587912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 120952453464076) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 1098981670956597308) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1044943972181000260) (lf 1597575)) (node (lf 26940786647049) (lf 138546787024920) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241689613) (lf 122608163454988) (lf 6241689613) (lf 6241689613)) (node (lf 1117024664621465768) (lf 127550328700940) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3020136461) (lf 107212047581200) (lf 3020136461) (lf 3020136461)) (node (lf 15973302438) (lf 774711498374479912) (lf 15973302438) (lf 15973302438)) (node (lf 120410953392339) (lf 1004406082942500914) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389300) (lf 891794097328144404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 434217) (lf 8264979109117012951084) (lf 434217) (lf 434217)) (node (lf 138003407855771) (lf 666607518889443336) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852565098911132447113276) (lf 990882085223497764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826967) (lf 79169669464080) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 1135039055815114804) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 1044946171204288560) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1098993765584617540) (lf 10000343173)) (node (lf 127554691580040) (lf 1117005965339246616) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 134148203995148) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 990906273405468684) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175854089) (lf 13086654488) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319406406334308386) (lf 981877083783725096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158341) (lf 122610311200836) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 747687705345048612) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 9150539918246993887276) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605853) (lf 7674611221371986198536) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 1044926380263669798) (lf 1056879) (lf 1056879))) (node (node (lf 15100813457) (lf 8265105194513416765456) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1080980466318344264) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 90164517175308) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 846774591044419634) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1044943972449714246) (lf 13355901063)) (node (lf 33538393350187) (lf 7600815248872875294748) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412305) (lf 1004406082002976804) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 8560027921910960783380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1134999473396187176) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832803989) (lf 114356457824336) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515496) (lf 90167201628196) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 6198808649475800924176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 1080963973643681844) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 801715507710803976) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 936842188229836842) (lf 8658067577) (lf 8658067577))) (node (node (lf 95119098552453) (lf 1116978477548142616) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 9298167937122211463254) (lf 57729796874249) (lf 57729796874249)) (node (lf 134155989721252) (lf 93463052107788) (lf 134155989721252) (lf 134155989721252)) (node (lf 3211569) (lf 936846586276347954) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368641532036) (lf 3309941) (lf 9003002015344788996178) (lf 92368641532036)) (node (lf 59927477723173) (lf 954848888547082268) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429430990) (lf 1004418176765280294) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679219) (lf 801722104780570644) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 1080958476085461027) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 927836086473228332) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950551) (lf 846751500762972168) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 945846087204765732) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224602) (lf 9150341744470226436112) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021037) (lf 1008919572671742004) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827031) (lf 8117459179931387346952) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 111055641018416) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 127005875314855) (lf 819749693805658136) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 1004423672310235144) (lf 5436432453) (lf 5436432453)) (node (lf 66528037642313) (lf 846774590507466764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 891816087560699964) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 936852083834486844) (lf 155653)) (node (lf 26940786663461) (lf 981879282806915096) (lf 26940786663461) (lf 26940786663461)) (node (lf 5033730061) (lf 122605478772748) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803303) (lf 891816085010481164) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 7822257242551085383708) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430928) (lf 1099000915765919782) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662515) (lf 891794094777991188) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 113254932578339) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135252212596886) (lf 1080958476085526572) (lf 135252212596886) (lf 135252212596886)) (node (lf 16644751572) (lf 945830694041518088) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 7674737337554715590692) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 774698305577123856) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 1080980466318344244) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450695200) (lf 8117477194329896861704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 7248314416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3539279) (lf 990902974870536260) (lf 1089541)) (node (lf 3288670217) (lf 1116992771199516696) (lf 3288670217) (lf 3288670217)) (node (lf 12249124504285802430476) (lf 111057050353676) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7181262891) (lf 990900775847247884) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 89619861766160) (lf 5301739535) (lf 5301739535)) (node (lf 3288702993) (lf 8043555127638289121320) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 103360468910140) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 936830093601931284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 113262784528456) (lf 14429642899) (lf 14429642899)) (node (lf 335897) (lf 1080958476085690412) (lf 335897) (lf 335897)) (node (lf 9224371956933029609626) (lf 7305649318299359805448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 91264028901414) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214830097) (lf 1080943082922737680) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1116992771199664182) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 81368424022028) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 114356457701424) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1099005860212703300) (lf 1006706695)) (node (lf 12550774955) (lf 1008926169741606936) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 81370236354580) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1098993765584617484) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907356971112272592904) (lf 117658683621400) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 819747495990444072) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 134148203995204) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 8560054952304818077732) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 819734300642705424) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 9150566939844758159404) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 891787497708060680) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 7674692304856976687146) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 8855446040869469945872) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 1135030259721961544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1044925280483049484) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 909824986230325298) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 945866979670638666) (lf 40134926082057)) (node (lf 59926403964965) (lf 9297915703657241051164) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 1004423674189283364) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 891794094777827348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 107213926858796) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 8855401018067335692328) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248573974) (lf 120953527591004) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 8560090981101837107236) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 8264843985735028801552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 1116994970222805044) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 8560136001704948105224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 936846584397054000) (lf 8658034785) (lf 8658034785))) (node (node (lf 8412490009117514285188) (lf 837761893560287256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181295691) (lf 74773166129160) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 97859890708492) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 891816085010546748) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 9003002003250161090620) (lf 1138821)) (node (lf 3288670247) (lf 1135001672419213336) (lf 3288670247) (lf 3288670247)) (node (lf 6241787973) (lf 122606686879756) (lf 6241787973) (lf 6241787973)) (node (lf 132506789388457) (lf 1044938474622779404) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 12617883818) (lf 1008892084880998428) (lf 12617883818) (lf 12617883818)) (node (lf 63228026200147) (lf 122606955888682) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315699) (lf 990873288056537108) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 131952334995508) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 7600878308063751618604) (lf 3691421737) (lf 3691421737)) (node (lf 104576584825608357357961290) (lf 1098953083653816328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 9002902910864219226148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 8043555114444149587984) (lf 1319063) (lf 1319063)) (node (lf 401441) (lf 1080981565829988404) (lf 401441) (lf 401441)) (node (lf 17248821469) (lf 936823496532164616) (lf 17248821469) (lf 17248821469)) (node (lf 3260681) (lf 990900775847247920) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 945870276460675140) (lf 4630585349)) (node (lf 92919941079177) (lf 116553870278680) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 122609640030220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 936859778536783884) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187983) (lf 981891930814890000) (lf 1187983) (lf 1187983)) (node (lf 7583703081) (lf 9297933724652820332584) (lf 7583703081) (lf 7583703081)) (node (lf 8929188018558074372242) (lf 111057050353732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 990873289130475540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 1080977171206242382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308763640348606488) (lf 8043708252224643252268) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6510321755) (lf 738665112927502344) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975708) (lf 801731997700866086) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270361) (lf 927820693310603280) (lf 270361) (lf 270361)) (node (lf 56630687899719) (lf 8855446061760190873654) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925351) (lf 945837291111350284) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 1098993765584617520) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8117504250012521594950) (lf 9597689991)) (node (lf 129205167038635) (lf 1135030259721961496) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223439) (lf 1004417076045676564) (lf 6510223439) (lf 6510223439)) (node (lf 1958123) (lf 134148204101644) (lf 1958123) (lf 1958123))) (node (node (lf 82209907429036952849055752) (lf 123158389325848) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376418857106) (lf 9150404808059149271080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832804051) (lf 1004423676470984774) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 90164517273636) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 954842291477086224) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 9150666019036560490540) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 990866690986606600) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 990885382684442666) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 756690501989793816) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 8265123242996786741326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 801731996492808204) (lf 7315693605) (lf 7315693605)) (node (lf 3260711) (lf 1044932977064706098) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 1098989367538319434) (lf 92918464454791)) (node (lf 33538393350181) (lf 7822194192156302082076) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 1004396186532397094) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663541480) (lf 1044916484390125588) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 927848737165393964) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 9150593959243499175976) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 134148204101727) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 7674692301558441803812) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 756683905725431824) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094074909) (lf 119852807815220) (lf 4094074909) (lf 4094074909)) (node (lf 1135030266232471708) (lf 936823494653018120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056865) (lf 891816085010481200) (lf 1056865) (lf 1056865))) (node (node (lf 10847144912192706764834) (lf 963862685005709336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911047) (lf 111055640854540) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 990895278289092668) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 936857579513495620) (lf 1138823)) (node (lf 7046766631) (lf 123151745187864) (lf 7046766631) (lf 7046766631)) (node (lf 6241787917) (lf 97862910623756) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579048063144) (lf 114354578554892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040419495) (lf 8265096193911231774748) (lf 16040419495) (lf 16040419495)) (node (lf 102158438002440724053245970) (lf 122609640030256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 7674737328758622568468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558232961156) (lf 136347495456820) (lf 116558232961156) (lf 116558232961156)) (node (lf 450585) (lf 9150404810258172526636) (lf 450585) (lf 450585)) (node (lf 121510733373595) (lf 7305577260705321746440) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 936838889694953508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 9297933711458680799248) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 1117015860944044084) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 990866692060708872) (lf 17248821457) (lf 17248821457)) (node (lf 3293453) (lf 936859778536783920) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1098992666072973380) (lf 2483200005)) (node (lf 92919873962120) (lf 954876376337989656) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300559) (lf 127558314950668) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 111057922768908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171591) (lf 107213658325016) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 927833887449972776) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 115455096930372) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 1098959680724369428) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2214797321) (lf 1135026965952036954) (lf 2214797321) (lf 2214797321)) (node (lf 67623924949035) (lf 7896161321232462676012) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 747672312182259720) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 1044926379994939430) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 794657) (lf 1134986279256653840) (lf 794657) (lf 794657)) (node (lf 98531217785703672605851654) (lf 1008919572671742024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 765702099425329164) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 127550597431344) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 945864780647383110) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 756690502795198492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 1099000914557960212) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7305649324896429572116) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233928) (lf 136352529055768) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3557187605) (lf 1008898681950765096) (lf 3557187605) (lf 3557187605)) (node (lf 121510330785941) (lf 1004423676739420234) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 945846087204601892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486450842) (lf 963870381587218484) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766869) (lf 801715505026449416) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 8560181056392919564330) (lf 1958111) (lf 1958111))) (node (node (lf 88255274378863047984037892) (lf 954848888546885656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 9298167936022699835476) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 91266713174028) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 891810590002561074) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756683911430455428) (lf 3539313) (lf 9003056057440805912656) (lf 756683911430455428)) (node (lf 59927477755949) (lf 819740897712701468) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085573265) (lf 91265841004582) (lf 123709085573265) (lf 123709085573265)) (node (lf 140753663492304) (lf 801722102096216084) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7748434236364146507923) (lf 981891932693938220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 819749693805723692) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 747672307484426248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 891802890871013412) (lf 8255135803) (lf 8255135803))) (node (node (lf 846764701413228692) (lf 7822176171160722800656) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8389107741) (lf 138546787188788) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 74774039003144) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 103361341259824) (lf 17249018097) (lf 17249018097))) (node (node (lf 11342766215) (lf 1116985074618007576) (lf 11342766215) (lf 11342766215)) (node (lf 1053955576127045770) (lf 122604673859592) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503777959) (lf 127550328537100) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7674737350748855124028) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 108858899480644) (lf 1204363)) (node (lf 57727649128485) (lf 100060390408216) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315431437) (lf 6375899148) (lf 7315431437) (lf 7315431437)) (node (lf 1117024664621449384) (lf 7248314380) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 80999653353768227677749252) (lf 878287698908119056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15973302414) (lf 6715389554328785485864) (lf 15973302414) (lf 15973302414)) (node (lf 118211795902611) (lf 97862910771250) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 9002902902068126203924) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691192343) (lf 1080963977066709046) (lf 3691192343) (lf 3691192343)) (node (lf 434201) (lf 9297996777246626889772) (lf 434201) (lf 434201)) (node (lf 138003407790235) (lf 6125057697579801018376) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 9003001990056021557284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 927820693310439440) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 1135043453861691444) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1098953083654602760) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 111057922768944) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 1044956066809086020) (lf 11074084997)) (node (lf 127554691563656) (lf 1008922871206674456) (lf 127554691563656) (lf 127554691563656)) (node (lf 113813078204559) (lf 134155384815628) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1044949469739221004) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 107214597963800) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 1008898681950601256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 127550328922180) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 765702099828031524) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 9298113870836938735660) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510321749) (lf 8560054936911655288840) (lf 6510321749) (lf 6510321749)) (node (lf 1007727) (lf 846770192460939306) (lf 1007727) (lf 1007727))) (node (node (lf 123156108116112) (lf 8855401004873196158992) (lf 123156108116112) (lf 123156108116112)) (node (lf 118211393151111) (lf 981902372551442504) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 891802890870751244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 8117414167024857743410) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 9003056051943247773766) (lf 13356032135)) (node (lf 26941055131661) (lf 7822176177757792567324) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 90166329376804) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 738671709997269012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 878296496611885096) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 8855364989270316662824) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443416725) (lf 122609506025552) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554793) (lf 1098968476816900132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 702640710196887568) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124085) (lf 1116992771199516724) (lf 4094124085) (lf 4094124085)) (node (lf 123709890928797) (lf 846751501300236296) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 1044928579286925354) (lf 8658067569) (lf 8658067569))) (node (node (lf 125905692598437) (lf 1134992876326060056) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532530700077023240) (lf 8855446081551400173658) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274567) (lf 891806189405683724) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 945853785531105330) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3342709) (lf 1044956067077619804) (lf 1138699)) (node (lf 59926403915789) (lf 1008892084880834588) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751184) (lf 1004423674323501094) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 846758098370002964) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801155093) (lf 1116987276527599660) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 954857684640104492) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950549) (lf 74771354189832) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 990882084149559332) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873428) (lf 9297915697060171284496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021021) (lf 1080977167783411764) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 8560181037701221892104) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 114354578554928) (lf 3162371) (lf 3162371))) (node (node (lf 12282290311) (lf 94562832187416) (lf 12282290311) (lf 12282290311)) (node (lf 7315529803) (lf 74774039224328) (lf 7315529803) (lf 7315529803)) (node (lf 62129453998121) (lf 891810587452260364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 7674755365147364638780) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 9002956967253887303740) (lf 155655)) (node (lf 2751782949) (lf 1008900880973791256) (lf 2751782949) (lf 2751782949)) (node (lf 7315628107) (lf 90166329114636) (lf 7315628107) (lf 7315628107)) (node (lf 132506789404841) (lf 909830483788398604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 103365704237220) (lf 8855274910680699322396) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728595) (lf 122606955397162) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 909808493555908628) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 113262784528436) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135252212498582) (lf 1116987273641361452) (lf 135252212498582) (lf 135252212498582)) (node (lf 16644833494) (lf 990866690986311688) (lf 16644833494) (lf 16644833494)) (node (lf 16846119099) (lf 7748524313849688014884) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 7600833256674315042832) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 1117009263874179124) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095471648) (lf 909801898767892488) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 134148203774000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3162451) (lf 1044946171204288580) (lf 872488965)) (node (lf 7046832169) (lf 1135007169977434136) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 122609103093772) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1044943972181000204) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723143) (lf 107212047810576) (lf 5301723143) (lf 5301723143)) (node (lf 7583703085) (lf 8264916056523206393896) (lf 7583703085) (lf 7583703085)) (node (lf 133605092909203) (lf 1099000917242314812) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 8117513229723985657876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 123158389325896) (lf 12282159239) (lf 12282159239)) (node (lf 991273) (lf 1116987273641525292) (lf 991273) (lf 991273)) (node (lf 9224371956382669815962) (lf 7674584199774221926408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 891803990382477350) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270365) (lf 1116971880478572560) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 7822347328837284118582) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 891794094777597964) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1098992666072973360) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 134148204101700) (lf 2617319431)) (node (lf 11611234443) (lf 1117012562409111576) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 122605479165972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1044956066809085964) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429028706310520840) (lf 117660831105048) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 837769598262853778) (lf 7822239234749645635624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 134155384815684) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 765702103854563364) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 837748699420622864) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 8855446056262632734764) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 909801896485978120) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 846770195682263082) (lf 2105583) (lf 2105583))) (node (node (lf 1351843) (lf 9298167898639304491024) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 1117024657037197384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 90167201529868) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 936846584397201458) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 990902975944425546) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 774704901304713244) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 90167202013220) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279994892218925104) (lf 936830091722620948) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 12013707411) (lf 12013707411)) (node (lf 7852171301) (lf 8265123222106065813544) (lf 7852171301) (lf 7852171301)) (node (lf 14430134471) (lf 122610311331932) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 801730900873592868) (lf 16712114409) (lf 16712114409))) (node (node (lf 103914386186389) (lf 9150287701274697891856) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 1135009369000722484) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 846751503984590856) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056889) (lf 990889780730806320) (lf 1056889) (lf 1056889))) (node (node (lf 1026913085091496068) (lf 92363808899096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 58829979607051) (lf 122604673400840) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577798375) (lf 103358119936012) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 909830483788464188) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1044938474891575356) (lf 1204357)) (node (lf 26940786663433) (lf 100059182432280) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529797) (lf 93464864047116) (lf 7315529797) (lf 7315529797)) (node (lf 136904835899561) (lf 103361341259788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 909820593553129611) (lf 3441021) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103365704237220) (lf 1080949679992668188) (lf 103365704237220) (lf 103365704237220)) (node (lf 63228026216531) (lf 6375899184) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 1044916484390289428) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 131954482479156) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691421721) (lf 7822239236948668891180) (lf 3691421721) (lf 3691421721)) (node (lf 104576584825608357357895706) (lf 6051198663690790535176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8117477209723059650596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 8264916043329066860560) (lf 1319055) (lf 1319055)) (node (lf 1056817) (lf 1080983764853276724) (lf 1056817) (lf 1056817)) (node (lf 15101304993) (lf 9002947931467330224136) (lf 15101304993) (lf 15101304993)) (node (lf 3293449) (lf 1044943972181000240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 990906273405468740) (lf 1409392645)) (node (lf 128104447402149) (lf 123151745351704) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 120952655151116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 945866977925742604) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 819747494782468136) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206032956583854226) (lf 122609103093828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 9003001981259928535060) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910037) (lf 1080977173353726030) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8265069181109560524844) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 9002749773083725561864) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 801732000385220646) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830169) (lf 954842291477479440) (lf 6509830169) (lf 6509830169)) (node (lf 47833655336967) (lf 9150593966940080570422) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 81371108376588) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1044956066809086000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8560226107782356140102) (lf 10134560903)) (node (lf 12550758539) (lf 1117024657037197336) (lf 12550758539) (lf 12550758539)) (node (lf 7583965263) (lf 1004418175557320724) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 738671705970737172) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 131952334995480) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 9297978760649094119464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416787) (lf 108858899685446) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 891802890870849572) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 963849490866044944) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 9298276000423524368428) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890978005) (lf 1044909887320358920) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 1044928579018194986) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 774704900767711256) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8855446074954330406990) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 846767993437601804) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 97863783186482) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 945870278205522000) (lf 92918464454789)) (node (lf 26941055082509) (lf 8264916049926136627228) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 122606686961702) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124957392) (lf 81371108605972) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013756563) (lf 954857689941966892) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9298167911833444024360) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 134155384815724) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 8560136017098110894116) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 6715371526736136437776) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107765) (lf 123151745351732) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 945830694041976840) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 936852081955274800) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144904496058220550) (lf 981877083783626776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129207314768011) (lf 122604673695752) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911015) (lf 114354578391052) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1044938474622844988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 945864778902454340) (lf 1204359)) (node (lf 57727112241161) (lf 131948911951896) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529741) (lf 122607492284428) (lf 7315529741) (lf 7315529741)) (node (lf 1080992019110461608) (lf 115454224400396) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1946296333) (lf 3383707) (lf 1946296333) (lf 1946296333)) (node (lf 16040419471) (lf 8855392004271011168284) (lf 16040419471) (lf 16040419471)) (node (lf 102158438020455122562727954) (lf 7248535600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 8117459186528457113620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 136352529055796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991287) (lf 7822257251347178405932) (lf 991287) (lf 991287)) (node (lf 138003542139035) (lf 7674512142180183867400) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 8117513238520078680100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 819734300642934800) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1135030259721961524) (lf 614467) (lf 614467)) (node (lf 15101206689) (lf 9003001974662858768392) (lf 15101206689) (lf 15101206689)) (node (lf 3375377) (lf 945866977925742640) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 990907372917112900) (lf 4630683653)) (node (lf 127554691580068) (lf 1008919572671741976) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405666967751) (lf 7248535564) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 1098989367538040844) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695887) (lf 94568939094040) (lf 1695887) (lf 1695887)) (node (lf 32439284424723) (lf 954855485616848936) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 122609640030276) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 747687701318516772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330320810210796666888) (lf 1080987066810892384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11584825526706189451290) (lf 8043735273822407524396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8389369947) (lf 765686708007419912) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 8560226090190170095654) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10805813393) (lf 8265069165716397735952) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 1080977167783411784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 90163174998028) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1099005860212703280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 8560280150977884684358) (lf 13355835527)) (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 1004393987374891044) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 7748371182666264117268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358941237384) (lf 138551552344088) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852171315) (lf 1080956277062434856) (lf 7852171315) (lf 7852171315)) (node (lf 134704470319253) (lf 111057922941002) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 990882084149395492) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 1116971880478343184) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486385306) (lf 981884780365135924) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733455517) (lf 7305712368694143107080) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058960071049438) (lf 891806191956049962) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 88255274414891845003001860) (lf 1008892084880637976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 8855419057754612645974) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 93461709930508) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 9002902918560800620594) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368171745412) (lf 3178869) (lf 1098992666073202768) (lf 92368171745412)) (node (lf 59926672416781) (lf 837755296490618908) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595473) (lf 122606687125542) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 837764092583641132) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101255893) (lf 765686706262343688) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 909817289648930852) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084564) (lf 8264898028930557345808) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570810925) (lf 963883575726948404) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 1098953083654275080) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 1098981670956531760) (lf 17249018081) (lf 17249018081))) (node (node (lf 15503532199) (lf 1134999473395925016) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173196812426) (lf 1004411577682149384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9076870068535266164902) (lf 7248150540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 8117459208518689669180) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1098987168514752580) (lf 1335435)) (node (lf 2751766537) (lf 954863182198259736) (lf 2751766537) (lf 2751766537)) (node (lf 7315628045) (lf 14965833740) (lf 7315628045) (lf 7315628045)) (node (lf 1925227) (lf 134148203773964) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 774698303698001936) (lf 1171471) (lf 1171471)) (node (lf 15973269646) (lf 6862963506918730334248) (lf 15973269646) (lf 15973269646)) (node (lf 133605361361107) (lf 122607492431922) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 8117477200926966628372) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 991285) (lf 927836086473392172) (lf 991285) (lf 991285)) (node (lf 9224371956933029675210) (lf 6272631650169745866760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 1044925280752042020) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 999887088542466190) (lf 954842291477315600) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1728707) (lf 954863182198407222) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 738671705165299724) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 1098989367538040880) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 120953527566404) (lf 11074183301)) (node (lf 1400875) (lf 1080980466318344216) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1004392886789505044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 114356457701388) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 13086818328) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 1080956277062271016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 127558314950724) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798679) (lf 765702101170208804) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644179) (lf 756683904919994384) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 8043744281021662281772) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 765686710691774472) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 936842186350526506) (lf 974959) (lf 974959))) (node (node (lf 303139) (lf 8265123208911926280208) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 1008923970718318664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 909817289648668684) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 846774593728774194) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3260777) (lf 1098987168515063878) (lf 1122313)) (node (lf 59926672416811) (lf 7895963154052764991516) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223433) (lf 122606552907812) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279995991999184976) (lf 801722100888240148) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570207763) (lf 107213658423336) (lf 5570207763) (lf 5570207763)) (node (lf 4094074917) (lf 8265096200508301541416) (lf 4094074917) (lf 4094074917)) (node (lf 134705007206549) (lf 115455969452114) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 6936777502612443775012) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 702640711539064848) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124077) (lf 1135007169977434164) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218653) (lf 7305757404690416893960) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 846774590507466800) (lf 8658067553) (lf 8658067553))) (node (node (lf 125905424130181) (lf 774711497837576216) (lf 125905424130181) (lf 125905424130181)) (node (lf 12101532530700077006856) (lf 9298167939321234718810) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274535) (lf 936842186350477324) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 990889781804892210) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 9003056064037875679324) (lf 2885787659)) (node (lf 59927477723149) (lf 1080949679992504348) (lf 59927477723149) (lf 59927477723149)) (node (lf 131955422773392) (lf 1044957720237375526) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 8117414150532183326740) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1116999921515298860) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 963864884029063212) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354475983060) (lf 891787497707765768) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315739) (lf 1044925280483311652) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282853224596) (lf 774698304234946576) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905906333) (lf 1117005965339246644) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 891787500258377736) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 115454224400432) (lf 3187075) (lf 3187075))) (node (node (lf 15503646887) (lf 927836086473162776) (lf 15503646887) (lf 15503646887)) (node (lf 5436432397) (lf 122604674187272) (lf 5436432397) (lf 5436432397)) (node (lf 108807751488355205487820840) (lf 936846584397053964) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 8117477222917199183932) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560280145480326545468) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1080958476085461016) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738765) (lf 122606552645644) (lf 6241738765) (lf 6241738765)) (node (lf 136904835915945) (lf 936852081955274764) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 103365704237220) (lf 9297996768450533867548) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618231379) (lf 93464864260138) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 936830091722784788) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 117660831105076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107986125593821334) (lf 1135001672419278892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16644833492) (lf 1044909887320064008) (lf 16644833492) (lf 16644833492)) (node (lf 9298289549712696230074) (lf 8560181053094384680996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10551960966120767406094) (lf 7822194185559232315408) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 138551150084252) (lf 1135023662652096564) (lf 138551150084252) (lf 138551150084252)) (node (lf 12987084341976450596896) (lf 8117504215927661133832) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 936857579513495600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 111057922768964) (lf 1409359877)) (node (lf 57727649128457) (lf 954865381221548056) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 114355585286156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 108858899480588) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672337) (lf 8855211866882985787432) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929206034056162730178) (lf 108858027065412) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 9002956945263654748180) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 14429642887) (lf 14429642887)) (node (lf 991257) (lf 1135001672419442732) (lf 991257) (lf 991257)) (node (lf 1810525) (lf 7748371176069194350600) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 936839987327270950) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830173) (lf 1134986279256490000) (lf 6509830173) (lf 6509830173)) (node (lf 56630151028807) (lf 8265096208204882935862) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876163) (lf 909808493555515404) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 990907372917112880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 7674755370644922777670) (lf 4764803079)) (node (lf 15772000427) (lf 1080987063388209176) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1004411578487455764) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 120953527566348) (lf 1974511) (lf 1974511))) (node (node (lf 82209907429036952849072140) (lf 119859854393368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322978) (lf 8264961092519480180776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262509879364) (lf 1004413780866187334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 801730896981262372) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 79169669234704) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 9150593961442522431532) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 936823494652854280) (lf 8389369941) (lf 8389369941)) (node (lf 2105567) (lf 891806189405896746) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 9150666003643397701648) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 1135039055815114824) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 1098968476816801804) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 945853783786160178) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 9003002010946742485066) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 6862963500321660567580) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 122606553235492) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 945837291111579668) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 837764099630121004) (lf 14161191059) (lf 14161191059)) (node (lf 7852171285) (lf 8855419032465845207080) (lf 7852171285) (lf 7852171285)) (node (lf 16577650899) (lf 127550597431391) (lf 16577650899) (lf 16577650899)) (node (lf 17249018089) (lf 9002812838871671652388) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 9297861653864642740240) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 113254932742196) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 891787497708224520) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 1098976173398310960) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026915284114751620) (lf 927833887449874456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1004384089891045384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 4563795980) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 936852081955340348) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1098981670956924988) (lf 1335429)) (node (lf 57727649128487) (lf 4832264216) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436383245) (lf 122606955347980) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803241) (lf 108856349327372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1946263563) (lf 3473789) (lf 1946263563) (lf 1946263563)) (node (lf 12617883812) (lf 1134992876326420508) (lf 12617883812) (lf 12617883812)) (node (lf 102158438020456222141603906) (lf 14965833776) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 81371108769812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 136347495333923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623157) (lf 8264961094718503436332) (lf 8120623157) (lf 8120623157)) (node (lf 121510733439179) (lf 666607514862911496) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 909817291930681380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 8855211853688846254096) (lf 1826977) (lf 1826977)) (node (lf 1441222253529661472) (lf 1117012562409111604) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 141302345474257) (lf 945830695786921992) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 108858899480624) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 1044949469739221060) (lf 2483134469)) (node (lf 128104447402121) (lf 131948912115736) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 122610311200780) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194667) (lf 990902974870536204) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171595) (lf 1008913528579162128) (lf 1171595) (lf 1171595)) (node (lf 7583703057) (lf 837761893560385576) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056095482002) (lf 114355585286212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1044916484659019796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910025) (lf 1135020368882270286) (lf 1677910025) (lf 1677910025)) (node (lf 33539064487979) (lf 8855364991469339918380) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 747672308155727880) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 846767996659007526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270353) (lf 1008885487811231760) (lf 270353) (lf 270353)) (node (lf 98531217821735768226848834) (lf 9150666024534118629430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 1098959680723648524) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 120953527566384) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 936857581392625734) (lf 11208302727)) (node (lf 15772115115) (lf 1135039055815114776) (lf 15772115115) (lf 15772115115)) (node (lf 5436465169) (lf 81371108990996) (lf 5436465169) (lf 5436465169)) (node (lf 1958119) (lf 6567779561946705330196) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817673) (lf 131954482479128) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094074931) (lf 837761894499958824) (lf 4094074931) (lf 4094074931)) (node (lf 14295916693) (lf 122608834936902) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 909817289648767012) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 981863889643962384) (lf 14698111123) (lf 14698111123)) (node (lf 846779546229620890) (lf 100060390408244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103322218715) (lf 74774038839304) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 93465736675370) (lf 2023663) (lf 2023663))) (node (node (lf 88253503491431971867082756) (lf 85765396856856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 8265123246295321624660) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 936839987327189004) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1098976173398458418) (lf 3162411) (lf 3162411)))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 990906274479308880) (lf 756683911430455428)) (node (lf 59926672416805) (lf 9150359765465805717532) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 1004400584578973734) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541456) (lf 1098959680723877908) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 954870334929666092) (lf 14161240211) (lf 14161240211)) (node (lf 3691405351) (lf 9150666016837537234984) (lf 3691405351) (lf 3691405351)) (node (lf 16577650839) (lf 666607512983797768) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 846766897147379748) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 756683907067609104) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094009373) (lf 131948912115764) (lf 4094009373) (lf 4094009373)) (node (lf 778331) (lf 990866690986770440) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 990895278289027120) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120682653817520134) (lf 1008898681950502936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 1004406080123928584) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781959) (lf 115454224236556) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 103361341325372) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 990900775847247940) (lf 1335431)) (node (lf 3288670245) (lf 136347495333912) (lf 3288670245) (lf 3288670245)) (node (lf 7315628101) (lf 103360468844556) (lf 7315628101) (lf 7315628101)) (node (lf 1117020816129425576) (lf 120952453627916) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3020038157) (lf 3506559) (lf 3020038157) (lf 3020038157)) (node (lf 11409866894) (lf 8265105201110486532124) (lf 11409866894) (lf 11409866894)) (node (lf 102158438020456222074355730) (lf 134155384815664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 8560181044298291658772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558702747780) (lf 138551552344116) (lf 116558702747780) (lf 116558702747780)) (node (lf 3691323417) (lf 8043618180232095678508) (lf 3691323417) (lf 3691323417)) (node (lf 138003407855819) (lf 8559955857719852957704) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 8560235096289913225252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 837748699420852240) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1117024657037197364) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 1044909887589253128) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408145) (lf 990902974870536240) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 115455969345604) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1080977167783411736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858267791) (lf 14966161420) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 945870276460675084) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 107213926793240) (lf 1187857) (lf 1187857)) (node (lf 63225878437907) (lf 963862685005807656) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995624981) (lf 120952655151172) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 8560036937906308562980) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281258) (lf 8265096202707324796972) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241869853) (lf 7305676339897124077576) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 936839989206581286) (lf 1056891) (lf 1056891))) (node (node (lf 15100813469) (lf 8855391997673941401616) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1008922871206674504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 846766893925957644) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 134148204101680) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 990900776921169990) (lf 11208417415)) (node (lf 26941055131685) (lf 756690504137375772) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 1004400584444756004) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 8117306064141126238228) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114359947894926) (lf 878296495806578716) (lf 114359947894926) (lf 114359947894926)) (node (lf 29140480991253) (lf 1116985074618269736) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482325) (lf 122609103372362) (lf 16443482325) (lf 16443482325)) (node (lf 8121131113) (lf 1044925280483147812) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286173) (lf 1134986279256260624) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 1008906378532012084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053766813) (lf 8560090965708674318344) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 8560226092389193351210) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 1080949679992307736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 8855446079352376918102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 846770192460890124) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 909824988512075826) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92368641532038) (lf 3277173) (lf 990907373990936658) (lf 92368641532038)) (node (lf 33538124849165) (lf 85766739230748) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 1004413778718703654) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679251) (lf 8560090972305744085012) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 1008913530458210348) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 94562832252972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711868629) (lf 74770012012552) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 936838887815807012) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 8855193839290336739344) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 981897974504865844) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 7674737322161552801800) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 108856349327408) (lf 17248952545) (lf 17248952545))) (node (node (lf 100616656707719) (lf 94561490010136) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 1004418174752014344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 134148203610124) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 8560181066288524214332) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 936859778536783940) (lf 1597587)) (node (lf 7046766629) (lf 1008906378532012056) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285802479684) (lf 108858027065356) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742795) (lf 936857579513495564) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973579) (lf 774708755769425936) (lf 1140973579) (lf 1140973579)) (node (lf 130853293572238) (lf 774711499716657192) (lf 130853293572238) (lf 130853293572238)) (node (lf 120410819158163) (lf 97863783407666) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 909808495837659156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 1008908582051905594) (lf 5838921751) (lf 5838921751)) (node (lf 3557105689) (lf 954857684640268332) (lf 3557105689) (lf 3557105689)) (node (lf 8191345281055680184474) (lf 738665108900970504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 9003056033251550101540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1318945) (lf 981863889644191760) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 1008906378532159542) (lf 5704851525) (lf 5704851525)) (node (lf 106994141370981130044981282) (lf 81367081844748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 990906273405468720) (lf 3522833) (lf 3522833)))) (node (node (node (lf 90169886703749) (lf 3539291) (lf 1098999263142838340) (lf 90169886703749)) (node (lf 10994736873683535806474) (lf 1117009263874179096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 1004393986301149204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 1098992666072973324) (lf 7449960527) (lf 7449960527))) (node (node (lf 44533509398541) (lf 113262784528408) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619585683) (lf 1116985074618105896) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 7248535620) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 7305676355290286866468) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 774698303697911824) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648923) (lf 9150548925446248644652) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 846751500763267080) (lf 53332555767837) (lf 53332555767837)) (node (lf 14093889000144529899614) (lf 93465736511530) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 319523) (lf 8855419019271705673744) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 1008926169741606984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 936838887815544844) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 9002857882564526833714) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 936859780415881290) (lf 40133852274697)) (node (lf 33538124898341) (lf 8043537106642709839900) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965257) (lf 1004411579561197604) (lf 7583965257) (lf 7583965257)) (node (lf 111225344864161882050265136) (lf 846758097833033748) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5570453523) (lf 1008913530189774888) (lf 5570453523) (lf 5570453523)) (node (lf 4094074901) (lf 8855392010868080934952) (lf 4094074901) (lf 4094074901)) (node (lf 1098999269653364884) (lf 122609640243282) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130793) (lf 801730898189238308) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569869) (lf 7822122127965194256400) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 954865381221548084) (lf 4094124061) (lf 4094124061)) (node (lf 139103053717661) (lf 7674692286165279014920) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056893) (lf 97861098684464) (lf 1056893) (lf 1056893))) (node (node (lf 774711505958748292) (lf 92362466721816) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1044928579017981964) (lf 7449927751) (lf 7449927751)) (node (lf 3277107) (lf 9003056040948131495986) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 1098999263142969436) (lf 5033271307)) (node (lf 90673421238059478307651596) (lf 1116978477548339228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069898670224) (lf 91266713640998) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846332147) (lf 846758101054357524) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980732527781374738436) (lf 107214597963828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617260679318) (lf 981879282806980652) (lf 100617260679318) (lf 100617260679318)) (node (lf 15034138836) (lf 909801896485683208) (lf 15034138836) (lf 15034138836)) (node (lf 16846315707) (lf 90167201792036) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 6715389541134645952528) (lf 270351) (lf 270351)) (node (lf 103916332482716) (lf 981901273039798324) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976450695248) (lf 9002902895471056437256) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3219847) (lf 120952453627952) (lf 3219847) (lf 3219847))) (node (node (lf 8486322021408760414342) (lf 954857684640038936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 1099000913752653832) (lf 6241738821) (lf 6241738821)) (node (lf 108807456308923179341512744) (lf 1098976173398310924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 909830486070214716) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p30581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba28c7c05b0be60f128c6c0b3015e00821d0c3910741462e00885a703c546267348f6f02b237c2849c1512125456e8ad918793ca0c4c561515b8646456a255c39d0955461605590bca307071401d91630b42078a8c0c1c50bd2444400481fea06b12f481a47b38ff61eca8bac1b322e9395672a8ef91ca212dc77d45878ada161a8bfc5e90c2d21fe32186410b751b662b687630b061b64423888110fd45f61928327062a27828bdc04f007201ba71ac401083638d283ccead207e12ec83c51798e861d24395516f872200d40819133074112ae34684aa95972b2c8b750058ede1cb27f8ce81200a12ec7f851779f0a39bc25d8faa895703c425551758ada1dac2c190f7071d45ce1cd862d0b7545c601d804f00dd215e310807d0b3e08fc42b87d58fda1f52565c32306262b2a8b7ca23062227ca8b6c0e7095945ae8af9162a2d3005403751678af215d428051658e8a1cc28b1c04f03fd45862bb8579094d457e2f885ed0ea90aee0e182ba9b6b09cc13e8db49e2b0e7407384aa9caf1bec1a94e559e2a39542598e569e2b130425d8f14a1e31dbc878515d873a12aa8adc311143545662ed80470c0201a48abc85f0f1b21043c65155807201d28a9c3990bce0f028a8c6fb06a9453e0a48178a29b18b40458252a28715742414de1836a035a0f3c1c50bae079a6ebc07d0c42026c8a182409bab375412c8dd704ba383212cd08504b237826eacdd51bca099c6fa4b1784e22c5a8a5c5c30c01452614c91458c9e192c2dd4241838201f41204e2f9c5e451470b84011c8d4516717914507fe386a8a3c3d70b860e828a2c4051c5f38cc71784171c21450e3e78790a283426c8a08313064e2d6a8a0d09b142e0c54506513f807a04326e8c227041a3742699cd331a9e083c6cb513d8cfe1a0c1ab513b880e100c81e48039082200a89cc0dd00660bac25e90cb1053431c08147a590821e92194c5cf037a20a4412886711061f0443a81d506521a6a89bc729226b135c3585133900a1e9e3f687a6a263105c20c8d08a14317cc850512f81fa0582896c75b0dda18c429a87170cc222244458868a25702ac06b51298eba06cc893c371071d44962b6876708de1612891c7cf0f7544862ea8efe8f431f743d0511fa20e1db43aa511d873215ec2bc83c48103020411f511b848a091c1fa47dd91061f7288cc1c5007a0792069c0ad01a5445e88b85cf0b96411288bceff0b8e3c0288ac0f1095d1e263c487fea22700ac0128e12a22317540f1510f8296051c1f8510d8af2049c01081450339442e422910991161eb2883c6f70dea16ea0f1c1c503c542860e390a09f273e8c2008f92a203417c8189101203d417e82f8403080238f282fd05f083638aa882c62907e60fbc00e86fd0b7536066b58d8b08023602881c6f90aae1cc2880c4090802384a220c57b016a110287fc6fd093a148287ecd6b1b16106c68050fb8eda1d5437a86290b7543e687c9031083238f287cc417083a384a837cf370836373a816ce3920de106c81640d58156035287bc7f71097213442550f58de6050c19c50f38e0643c63208754a1df15dc3828754a1db1a3407882c882fb19f42dd86c30d6505ee0bd818902f943ae16d84c501b60412874c5c503a9439e3de8789910a1e22872c6470cdd438e174827903ad438637d8754a1bf1dbc39550dd8442074a86dc77d0ff943662d385a10781435e38584c30d3943560de802f04f6075a869c3430339219643e8864a1a30ba4386869c8f031e0443b869ca19f1b440948302a19b12f406e8104a197173c17581d6a1930414863c7c10f47219c3d150c58db61b843aa50c389b60442860c6450cdd42fe0c6818b053a1d3c18250bd8c8e0a7285dc6f90a41045e2ea81e08223045c006811080f301e4137826d1a1101e667882751a5501de03c800900ed42e630890b78dbe1b9c3aa50b5873642d2339d0b3021919b633687450ce542d6316808b07e542ce07180e1033942c63ee888310e911063288440a12f194414e47358af6194422247338e661d0439a48178396425a405c57b0881201e420880a8efb1df4403481590de205a3e7c8830f9d02e605c881490b71e04414477f8efe216a3efc7810fbd20263bf8808902b00ac0128de68f9322143e447858f0a2052855d0ab1b711f1e44187c6a15f07140f350ad8bba1802855c5d51c3142a6424879b90de1e6a853c1b502e9049e09181270041429609281210041428e37c814b0a41428602d81fea13f1f9444a8886a13b039416446b780d601b401046b18d6e1694358509b863a0c2418d8a22a1333d146ea827b1e7d3d16137826d04ae378275dcdb51db209a475d4dc79e423b6c13a8dc6963309ec1378df6962f09d412d8f448a530da41ad8b17163214a458a509781ca1a0c1645095831606440bc4fe5828e052c1fa4ef188363f92773c18d032605e2704ce091c1a10648044e098836105c70441d3837a074a76ecee71dba3bc41688fbea1271d0412483549dcf0b8416782dd1dcd424617082dd1db53b7616a82e51db9195684886590caa3dc2848cf730cb64032847d089136a42365e08465136126d622e8461089226d2845c31b063a234a844c45f08c611345d95087a10e422401280291b3942268438d0d005e33ba843c027005a00cc678508584fa09cc1338dd4a107099c13982791d75) (ReplayFast.packedGroup 6 0x11a45b846bfa27648ac5cb411f874a1afc08f84e2a46704e42a281a724632114884922d812a058a89dca7f173644ec9168b92a45f11bc15791cea45b15143ae81a7236e0d642318631076a2114424885310aa1c5c39d86ef0cc22d8c15789a5048602ac9138296a2770e1c89d922b870646dc323922984860a64913c1f1228147861c791e1018d489623b922485871bfc16152258cde19043229224858705341618356a44b035c05383f32201488e02f8b70a44311c45b88b7d00be028c061521f81564826121829aa2772e5c89d8386854f29fc5828099134a0a9c6fa513b973618c4904913b243a26941578fa2a43b06e4895513b973618c43ad8a7f0a9648241ac8383243a269415791ef24361fc439d913aa43b46dc1ac847316fa48645c7870502aa02ac121829706ae16240f890ed0a41486e8f791c50cc14866318875b0a9604ec37683e10e2e47dc286489382aa148a3d9c7170f66224a90bc46116e148268fa9209172d485622e8b70a4270afc17f521185522694907c0ab1bc145ae8b583b4a41b0e7c7bd520b836e15742cb52098eee481e2238b71089243045be52058296148a901c63d085548062f983c2a3ff04ec29c91fd8dda14328fdd14d16fa02d414d51f990e61fe48eb91e2a3ef1fb444851f588be2dc28f9c63d16f919960aa87050a45197e33287390cbd47c62a0857ea3df06948f151eda3aa47ae3fb91e99096161a8f3c35923cb069c2a191cea3c71da41c751e18f3a1fda8efcb7123bb06cc8edc76b071e1fdc425845d0b0d4766055829aa3af06ac50b51d58ed60e3a8e9c03b03c9474605591b2a39f1dac1c790f7076947362e98616a397215433151c9881a379a885c16322160ed28e3c63d074a10b28e2c7f910e5470e01d911aa383061409a504787c20e9482351bf874a0f6a8d6c447235946f6223847708e62e5c5be85fb0c7a198a8ddc84b10e146e640d8794a36f2afc1918a16a36b02ac12191b38c8e0a6a8d8c651053546be15582a9172e11dc4d251ad812a032a8d2c5e922c545f642d8800a2d71c5c8acc8531089451e85480c8a277214c38b5139807a446e2ea81e4a20b052c5c750fb809601340ce47b7800e1eda39fc1870e7d1e7e06386610f3e21ca87cc645088501be009806ea1e317348cc50eb81460322874c6450ce1435e01d81de8b071d742a28582a1a312e473050cb8c8e0a62816c0f10d1a0b2a6ebc009002a04526dac7150b8e1c5a565c39b21f5215e0e08856912f071c8d2489587a24562445c1c722d50ca61728328911309a46eb425984e20962442c5c721ad220e2e790d0910343e4816487d881244ea43bc02b228d21be37b90f090db09e46da4867a2fa2b2a426c1bd22710206311808090830e6c88d483d8066432a3fdc1bd21d116161cd910487cf00d487541cf837a073a11fc1c1047d0e561ca83e6876b15b42c243af87260eba15ec393076907be0df81ee83d706fc0f541ed837e07b20eac1bd03a907460de81d083af06f40eb41c383860af215cc1c30571124e1cb849287630e4c1d843b387260eca1dbc393076d123e1cb848e892f0e5c24b4491872e1242286c56f0a1910ae2b9842a8a1715bc28547b58ff61ed23fcc7fb0ff11fae3fd87ea8f3f1fec3cf4187909a061a3d8c84d0f61206642688189043213441047ed909a20f23cec84d0f391f163f687c48f1f1fb43c740079082001a3c9c8410f2520ae420882a90ab21bc436481f90de207a409c86f102520be440882e906b220441a481191022042429c88b111120e644588388fcf222c3f347d791161f5a3c1c8950f0520de44a883690672254419481b912a206a3f2c8950fc9214643388768fc7219c3f147db90fa1f6a3ecc8850fb11ee644187b88ef7220c3bd48259106209239fc8970e7d167e429859e8f7321442cf47b790aa167a0c3c7b7030d1ed63dc81868f071ed40c340078f06001a3bdc77b000d1eb60d3856d0b0a211444587ad0272058444486ef0e2a210c44a87e505b60ce2871c1bd0b8e438a271c57109c510a62b98428884f15cc213442d8ae610b224ac3970929160e2b685828aff15b42bf45818ada16028c1c22b230546061169180a17715dc85d5171845645c28b2c74b22c9458e0e39162a2e707248b9516d873a45b2892c1b12249443e1cd910ea22b1a3488a50d58b96435286cc05121b1045e0e28116a1ff15dc87f50a38aae428a0f2c1c503c9077e0e281de83c307140f044458af6111228ec5770a390fde1cd83f687e30e6c1f843ef87360fba84ec1cb213910fe2bd843e887b15ec21e44438af6110a253c39d094d07fe0e381fe84a7072412942c583960b12164c1cb059112be1ce84ae89530e7425443c387320f0a279c57909e50b360e582cc858f072c16342cb83960b2a1e2c39907890f061cc83c0877b0e641de43bf87320efa1f9c39b07e50fd61cd83f4895b0e7425645258aee1492290c5770a41147e2bb851e8a4715dc2914fe587363f922cbc5750b2d463e1cc918ea2c30e748b0514d839245328d5c5d7223143b60e590eca353036c15d87a10209469e42387a991021ea28d2c1ff0bda0a6a8d1c0ab00dd468601a83a0a267041489983a0a33f16b435747e191021f828cec6470cd5466e121834ea3331a6c1d0880310f1465e06d916ea32b136408851938f4a21e28c8c5f10bd2)) (q (ReplayFast.packedGroup 6 0x2d8c8e0c243051546e636487548d0f1a1c3aa4f97813e37c47cb817aa36f025c582513b807a42ba882d1eb22513e5e29d852b170a2e3c26790a28f5f1dfc3de45df8292177a3cbc09713491ce639c8419080e3de239ccf7f08063e5a178d10502f10ab637c854f0e6104de09b8a7f134a027c48a8911055a2e5c2388b7d0e720aa455f87831736152c17847838c8e1ddc2ba919d0c1618148838731200a1d542ac867d0d650bc64d28a7f026e0ab45cb847116fa1ce432382a3160a0aa455f80a30ae602540d182f124522d8a178c37302721bbc89d87ab0fca1e0c19c833b05e208f45ad81f105311ce64d280a3013e29fc04a81a3018e1e543cb879b103644243fa87af16c60d7c89d838f0e7210ac2028f728f5f068c04f80a3012a031c3cd87f50fd62e6c3ca881b0f5e1ce431d91e106de2c148d6c2432412064c8a8513b82720d7c0b147eb86e61d7c1c742ada35a025404f82af03460dbc1af8373160a2d8c5cd824322a2064c904863b0ca22df405187af2372031a09bca7f1726150c4d28095026e2afc15682a90c8e1faa6dac84710af20441ed483f86ce48ca156c137157e29fc5c98543134a02545cb847f055a19443f5413794fe2e4c2a189a5012a068c04f89151222120c3b583b50c8e1fac1518b05026e2e6c3b7919d0c161814883847b200a15ec05a8755053619f412385ba826f2c1442291090346027c1b9923302c62d8c09b813b04862e3c38283548fd7068c3b583b510921e6c8e780c706de0d7c04e8b0524122d8a2efc2432412142e3a5835489171bbc19d42a796fa2dc42a8855b171e0fc48e08b84814306cc3b58586813f028404f9243236d02864d29217014104fe3af84208143269404f80a10eee04fc1534421871e1c5c42987f0854f439404f413f835e027c153847116fa028c09f84210e721d7c5cd837d160a0a8c04b80c70f2a206c215842987be0f845c786f9240910861ac809f08e22df40518141160a46dc48a89110c8e45040f8827f05321b3c3658283048e16ec3058234828306bc151809723c104fe04f847116fa028c5b881af054e0d64489890f0a4e15742a8855b17362e3c5c2875f0dda0f841cf8091071e0a8c582837716c6050c91f883b107e20dc40a881f0fd6221c20f8421085610a419d83390e2a36d42ef867910ad02461cf83e10dda028c3fb87f10fda208440c88530a1a142c2158429084236d40a0813f091618fc2ef83a901221eda3fdc813109102864d28b9301420a8c582809f0c8e46dc48a89110ff5285e05a847a8ff745040f8827f05321d0c36786cb048e479c8ce47d7a1ca0ad63a1827f22810a061178d0084ff07c418280b9832e42f2050c35923bd027e5cb91f5172e46dc48a8911013e2694912809f134a0a9c89d8b9706b21da4050837d0ee22c14905863508e62df431e80b881432e5c3b48359173618c405080b9a3f21982050cb97173618c404f89a5227618f45be84731f45027e5cb82af172e0a9c8db820106b2244c4878a1706f60df45b18b050ed206bc31a809723c647843fb87ef0fe21fd404e81830142027c051879d0fca1f5c42a8b7d019609fc14086610cbe194405c823d0ff61cec14f87bb067207c43bd82b516b5285e50b9223054e44ec0d78359172e478c3fb879d173618c43fa88550eb6198431e8b7d0fe2214c39d87170a4e151c5c28535171e052c05a81b7236e245448880cb012e05d4582810b2469032602f80c8a2772e5c153835917261d9c89d924706f60df458281b3054a478c8e787f50a4e215431a852b0cc22e3c31d863d0df2052c8fd8522a48f2e6c5c98b9706b215040d9922f134a06cc8db8359122a24448e79225854a48dc58251e78c1616ea449c30522811ebe37d88928d7f0f7c21542a78d7e479c5c98771054e47d49038b96854f1afc15391e717261dc40dc87af244a2e5a3d7c7af160a1afc15391e717261dc45b881b90c6a491c2cb8559170a0e7c8185247854e479c5c987af160a18d453f835908e62df431e82a524371da490d51e7a42a0a9c8db91e7248b2e5c921c0ab244e42f28f3c7af160a0a948f35241852e0a743258252854f269490b87af160a269415182a7172e1afc9208b9314fe1ebc58289a50126068c1ac8ded08e22df405180c70f2a1e6c40d87f506fe0e3c37d8739112710ac1ef83e1171e153c44942a78f5e2c1431a82a6a483269423289a50f5e2c1415191e6a46304e40b19109108a16028f3d1e714fd48863e28804a3830e7c80fc3e1203d1ebe8db87af247226923d7c6bf23821dbc9039231172615d435f91c10ede29fc0d2837916c646dc1ac89151222191c872919d0c16181488387550f5e149c2a485370e562e145c7867d0b76091c14d8299032607c485d84990da51ebe04a813902c61ebc3cd9221142d48fe37983e10a1948f623890e4a463119435f837916c629fc2a1876b14fe04e40d2835924620ed28e0d1c1247746dc91cc915122248de0559141246a07c403681d9046548d68a081f1052e0a74122874f245b429418251c1972e29fc35f837916c604e40d28359134a0abc8f787f70f6248b48e0846d16e1470653f82af23de1fdc3ce87f30f5206948d691c0a45b149c91651c194fe3e7c50b9223019603240ad91c0a35b0abc8f787f70f3a06948d68b7100be285a35fc6bf070d48ae3828524a277) (ReplayFast.packedGroup 6 0x52432f479f8ece06c43cf51f3816607ec14e51cfa39e053c16251eb88fa3ff63288ffca39f43b48e782c6a3bf18ac12951dd88fa165a8ebc6ed0e2d473e3458520a37b00e403851b582420bfa8d8c297049a42928d7c2bf231905160a2810902e945668ac8714a33712bc26f516b8eba45aa892d18d053944161ce839b0a3d3ff605a829c9f3f11048a6809e9047005408647b58f6a208a5cdc14f03392e5e3a18745157d1ece09c86ef0f66058a3d6c5450f592e4e122829a970b07c414c82970e9e245255fc1f114ff0a7448ac1970609244609e8338813f02d48d84091813e2e5c4888b930eee481c0484911a42a02423f0d0b302250bc6381824b06a90a9e01c90fb0041027e8fa8091812229fc3f09211157e0bc40da809f122a244406a80d700da01ac0c98ee7014e02b4010817302120a9c2834b7d829615440bc4b718366473a582c0e5022529fe17887e1036a024404f89151222378406a8193014e02a40b98039004204245b847e185e229fc3f08b0505420a949228abe8fc30bc45cd8a7f01221e5c3f08b9696e32e14048920d16e129fe53f8b7c9f273e4c7bd4a7f94fe02446f6815f02b2399404891951f3d3e962d185b30d653e5e2eb81e0973729fc5cd83730122027c5c7d0031c0e106c7f347e1922a244415587e096fb024404f8f6c96c720e442249a5871e058c17bc7b10fed0bc64d282f105ed244e91083a08f3f18f4051879e85ef024458282a3012e37b2178c9a501220bc417b9211055e2afc5cb80910fad10a67d18f9f082e3dea17bc09105ee2e4c21488738ee2482a214c1b70122027c7b68b9b06c22d8c8a7855b0d623e943868fa285ef02446f6809f1eda245448882f716c60d845cd8797172e10a420c8f7a885302447cf91250aae210c5c788370de6050c91f850d16fa0f7c22042f1934a29fc17882af172e02443cb842917351e5e3b790e48853027c1b980951c0d0bc64d2809114fe02546f6409185e202442148797160a02ac85e82a1244e2afa3f0d237157d10a604882f108ee2e4c0d9809105e211dc5c9809f122a24442148b050fc229fc439837106ba2e6c5b181491cae454412680ab122642f25adc1fb057e0082489c1b502e6034401c80e5009e0082439c09105e22dc423b91dd17251f862a1836f239d10a604882f108ee2e4c04f8915122210a453f91eb239e02ac8da90bd246e2d8c55f836106222e6c5ad876f03fa467414785d50c2d10a604882f108ee2e4c2a191cf06be46d45b142f181222e5c21482f1235e2afc15292391609177e14b822b050910a68eb8b970ed20244178847316fa18f40dc809f08522c1431a866110e61fe48f1836f06ba29fc5b1919b229d10a604880ab05e211cc5be81b9172e027c4898a7f0bbe2d8c3f08b9b0aba3e5c0bc8429221e37aa489cb970ed20244178847316fa2dc404f8913157e17ec8de88730ff2478c3f5835f17362d8c90f82430c9e454430c815502a22e3c1f883e11f31051e0a281470d6d0bc61788b97054a2c141558abf122748e4048465f84864542245c23d028304e40a042f1972606cc0488b971726122c53f81b50ece027c48a89110f2e2c1431a910517360bc4330865f0c7618f45be857b015a0a6c5b885fb23ba2afc1ae8b6302921bec126819d06a603a435b80d085e302440da887110960bc41da4797a47602423c1c145028e0082178c09f05e1122e2a191cf06be0dbc5b18b05013e4702178c5270a560bc20a0c367091504de0a49150812304dc4d2809f122a24440488141036e0aa415782a3157e2e5c582878308e22e6c2c48b7d013e245448882f702f22d8c0a5910f06c22e3c29a83e11ff905060a089a501220a8c58282a9157e027c15a828f08f608b405a90bc85ef177c0c682f6856b0ad48ce4141812226941578b96818f1d7c1b881408123024458280c7026e1e5c48951b789b6044a8cdcb97160a027c2ae8b9b0c6a44161b88f729227027c0db8de506ba0dc45b18b9b0aba453a420c0e7099e044a048c0c7108211c45be8b71026e06dc4d2809f012205e47cb910f121f37c46f383ff1bd5024604f81b7035e24544888913121e149c2a8855b0aba2e3c5c28b9b0ebe0bdc5b1836101220e3a7cbc1b702f2443c39c4841818e04dc4d28b9710823e5c5cd855d1be2379c20b8df49f2f1da40d7809f0c623e5c2ef8b6306c23dca7cbc09d016a47cc3cf4841934a06bc5cb809f018e04dc0db891512220bdc5b187e117361574773817902961ce4887884123611f863b4809f0c621bbc1b084210a4e14d417842f78292466c12185df02e60394142803d2319031e09b8b93090646dc8ef89a5160a027c3b581af18223794882835d17362d8c3b781490df6395c1598f970a4e0ed442388490fc21e6c063809d030a42f432381e90eaa1ae417d82f716b547ae04f85410a562e6c5c7876f2205477e8db8b93013e04dc241876b134a06bc6088de51f2e149c1da884923be1e6c5cd80c70ede02748ce828f217a1754116917e9f2f3e5c6f88541173546de4d291eb236d44163b59104a3d7027c09b8483172626940d7864723d605ec7739209217a2d8c8fc8b9b0ede1ccc147866b23f708b48d551f98a820d847b751eb9726027c3b58527076a473c421883723be2e6c2ab8b8f0516090c5b186f30286143420491e788063e0a8efc09f06c2))) (q (q (ReplayFast.packedGroup 6 0x30cc2038c510412319c9998cdf265a322c66d8c4b0aee15ec1f7861d0b46330401882410ffa0e8420c84b919ca33b42b2932e8483070412082552275321600d81148f2719dc34d4209880e30cc642879318a2312c104933319bd312e2bc857b0bba176c98a420984124cb462585c5037a15dc2bd82410c3a0fba104c07d265a312c01785c50aee15ec3c887bb03a64374100820917fa320401c917b016e026c0ab83f100360432120c3970f9e1ee4120867b0cee0cb4650934719d9336e9918ccf079233023c9c7930836323a642c407265a1e4c6424c4b84f609846454793880e1d4c3a385750af619ac3c98c51082a11e462547938f26336c94bc41b083a32e266dcce5083233023c9c7530e8e19ac61984d918921efc43287c30f2609b401785c50aea15dc2bd83f10ac615841f7807b02ae1c2430e809b016e02fc23f929719b5312601785c504da086c0e949b78af215dc4db4407880e31244dfc4d9267526ee0b88562936f26dc4df8487137543762e290dca6a717140e95315999e463c640456582e215d42bb84dd0ac9334e2699314989331242048c50880f334c20c8406a6a315e42bd85dd0bb631dc8c78cc68f6b1ed42154407880e32b29a7c5790af617742ed934d98ea463c654534b8436323a9a4c04f00e9334e66984031971332e2bc857b0bba176c63d918f199546ee8dd8660a68f1a0c9a2c0e505954d0e2eb9341807642ba65ec7290ac10ece02485e1076530ce6198cbca67f1d4c3a385750af619ac23c533d89624cee2ba93398af213fa99bc6e90a094c9e0ab9326a23b014488e53358af215ec98553338af215dc2bd83f107de006c2d984aea6630d5c1c1532f851633a2996c5770af6022c31683f68acb1ca42b2532b8d060b2a994c7290acd4c9e3848566a64b15e42bb9312a64715e42bb857b077a0efc2d5801307ed4c8619e837ea63f15d42bc8504a63b0c141634ce9807a079a619cc33083633a28e5d1cb0fe94c6e2bc85770cea19dc61580e7095d4c6636a8500a62b15e42bb9314a27f039489f53178d02458298ac0e709514c4e1ce9114a6230bac0ea530f8daa1412986cc21231e302a985c051077d4c262e185790af6452c610918f1816177430083d7077e01445f2490f8e0a05541aa44218ebe1bb421047398e72243a983c1c7038a08d2900c05b240143863b790e0a56703ac9595305844e4a7a981c04903d920f613d883ca603098469e52ff865a0e0a97ed0c921a94bee19e82528a3b1be428e52f98c5a0fd23d7c7af03a54bde1be828ea5eb162423c52f38a0e4bac3b98754a5e315840a5856aa5df15842b592ed82961492975c5070d8a13fa974c33d05954b9e2ed83d1008e0eca958c69b0daa4ac2972c62104d20902958c67701ba4ac424952e3837a20b441287c510ea20f431b869ca5c316242b052df9052435296ec6d120c94b6e2d185a1085e0f0496cc01307e5186e1bd861aa5af00bc0148cfaa5ab07540f792d38f921ef28b6c50f22d94b460e183e706ce1a72967c7dd0f7526960d289a4a59b2bd41af8a648f43036c01a81030f420aea965c13107ae45ba964c58901ad4b1e0988064a58b1b5c34d52c384f6074a8abc06722ae17fa960c04f23794afe340915ca57b0c4c4bf52bb86260c9c5d152b98dca184295bc4d725211e263c483a0a56b0b940ea52b3899a4572047c08f0ef54ac62708502a4d7143c2534aada4d62ab28cbc4c5232d4a9601b92a503a94abe0238068a55b1ba493452ab8b661aba954c68101ce13548ae52a78012005408952a58f7a1dfc8a5491392260752951c047026201a2950c58909054a7e32b85fea53b18843dc4bb38b560fca4dac0dd0cee124a4d5c9ab136a2ecc22789ae85ef0bdc0b0529b885e42d21d7c5db075d4a6602883c2a52f195c31c52958b1213fa949c7c110a21a62948c5890a0d4a3e4328638a51b0c4c58951938206464c34d528b8d060b1a944c35f16c94a1e00d8112a4e749cc0ea52858ba61aca941ca7506c22a02940c3d10bb6011c15e50c78066040c86381d4a2970f242ed914aa4ff139478a527d89ca49ee2f383c2a4f319ec06f8492a4ef039c0894b4f969e0c4c507527583ae49ce34d927190a21f02937c00d03c949b6340916ca4d70c4418989dea4d31b5c04852678076175c0f250f988ea43e2932c769035e0abc8f05221a442074a931c5ad0782497a930c1c9038e0a6292fc4a509e5497624383e10a62418292dc7730c1e19aa343c68b0d0d1c5e3778716a4b3162423d4b93804246345c952578066073a0b1c0950346058a92ac6a30d564512929c29b053a091c0fa85baa4a31d0c3a7866aa49f00a410e85cf05ca493603490e703a9492e0aa87050a41492605380a90041491e1bc9150a48b1dac91dc1b108d6161a91ccf8d07963e0291bc21d1dad1ece1b387b2a46b48d413d82751dad48d66f9826f1b8548ce78e8fb304da3922832c12909e503be717887d2046106c83240eb81de03ac0ce52298c6a18c45a6522589321412911ca0b0c62281a90bc6370c6a293a90ac00b002601d2908c149033948362a88596a41705241aa52078e8219ba8fcc651016a110a8facec91bca098479d47e782d642ca19dc33b0fce1fc209bc37b026d47560d991d49357112c232845d1355453e0a48e568c3715740db914e8c3318642d0861a8cbf) (ReplayFast.packedGroup 6 0x13147544c639902318c63683d118f5318e6408c631ad60f346b84c81991631b46408c7a9917318c6b34c8198da0f648094c7b98d640ba636c3d518d931e62ee81ec98ef31dc16c82d71d3531de73a82eb1fa931d663a8fdf05d639da63ac2d905ae3ac2636c3d707964132635c3d9079e4062631cc631b120f246bb4c6387a60f1c6bd4c558462470a61dc687059530ae2bd80ad033930660e383990be6441a605c4cd20c9230e46188c50b752fe60d281af035624ea5f7c1b3035629225cec62d0116155c1fa4b9b8c9216ea4dbc6330eb6198244ac0890a260fd2431c7450e961caa3ffc577173505860d381608f4f0c541898a488f1719e415d448d8792468207fc48d01fe330234bc6830d5d041601990c903a903fe2468c1d091a1e9c07f8c5d0b8a1a5c99e8033048232d43c581d30f861e9406e85750af20b8c082815b09fe135c65c478b84de323a07fc5f7031e4cf43d3848d04820c2c4898cb501ba2f845f983d1004e04c4951878b0f4603fc60e815b1972135c44a47a7891a0c2c3d38be117e6089c64747a7891a4d2c62e448d922617dc2e183c910c612343ff821f0f4e31646038209005a056499e80dd05be44ca3d3c22912260f242e1830b0bee063c99e803501ba1e9a3ffc48d10c6244c1e485c3061617dc4db818f267a00d406e8c2b0f4f0e8440287a717c22fbc3ff8be4936f1234431869712260f242e1933d006a03741d088050f4e1f1418b8c59180e1ffe16f8b9c8d2f17dc4db448d8bee26dc5fc869710c6244c1e485c3091a4cf401a80dd074220143ff87a70f8a1dfc18b8601181630624dbc5750af226dc6254c2b8056244c1e485c3267a30863c492a297f31a5c43189130792170c185848d0bee063c5f0933d006a03741d088050ffe1e9c3c7877f254618045f286d5226e2fe40ad8c1981fe0c840824697861608941148697043e218c48983c90b8617dc6038209005a4cf406e83a1100a1e9c60580ff063e0412605c5750aee055c9948c0702b6318a5cec1590209218e1208c2b0bee082401689130792170c99e83a1100a1f143c7830b10c6087c1148c6117c22fda431c02d25462fdc18b8be118c11a5e5f08bec862f0b8c0ea430b8bee0c2c1048c0a8617244c99e8c2118ea170c1e48c6b0d2e320c4318675062e45bc18586d50d66175c1718c548617308463a85c3267a244c1e4831722de31ac2fb8c1907421ffc3bf914b03321d44182830b17390c5e635933d122631d41e485f71832170c1d087ff0efe06643a88c3b22ce1b548a58305062e2d4261dcc6b267a244c63a83c90bee30642e183a10ffe1dfc8b386d5063e452a431d33d122631d41e485f71832170c1d087fd10c631dc2008c808d2f31ac99e891318ea0f242fb8c190b860e844008851187631e42ba85790cee31b438493190d2d31b663585750aee15846368c7a98d7320461d8c79267a244c63a83c90bee30642e183a10ffa31b463d84d7190619dc431840118ed218e4898393091a4cb46358863190131b6640841d181530ee99e89130bee31d42e18c19079231d42bc8577073a445463785751876133464182db0cf24c3c8cc4c3b98ea15e42bb839d222a31bc2ba84fd262e458436a8c830cea0b6c8cc4c218af215dc06e80db18f24c4c6374c19806a00dc0c78c54982b090c9234895912a16fc660489597e6009c8b3822902621b5444a4bf997f22d4e01392a29227244c2e18c0e922730542bd85791832463c6078391267612c44898b5310ee1ffc3bf83d7091a4c146364c19981e0e4499d84b112262d4c43b87ff0efe0f5c2468c15260a324260ac5790af64c52607c5790af64d32489d335181e16ac2bb857b12260fbc6638403195130461739268981f4474654911d1226106c6674c03897a1a6a5fac6e901212fae574845115b52f86115926697bf00ec9a44b55a4e20752246c75303360a6c99693510e8e15d42bc87510bee141427f86e909ae12349a74b538af215ec5fa918f17d526de26d84fe922715e42bd930c8f0f1f1c3c348f9806e244a430c2d105ba3262246c3ff19951226022924c831f2184104818f18050af60b88110831f30cc61b85bf19a630ac1cb81990ea2063c1828c0b037e177410982bd18761b5c98d8c1d261221643dc88630c3e303c9968c24857b334c61585790aee13742b288171832305416782ef16aa2d4c2438b50831f15ec2bc918f184230dc61987530e8e1d4460882250cd6195c0c7822b23561ba461d86d715dd063e60886570bb616fc6698c2b072e066c0c78be501a2011c1e8930510b21df415e848910c6136460789b7265a0e241518c251832187c14188f90f7112266698c2b0aee19dc61d848d091213745e84863838216fc94e4861841230cc3a687470af206542bd8c4b17be1c243958731235633a4141820104aa491c6078c3718224d1c31085bf0cae305431c886110c61f1c3bf8be11816463c1158c2117ca176c1e8930497c3177417781ea97bf312c1048be117bd3146141829a97c32f8467484db0ea6066c0c7819502220a6c141817897c330ec617870b186d2f7e1048c330ea61d1c3358c1117be2f846174bdf8aee31445ef4be198222f84628c657186d2f862ba852b17c1312e1048c028483133498b42098412090420d8c44880f134498b4241841226fc94b4209986608242e18cc08413)) (q (ReplayFast.packedGroup 6 0x25dc2de90d71b66471c14982251b62177478890d92736012463c87c710b2471c9cf93910bfd3c460558f1101ae4e8e85f8ac89d6f08941058eb69aef22249d18d77274e17541498db2a74f35dc3a2874f0476175c3749226a7474e8c4bb931503724e229d1c0d512ee35dc1498db30baa4e8a187d3a706420c3c51053a7975e0c3452647a1898a0bbc33c87a0a74b162477a53a3a716318c762c05b0ca2322a564cac906122af268dc2230416346a577c2a115dd36ce6d98ec4a15709d48554ee19e16394c16d8ee0a7170a949c553a18546271a9ced39d1dfd4e468e393910cae42d4787ceff1b8a100c787539fa736471c1e49371273b09d46dc539b9b764e6613a8f089b633ae413a8db092ef0a944bb52c3a5863bfc2078dc4a72f3c4c13a8dbea7270a949c9539582aa0d5a5e3c637178d3bd677a8f0f1dfe0ffc78c539385422b525f5cbeb15a94e468e386571d8b3b1412d8dc49b6709d412e8db29e0734947818ef6a6531d2c3a29328a6bf064c9af8296a71f35fc6cc83c91ae946c602c84ed07850cfe19f82caa35f46bc0cb91b0a35f1d4c3a7819d235e0c1a9c6c2a313454e2e15189b092ef0a8c1508976a70b195c8184eaf9d5e4e129c4c65108f14e1e1cf901a9d633a346368eb09d5f196c32c8eaea70b3a8c32b8ea0a70706e423c537f89fe12b42794889911249b298dd31b154d4d76027804d060d2c4e0d6858691134d74777937f111216943a793790c1a08bc9a68b13170a0c14180833d27030484165537f9dde4d7444493790c1a4dee913823296270c741848b1291134de49be937f046a4dec91386571b8602dc11a87450e9e1ba43528381070e3bf41968157006222241498ec2a6ff3c4411d90d926e34dc478e537d95ee0c6c4fd537ba6960c6c9a7537985564d6654c831b26b1434e3a9865122a6004c05980592482434c14b536b8ea6004c87d936b25954dde3188b269e234ddc32c8f10a6ef3c7432d8f12a6eb16243955373881210aa9b8cf0907923bfa9b7c3cb1df94db621a805b07814dae1a19240a6d313d41de52b3855e260a788c6571e21215e00592b28233017418a89fd13f20c1408c812914021aec407481d90ae20729b3cd2d07963c2a781c3cb1e05203e1d291bf09c620cc4075365864e2c929b1c31513f11fee3fd8586a6bf0d0c0439240a6bb17542eb935d26be4d8618e89f6a6bf0c843a787450dd24d329aec5d50bae1d3c3a286e914121d3c3a286e926b70c6c0485359855627729abc321269d4d563188b06a6a30e94271534f855e24fa9a6c091064e27da9a5c2af12f9261e1578986a667065c068532f87a20f5c80d53298ab21caa991c1f121354c2680782af063a25f2807c2af13213ef671e80bb1b1534ce1138d329ddf3bbc93487450e9e175c2ea86e9054a4bf2777cfbd1dde403c98483891dda4c6c5538b4b8c1a2d2a98dc31916054c660f88304a6130e243a2874b1dda174c39686312612183498c500f8e8a1d2c3a785d70baa1cb4374931b1697403c5a5531b8bae1d3c3a285d50dd218c498ccb4d063a2c1a535c0fb14d54c5e21890b4a62b02ac0684f0d89ae141a77acf0d1df6101477a4f0d8802105c786530d80a2454a984c2ab15554c1615782ab12d13bbe7de83891ddd4b2e05582969ddf40342ea8eee9f7b3ef496593050bae49a2982cfbd0bee1d3c3a286e90cae4bf697e831d0636293297ec09125bf0c9c50a52d78c6e2e62965c65724db2c0c18d8a06a01f0c745814fbd9f7a175c96b4fbda5964b5c3a2874b0e5a49b42fb874f0e8a1ba42d385a50e96403c36b822515de077404882d505ce3ef473f80e5268a0b24640802102a209341aa4aef854a2bba965d2cb25af0e2477752cb8e8a17dc3a785d70dd20e249654af595ea2c6e1b6835b16354b2e80786d7258b024418d8a089c0b38142008e009b7b36f477a84091b7136f620d84011b794b0e20684151b714a8e9518feea567004c03852a58312064c068506ba08a41ac2018e4a95eb2c1c1b08af4a54738342018ffea53b06d40b952978792380a936c2a524d949fe02883c0838719e406d81c2a4db0dc41b48b98a4d349a413982711b8949a66db82751ddd436621a90d8a4c700f40ef525f8156494e0da80d0a49b036c3c55247805e4bf291fc02f25bd48de2e192ca848309049594b93a4c22e4a91ad14524a5481e3a5920696b7072c5ad51e1835e4782919c5c1258948be2df9304a41b170c95251c7a46a48ca3cfc45b0f3d1eb61b287ac98d70f5463551c3805e4b0a18bc033062d12362e1848c907b06f441e5199828648fa8c7c453238d45ee0d8922e9fbf09a47ef4c81824a3202605c6d11815458601b92d6a2671b2492f511d899e49fa32fc3790cbd44560db920c8fd706943f54b7d836e2df243bc39110ed02060e0808099bf00ec66f50f981ea063a26ac4d524d9428e05690f898fb15dc851430b861631f286ec1890326035a864c38120cb0e1c0a48356a033085c1128d289fbf01f4310823e9fab143c1fa4115807a05c408a4ea9a166045274dc039022535ee2f185e50ea935de11985d5047133b6121890e99bf08c48884cdb82961482667c2e305ce34b2665c059077d331e0c8818b02e9328600a812324c5324631283f6991717ac1e049c388ba118422f89c2990307dc1824c7b844608a491b4c6d897e) (ReplayFast.packedGroup 6 0x344005818b24820b041835359855e262244fc2af113d4d5e1898b08a51b0c9c94648fb83960e7434685ba91ef0a4c11c48f583e242fa45ac8b5116e16ea475c8fb11fa16ea474c8e911d616ea477c8f511ee16ea476c8ed11de16ea98dc821231d4c1634186e8a607191c969d37926353c1e9b78f06a58b07240e392ca94d729ac4fb89ff01fa2732450c7290d61227e450889f0b7540661119018a44b1d143a59374a3e31d748f8512381ca136408a41198c8e0462869c0fb14b542ae1d29012a0df151c34a871aa09b0c9c9ad500f899614927a2c5051e8a141a7dec31b15313d5e18d8af69ea30c9c9b04f4589324b7279bc589207936ce7a28db28847151c1cf84229e2319147884f359336112c4d04f1f8c8a11ea788c47b0cd929a604a8a689a7b04a41834a959a7a2a5453e4d3d81ee03e45c14a9581f62a52535cd3d14d6299269ec0f701f22bea63ac1f104692e8663a8ba11a7a3c7a770ce3b0dae38fa6e9cd011c760f5c7094d3d85b60bac7714d398542281a63bc2a116052ebe1938313175d2f1608e8b8a8d7706d461544e3823a0e9435d84e28b0f1d9c2c34ba198ea3962435cc771dc117fe1d28e8287530f5c1e88ef2852b3c446c54257815a06e423980d6823316a479a85ff023209b412b826f039a0a541d4823505263d121d4c5a10ca207345d0927f040216f42e9822f1ba6392c1d4886a974308ec119860d052607c469c8ba1062a2f1269cc5a11a7a34e47a78f5907964db47aa4f35854a04625a5c3470339046608c926c965f03b40ce4119823216a414a860d0bfe073411a81f1047e27e4596c30913ed08fe18d831315e504662d482950bfe073408c92270469046608c936513f504662d48295047e04642298b2d064e19445984b2d8ca227f208cd2c5045e17dc3a783270ca2046258ed2250a0d26c667d8d73081235a211fc5a9047e4c540c6865117d5263e4c7845308d21944596498f9642115c3288b1c876f17841db476182aa053425643a9806e00bc70d423f8ca217fc14a823f039a0ea4137826d0ec121ae71382e515be4b4c0ea47618b42386c3b0847d1c791d863b0807924fe389c1e3938a8ec30f5406089b08c5f04a418243a98bfe0a5411f8b4b08fa17fc14a862f047e263c5918b2f08aa073443582350b4249fc59182010b7a0a4c0f88b111e6a470c3dd87bd0f9e1f1c3bf8fdf07521d847a84f359c3e38ec1e48e1290d70a542ff81cd047518be11f898f16462cbc22a847d0c5d1d8618a85db0bf918be2d090711f7a49fc82783c92061109e26c82bc8753168493f904d1fbe3d5c1498adf1e6908fe152823e874f00dc0ea423f8ca24a3c11f82010b7a16849598adb24fe109c3b0860d045e403c1d391c30f761f1c1d4862f08fa41bc79843a98ca22b6c23e841b20250e9e3288adb25664a3c43583a9074e3cdc85581ec9e6f11f46e7486b8ca22b6c23e8e1e8ec3109c32b85a1047e194493f8adb25664a3c10085bd10d61d848e187bb0f8e11f479a862f20991d8632b865115b61d82435c6570ca22b6c100829322451d8623e8e3a884f08fc3288adb2566017410085bd0c76109c2fb860d045e403c3b0865d10d620441ed8f3721571f1c3dd935703a13cde3288adb25664a3c317847d1e6d2b2600a8070884f168411f865124fe2b6c959847d084d18be1d483a703d9109e85590710792413a11fc1cd047e09bc7a2826d12ee01e41498651046e386c9c583d5079638f471384810b2a434a11fc6510402168c2de92b315b645840e987bb0f9e109c23e862f220242d41f9807b015e08fc5648296884f4c0c306900f0ec217dc3288adb25664a3c31d865d10e2208423e8e3d1b1640c420183cb084d4c0e3288adb256608040e685bd046e0a4c9818657224711f471d8f572386448c7ef53038ca2073411b81f3191611f46c5907107a2413a947c2af130944867248d0907a2389a69cc3d51e9d1d8e23587631a712b26328829303e6322c56450599b2e41041e5905895b72b6c58e845b130543661bd8730a15740c432d9040a1534a3c3df4f11a0620f2c8274d398362161c573d0a901852b7e2f0930295b711b4229898495933d247a883cb1a7125fe157897e954f41a4724840320810cfe076833e852b224c2ff874b154e09bc7a2826d12ee0a4c14a865126be374c85a82031c660a9456d83e115ce148c328939317d62b242a68adf073e386a5f5c0d127060352571c55d0e6120e641c87f095932b6c3a98beb1c7a43640678e27033a0e94571812915912a9e2ff821726b22a9a777c03303a535de293873092ef09ac137826d1c19224e4bb9305154e0aa44c747ad8eba1eb2444c3c101660a5a2ffc8891aee3bbc2ff8f112156448411788931b6619449c090b527494e064448eef1aee17fc78890ab224208bc9c48893a24218343a78892a6d7138428251219b660a4c11a50ab91123bbc6bb85ff1e2236cc3288293046a4c349c5939b21560f1c23e9396a15717dc85591209e231d143a785d70baa00ec11586e922824d7c7884893a256062c44951af8a0e141426584f29e23169c2d2874f217e0c148d79381060136c6152830f271931e60a686b68bff35dc4448eef0e9e25dc05585ff0baa36cc1498db1041631e4067936b00ea002c920833d06020a945644c799b62082c4bb80ab01ae0a949d145ff8ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x358c6ad83d31abd4e1e9c383d907ae3f9a9c3cfed07aa400267accf504c633c27adc2611eb54c0668493011a552cbe0e58b2ea70700d426290f0a70336e41e58dbaa4531a34914537d806634429bcc5c9222d3e1e1e58f86a6c73e0c7c783cb1a9d4a369cb826f1c7a09b49cb51f59da209ec6f6425f84be47d2841cdb3046d3e361fd840d1ef13cfe79f93791f020f1c7c64f3f9ef63e1c1e48fa084bf420c79f825f1db13cee79d82691ee5421613290851e7d48c60d39230a3971da48e591eea1134a349b18a089eb338f480182651eb12f0607584a8975b42245e047a78f4e2eb41938a1e9d4b3a9425c8e8a8cc31da433050d1a1a2399a9bcc3cd07a63dda9bac1ab02692eae5d58313148d38961e58e24a37746ec2c0536f836647b63b591eca1ef43dc8ea536d848a0a229b2c1b3035606944ea449b8a0e126c2825361848605241bb8354a3ef14d48fb535f835606944ec53598b1244aa907c479241d4cce073868e975b1e9c5d6532986fa440a984c62508620fba717c5530e552c46159833490fb06c458840ef9c5e03bc43e841d0832409a8fbc75f06c246648fb871696230254588530583b60a3a981d02d25b94b3602481eea56713642834b298c621c5a0a0cb29028148162a89204a51f15643984b2f965e0082573cae7076948a607884aca3d3153c39551a7a34e0c6c18e8954a34f02441938940a0a340cc82883cb1b19411e59c84f2876f01241db4bb5976a0db41b9895a976b259c1b589a6924b05e426c817292472494225845d1245231645f8bb5117a231482388c6a25f0f244354b2f8ea603a45974c7982a231e2885c22b06091fee094850487b71fec1ed50bf8bd60f12855d0030cae400284fc4031d1d422e318916a9b13362432d86571b1536266c486591b2d415634182c8887f02b421f501fa27e0ddc9a24f5780360b2a79bc5eb07793aa60c593329d2b422c048832711712ed645e8449117d2a1e1ad836b06da2a1a5d7c327063a283a5cdc1db0bb12d360e481c5051124964948449124912863a5874f0b6e1a3c2508020950b2a1453e835f16c12a161b5835b15092d0e31283f2967f41541e5903a967b02b423c4b3980aa0f02599c9d501fa284a596c19306ad23ce0c588f29653427c38b4b118a86442a57fc0f915692bbe323823715de2bfc1528a4c95ff2bbc08c864711d208dc57f82a30542254c4f88b11062a2882577c1190c8e23a411b832715fe4e845778b11175d2c5e2258bb4962307c411c823500da42ba57fc2a5046d2bf658b8dd495f30c4c54d4adb8bd64db2537c5e30c29299e22391e89407071c0e282328947128c3474a01921e158a4c7caf907c22bfa4c4d04d1ea228224c3c55321fd23f6966836b06b6299a479c19701ad23c679b903086c704e41b1912e91db071c0e5830091d71d2c3a2872c91d3178c30848d78c9a2e6a11bc2370c8e49b244fca0706262c4224ed1a7026908de11b849d09f6127411b8119113e192c32786510e961d1427c89fd116a27ec4ff83bd1402114c1d2839f2026235c2c4869f0e55235e4c48a0a913f08dc47581b9258a02ac24e864b0c9e194408c874b0e8a13e41de8f57130e117c47888d70aba1cac34f8241113e23a447685bb18fa03ec1d28011003e23cc08985311d29235e327865109f20ef40dc92c50156235c34f92c910c5235e325864f0ca223a447685bb074a004446b88fd01f20e7c74148f18c9613e43288b3311e22ca48a2839f0d3e218c2c4854f07de407c59e4987846e127427c8f57130e194432783bd0ca2263c1d2831b15f1263e4c7831b15f5263e18d9355270d2626318901a930f0c6c57e48fd8ea63aa2475c237093a261c328928f0c8e193c9598adb08fa0e7c27c83bd21564d6224ec119046e4c2496289891ea2192c32786510e962c9459888fd11d623945a69229131e13d42ad83bd167e0e9482b85351686127466d498f969a29bc1b992190a962d0c2a690ff201205541c24989846e263c59286511662114c59c81190c9e192c47586470c221d2c1cf89890cae40c42c48503207a15242988a6f1686128c66d498f8c8e193c08c82370c220c9c4fd85f908be27fc4c4c39f208240bc2c4903b083a3862472d2552651238650592191405227e47188e10b7508de11b84e3940a0c6c5804237913e4df44c79303023208dc2718b2d0366161c42388110c96193c32887450e9e22d4472898900ba27f44fc8a0103e246fc18085f7260926264fc8981815625fe0f890bf01a123969ad89f889c708dc44f937d131e4c0c08c81ad0b0e211c40892c509c6451411f80ab0ca21d143a781f126b642fc18086830dd217dc068805d07b60c6c57e83a515f1138e18d88e2846f227c9be898f2606191c325864f0ca204643a781b30b0e211c40884e3046e0c5450442378c2222d44fc823712fe27f4504805d140217e48df44e3a51a0464328864f0c964df444f92c5131e06cc2c38847106a138c323861126061d3c4bf850489c723a447585bb09c60c541ce839911e24b74472497f83e208dc094927f060e23ec96e489fa69e1944157937d131e06cc2c3874f0c9e4c0c32384810232192c44f88430fca206c4c0831312fd260694781f126b60c045c283bd13120acc34182c1047a0e948c7905113024d2c0c182e106694d6e0f8862e846f02ac0f88237215e) (ReplayFast.packedGroup 6 0xe4a0d40c5818a05fc06552658ebe04ec29c89a496c7028c932450d876a2d8c286433b86be47bc09c833a90fb119443e547185b63b6a594c75b165151be2d085ad0d6951b6a368e4b1c3a103471f4413a4524b72208c4130822386aa0bc0df282d4b3e06f92cf282d51b6a36840f083641d2a36d045082a40caa35d46b081e106c838546ba082105481754698c1e19b21e6cfed1fce0f347f154678c0e18342dd546588a628c2a2bc40d28ad42060e68f471f9e0b5c74845c98b92170c2e69080a8c7103c20d8f12a8c316ac2d18610a7af07249eb545f8d8e0c0aa2ec78302e53d3e43f866a9bb337647a78eff04c2386aa2dce110b1203baa2cc01b00160432a2bc881081e102c72351cd8dca47329d1d0b31d3532e69d18d9f02ba3792300c5dd05de084c30088590f8e1f740f78005057507060e0807d0ef530be6178cb8a2af02ec8ab4ce58af215ec0a94c2f985e106c6724b558b9e2d547c3541588c65052a2ac0dd097a514e33b8494a8a302d4a064177829606dc2a88176a89f1aa435085baa89b193c3aa41538bce0ef20a7c153029d512e2e98610a8931dd43b886b0a88f10f4a1a880aa88b03dc5c0544389ae2f3a414d2570066036c414543d82aa48ac255943ca88315ac925543f82aa50f63828352a877337425d8cbea873179c94c54378ba61ab2087c167021d053e0a78020a86b064c21d8524a867431c3aa543183261492915c155245550be37e87010b7550b60568442a2fb17348be542b81120fd2a14c2310c2d509e0568de0990b002c642522f89ca132c2878fd50b66129a43cd22f191920ae4158878a4670b9c919542588762ce295ac21f2569508e269916ca2fb12e41d0917d091f15bc2b88677091d5086a108cbf082a306aa10c40f081a30d21d7c5730ae20eba18bc21f062d507e118941d807601d2a0dc0e70041506602383b0a82f19ec15d54158ece0ed2a09c69f0d4a235aa08c6c70ea94fc615193f0a5f3022c97c540f88ea02ac85e940d80b65032a04c6090c0616ea7a6c6c50dd13d1ea0482eb05b239ca69acf471e9a0f4469a4f079e0e25f404c895a9e0f025404b8a649a53391471183c91c2d29a604b8a68875334a41d48f06a81b17cc1e04d299a5234841e48d22a8170d148ef54099ca20b6c76f53fb8c8e42f49fd8298a80f16ac2d18616a4eb173c93a54059d563a3c1ff8e9ea807004c05781ff2179500685a93fd07e54ffe34486850ea94ff6057829aa7f702bc12953f9a2a6179c59c805b21794fde2f481fea7eb19fc33e8754a7e7162487247118bae1ad2376c6fb06ad14ce37685330e214fc60d79126a2b31dcc872457f8eba14f434a86ef22b215fa9f7c77708ee43929f6c6c30d8216ea9f5c4710c8a1ddc33853e987d611129f3c76d0e554f96322876f0cdd2e8e5d1821f04263ad29f1c3bd1e6e4f862f78754a7bf35ec30853dd87963e12954cc7d0df24aa439553dba4020a743288f36a7b34984010918d009e0a729ebc1c7053d242e485890d22894f5602a83bea7a706bc1c7534ba6962c0a9e8c5ad0c214e2e9c58983055e2c8a5b9cb7315f60d6c58a4b7386d20d745af4b2796e62bdc1b68b2696e70da41b88b72a76716b459c4e69a7663dfc7d884c51cd14f3e2608f7ca4cb116c9324ad7863a2b5a9e6cf7f1f4e12ec73452d586360c4c96a53cb8c520fba331c2ab0c7a114c33153c98d4e4f1e2af8732a78b1d2c3a0866aa7871d2c3a081cf0cd54f0632a8f6ca77f18343039106a18f18243019106839f1814305910681ff03fc61941078ba212ec06e90c6820302ec13681cf00c9000e083800302014ef62f38614a77708648995157808e195c2df82270bb60f448ab53b9830610aa9dbc0dd01b63f1a9d1c15b02be397a9c6cfad1f160f247bf4d1d9b6634729adc5d12745470e3b8938ca29f1b1c9ad4ca18d923282899c5cb238518be368862ea203048c899509986f6453a3dac5730f692e8e79482051dad2b0e561832506222e8a813c4351915384688083fd87fa103420a83fb1c213d6e328839b276e2d0a24ec1b90b2d06b60d6849c9d77003400a80749a3b3aec68e909904c237d26eccdd904f609a475e4dd99bb2098c6dc4f1d8c4a0fba719cf1d1eb639221fece3307fa103c8134e339c360fe471953b7803a451256acad508c62b4a00bc00f002e01d29dac05119154b260dc92c8a7230f1c1e98ff6979b117c22e8449179910e62f5843924fd45de25e8e14a1a34e448689176a7674ecc73784bf1cc14ece26184c11f094ec633380d481a706e423980d2a3771d9c8dd46278c4e0a2a561cad7062a2b0a9d7cad7064e27929d6c5e30baa1852554caa9062a2a6a9d5c9dd064e2aa268ecebb04c6426267accf504d209ec68e51c5a38a478a67eccfd0792341a82dc3d70796416a8e2d1c50cc14ea620c8fac839f439c0e74d2f843a34ba9d3c0dd097645ba9d2cd8107f210346c253a38b92170c78e53a18b8a172c2e89040a73f00ac878539b8cf21a72280c4f30a014e5e6a6821f1a3d4e468bb84bd098a3df27c3c6770d39350e6a18f7b272235026a1cf8727220f1c6a14f879f0e351a9c8c3cf07aa3dda7d0d3911a8e3e841eb8f7aa7234e441e983d91a814e466a683d51f0148e691c8d4d1a860f246a05239a4720f441eb8f76a71b15642cb53899d1a0f5468b5387a70e)) (q (ReplayFast.packedGroup 6 0x26e5268506803b107420d8fc9149a158c0b885610eda00743a486db0e59007620d84091f8610747e48c9d149a10547e293090ac21db42cc8fc7072e4be47a0862100fa09a42b18157037e0e6c3aa86290e3a4f2c1fa8fcf085e004c00e85c70cee3f0440f93bf0bc2120c3dc80b722aa1e446a98025013516669ff916c865b106c7e58a4d082a3f1464e841d1f9210247e181c70bd20cb47e3850f22da4c242d293ff0d0a19a42c7861115961582196c41b1f96166419646998a224f2a2dec51302ce158a196c41b08123f0c20e8fc9193a10547e28a451aa617a4526832d0f9e2b8c36a841b082a3f1464e841d1f9210247e185bd0baa234c3048edf0b121b9c36f92f5086208741728755226614443e0856110a21c2434c47cf883610547e2841d25223f22196c41b083a3f2420a8fc5149a0cb43069290865b102420d8fc3082a3f141168f5f1dbe09ec31c85e9038e29341cd841d1f920cb43e79107285e4b823e7cc9d217118e611b931705110cb6100841b045a3b7c89987bf10ca1eec3e784091f8610747e484151f8a3d7c2f481c7149a0e6c32986690cce496c1c48fb902e20cb42dd85890ad613f40e783b4865b106c76f827b0b9610247e1861d0c5a18e47a082890e124b9419683848b33106c7e585e9038e29342048fc3073632742ce85990cea19dc4728fcf0b7645cc8fd86250c52376476f90c50c2e184435682010ca61c24854913295c71854334866715c618a4316941116c707fc029829a95c7199c33485e9038e0e6c9f685bb103e1d5437e858508e21582526c41b083a13647e44a458072013c1178074948310bc1e0408f81ba0e5c01681bd05d620f4923808f0f7528e6175923e94531df49734a238d02285e28784ac91cb3f2c469c5d31f9d23460f8829c910f402c2628fea90774c0c867481f8eda199ca1947d797060abc4ce471585560abc4bd46bf82b2198654392828cbf143c26a4335866a2934a3b83350cbd177e07f93f4876b15e48dc4335866a282415189550bbe461219ac091066a0c644f943378b5a169430b4335866e0cd452488d111a615d43304335866a0ed419b8797015615f450b46618cc2091ca3991408cc32e148a04337866e255415489f30d7e0cdc4aa8661016a11ec3eb46bf866a0ed635f829c866f1984524941b14a21984524854110762fbc3ae83b5103e210c42286370fca214c504833501560a6c11e921f14521bbc19b871505aa024241dc33506e20d84504921f1451207e3308a4917de29440558335053a0a6c8b586ef1452090c50485df8542177a3f8c68705991eae23886f28cc319844aa82a913e60cd48a081f11ffa0a64379d0b528b51afe99180908cc34fbc32fca4d066a02ac14e82ab0bbf27cc0f88a2306120242245c4b1022239a219ac48b06b2191c5268651147218ec3b4833512aa0abc22d81af01462d8c9e98d770fee20849b9433589160d643238a4d0ca228e431d85df14a2024422686bf13e628c419a837d14122bbc31a91c50cc205fc438909b104207c431786f2866b194451c8647149a113424583590c76276419a8a0915de18d490d4335866a4d7c4ec865f1492177c52880910916234c468837914520d8c4728a3e866b4d7c4ec848b06b2191c52687ab22121f943f8833523c50d8e2a483628bbf177c4f986bf863202422efc6bf0bbe276235fc647149a197c524865114721afc31881b901561d2c3a988d311a24d849298a29028e01b40ce883b0aa2336c66384cf0fc1177e24583590c8e29343288a390cbe292435f9219148a06e4055874b11a6234498a806b00da053c2ef8a2904860d5c14b8b2f04564db22efc1570e124bfc245c65f1492191c5268651147218ec3b4881f14a21afc52089d926be0dcc5718d7712aa02ac0dc854b089a486490d8a45055633b44f98a290e2e221c98a87e50916177a6bbc2af08b64712571c647149a207c3188a509483194451c8647149a197c524881f14a21afc3a59361145218c45be883ba3ee291235fc74b0c76282457783710c6620ec4ec844d225a26dc8e28a4510e205fc90288210d7d20ee319837128ca486a40fc65f14921d2c3a28ae30ca228e43238a4d0cbe29248b2844d0a9e29141f0864b07de2764a3a85891ff51bce8c78a408cbf197c52885410cbe29449078647149a194451c84570ece18ec0d991bb076a18cc4278a090ff2197c528920f0c8e29343a591e30fd60d844ec93611451197ea3c89d91aee49549078647149a194451c84570ece192c3a2863b220629141f783e1085628a432f8a090c6a3e6a215c3e10de6050c8cc850d107605fc40f842a9aef49543a587451aed4956907857d06b24952a3cc1a7241e191c52686511472115c3b38543076a213c3fc91e328eb0dac048520f8afa51d43238a4d0ca22924a3c89d9055e483c4aa54798ca228e43238a4d08ae1d9c0d383b510861f9419a5477855e255219acaef0c8e29343a7809105560dac84d89f303e22e14180823d04860acc51481390669495652486511472191c52684570c762fbc5b891c51492191c52686350c62282492a8a50a8eb292457794750a822942a3aca4924ab1d2c3a2852711a62344431873124aa0df451f853f13b151ce323876f278619ac3aa86050c161b2c2dd47d785520abc4f987d71499506e22e8a30a32719dc06e91928197) (ReplayFast.packedGroup 6 0x4cd41964ad5a1962a1ea28829a865b51448508129242a094c903834d0659261e10b82251e2d19863308a87251117ce0c48f470be619bca0780768be706248b694511e8e4824028807700ea503c01d828f28a237843b78382863f461403b419fa4023ff49854189831218642f3930d277a41a494c8ffd016a19442d291a50252067c9048ebb05960c0a0cfc893031218642f39299261a3ff48d29069016a027c9de92150b46094c09485f724424cd41d184f9130e067c15583a3244206242fb93bd0c32179c94c930d1ffa469483480b5013e48542d18253266a13e40948987033e34e418f8c76833f17cc0cf8a9f93e20c6c55e498796960c0a0cfc05d033e033c4c385871549261e5748469251923963718778831301448b5818900ed202e4e18ad48be74e4c54f41899d8a5144a069201214204a40c48c2b019e202c0da90cf07324cd404f915704ae3aec90a85f3244223944c38f9f21bb0e0c147498785820d248b9875523ee1de2472d0cf038e23942838987058246e48b949878596261c3c84189a4024284867940d00a20e6499a81c728a23b1404f915704ae01d401c8ebb242a17cc910818921ba0d1c90287cf26560b2c61d85b304a6491c472850709be1c9c1475247851e0e0c91fc16901dd4886028941ca41f3ff4645829ca40b2d2c81651fb8eaa145c8b2414186ce0502472c76d11ca3d328fbc6e30bb146e635585d8a2db01448b5cffd19160a740558076a2cb4ffc25651578bde1b4494c50ab88ea19b2083c2e3020d425e1b08716a10b15140d3916aa1031db437486a709fd41a62f786c525314096812841b20d13ade10b8eb6a017145c26f4ffb88a22e427a3c64527691a167a386849aef17446bb4fcf91262bbc51c49159ffa18bc85f83c5053a17bc48a4fc992fa0aa454c4bef9f922fba795c2ab1e552fbe5f789a29f930aac157896a93930aa44e44b4b85f22d2a7e3ca9513ae03f450a4f419e8227c27e1c7410d1d2ba615082a515d131267fe8b4318913ee62d192aa84a3094432591d89ecf0fc47084c49a16a0a62510ca21062631227a0c2a912a53cae49e82af13e13b7e9d0935b1dfe16fc77e4db58d3e1a942dd4d77806e35da32dcb9108ca268a32cc6590cb64e126bbd221074119668178659208134f60dc80d698930c2450a4bef85522af25accffd21692ce61b986608cab19548554a2196b20c6c5104ae3a8d63924a358e3b28d6103470c4acb8a1e159a534c4dd057913462d984d0949b02b405383f28ce31dbc338496d862a25b2522c315158d23e62e888f8947302ac14e4a2380e200ec11a458788d236d42c348e5a8261a9488f48d38ede4672300c67905aa180212cc3591baa0964842486d86b221b4135926890db21b476c82771be9207e11b866a8fb31b4469e47d19ece0b5c7374685a1023c0231cc50f24511646125870306ad1346123914880b303ac28784cb1782285c27485b300b10ca6534898284071344511408f8fa21f64158401d88363d7c0478f2b08123f0c00e84151f8a07ac7a090b50866425a0f5c20f0cae17742df8fdf0fa21f243bf81eb062a17f2047c01d0b7e102420d8fc3082a3f1420e8fc90f9e3f047af8657011e354c194820317be3b7a101cf5f1892086c101432d833a033c03b42038f9e3f042ed820286533d7c3e78fc10bb608041158edf1892080e3de877f0bfa1b5436b92b71f9d023e012915680b322540ce401d883610247e184151f8a016479587cf1f8210747e48fcb003a080c7398f5f04ea0cb4047808b0536199c9d68638811f106c7e5801d1ce6016479584091f8610547e287cf1f823d7c196841d1f92080c64e8329009e023c06885910d0a207c85b88658c5214441fa481fa80e186423a83f28653106c7e5801d1ce6016479584091f8610547e287cf1f823d7c1968275083a3f2410185e903fe1e4428785110a260ca496e8f5f038e0e6c64e881f019e067485282fd007618e43aa8669216e186240fc0d11d521644a2f8504865b00b4100822f045a354c76f804706591f3e217940c811f106c7af80591e560074739802d1f9601040278d53011e08041168edf065b0b8c0988100811f106c02c8f2b008210247e1841d1f9210547e28fcb003a080c2f481c71ce60e6c64e87910a1e14441968fc708620fa42c484830cd21d543e786170baa234c76f84bd011d1f3e30493ec8f234be404f83f08653106c2048fc3083a3f2420a8fc51f96007402c8f2b040617a4739802d193a14242878511276e3f1c19684310b12120c33494110c2e17544698edf097a19dca29832914710cb685a8b430535080e21980ab24b1016620d801d1ce600b420a8fc5083a3f242048fc3037e0164042843301360fcc85a850f0b563d049db8fc7167201f41cb8fc10092001c3e98fde80b307a484b841b00b23f042048fc3216a3d047af8fdf0fa21f241058ade80b3106c7e584151f8a327420e8fc908123f0c96d842f0bce454c2c2801300b20fc45a18513033a164485b8202803b106c7e5832d0039026e042843307e1007600e841b082a3f1420e85891f91007620d8f2b082a3f1464e841d1f9210247e1801d0a221a1485b809a8407106c20a8fc508123f0c85a847908f63d0432980b704d23d7c7ef87d10fb20ac410082030c2e175476f46858cce10c423c45998b5a1694308401d803a))) (q (q (ReplayFast.packedGroup 6 0xe2c40780a51d2a16dc2d385b50b5e0e64063918b00e60e6c45988cb09f210f446188bf074a004410e8ecc8023203c2da85af014a169c2db8e950736232c27c88c300e610f445f83a50022031c00c807509f623041cc839f1acd0e6e063839d07b60e6a1cec1b30716476c4074073818e01cc1cdc8db0632238a039c39d018e0ff4039839b018e462c43643fd91be0c64484439d80e6169c06385af101e18540528e950b6e16d427c83fd11fe0e7428e84fb0b12231c81188c080e7169c06385af101e18541c5801900220e64039923887fb0064008839914cd0e7640780a51d2a006400884fb00ea230446c8978818f02941ce80c70c661dac1fe875d06e2232c1cdc38b101e0e641cd81b323da111c21f892c8ebb0e2c4078937127206cc234875c87fb0ff43b5c0a5116d0ff6063839d0716203c1fe8937036623bc3aed1ed06d2245a1fec0c707160dc41fe88af113645d21fec39d018e1dac40793f10fee212c92283fc8c673a5430780c7073a0e2c40780a5116e232c3ae88d4818f0e7440780a5114a18cc21e8899116e235445f84550146031a319c8a5073a0e2c40780a5003200441cc8071116e2354467863326c5229674a84f9073a0e2c40780a50b6e169c2da85af11fe22dc45f88c311aa0dc445288cf08a618f431989b7238a21c40bf931a914b0e2c4078e950732183c23b8f3e873b22ec45e839d014a233c05285b70b4e16d42d788b511760e2c0528399114a428c49188cb036647b41b488b8914b0e2c40788af036611748f68369114922ee05b8019002201c445d80b70716203c74a8399118a183c91c48bb816e0e7440780a51d2a006400883990a3a13ec4678071118e2304307843d18c6364445f439d9176242c28e8e9509f202dc05285b70032169c2da85af002213ec03888c711860e74460490b816e194c462c39b090638421cec4870716203c1cc839d1a923e241e58f7c9177203c45e88bb121611a445748bb917a02942db85a70b6a16bc45d88b4917b029444c851d1d2a13e440780a507320e6c47f84fb118e22fc4628d91118122ee45d80a5119522ee1c581b323da0f6e1b480a511710e2e1c588bb014a0aa4459438b87160f6a45dc38b014a22ec1518898917702942db85a70b6a16bc00f88b487b7029444c438b921a02941c593ef11660aac467438b921a34e41c6838b101e02942db85a70b6a16bc1cc839d116622fc465822504460c4422883db11760e9445e490d803e029445b82a5119e46140f888bb061222e246ec7730c1e467245ed2dd1185007e0528e950b6e007c45c8309117607c48829156901f22f4052c5b7014a007c1658e95101e455c191831b03e22372485c3990736111c2298469087e24a2483c56101dd24167a684fe840b0814697490199ea4c0240ed0f724891af61eb8f52814b0c4c35e80a506360c8c46e8d3907320e7496e89071d2a1b1c2d38011120a07c45c2827f048624348578235046617dc02e8901074a463c229881c91ff0e641cd8dbc814b0294407c3130d7b0c6c47f40a59d2a1b1c1cc839d25ba0c8c18d8d39030a16dc2d38011120e23744828b8503e22afc13f80a50486242c85788e3046a08cc15285f700ba24041d28453101e3c947668f770d7a00dc2e892d492631b1c18248d99262151c49988d8948b41ac71a902908123872499c527148a24ca498c54b0a9224c2811c8c3204622fa8fece1323fa38da215c52b089610aa8fec4b91c7d408e1cd839d24b936462c4839b0a620f841cf90229af335bc6bc83c91b2125e62c48978a3ef1dc494751a58ede19aa496c45108d224b2894c55f09bd2aa61e48e6091df23bc234893894cf01d4631492f815623423aec1b30eba0e648948f3f14ce1fda477c44708a22aa449743fd915e469449b85b70b4e16d42d7839b11de0ff406347ed90421fb422683e1277247f2061c7950185469605191a48ed71dac3af8936a37711e424191b9815a11128d2cd39125145b6915856685ef0bdc9e949a58546024c4d2516b832a1d521d3c5d1074d455e3638300967315c42b784968cc32ce433051058596090c5c24f51845a07fa7a3c5d103a53c5e2f092cc9e1f1ba4775c7490e593ba61e58e1e9137149c2a2852d11353ade75b8ba295530e641cd8aa8887b0e641cd864508e210f26dec473087d14762a7851c915713fc97584f29137226c52288aa8a3b0e6c1ce851c9b6f1ddc9f94d398ca20e641cd80b508892b5611891aa9553191421e4a45829644124bcc39f12f124ce2a38531126525e61cc896da07635bc48ac3d1202d1d8e05a87348be74cac81680ed21750cb63b6866d244a19aa18fc5a10b5a180c7a7426b8d12129a0cfc4630c6246ea0c4d33503123d1c2f98763033e1dcc3aa832d063d067e02881891e8e01dc0cf8ad5230a428403a803b281e50342f98f9f04d6433c19e83891b6e3bac2078ee88ec717bc8ab927f066b42847fe426b866a06242f9805100ba09ac7fe920f230a4c3404e8c77122a2b0c554826d12f229143b1896c92f30a8c4bc4c778eee4672135c5f3066a4eac0cf90a103123d1c99a91570be60cb43aa876f15aa09ac136826f18ee0e047064c77a19e0cf4706433583123d1c8b693352142455c2f9832d0eaa1dcc1508f5106460cd2196cf4715aa18ac1964c2b9b7a3c3a574c77708f50cb67a38ad5033e) (ReplayFast.packedGroup 6 0xc2c2b280690baa1d4c0cd88a1045a07840f2800d24124caa450c30b00d206643a88305100b1b9484d474d86122782246cbff198a0f2c668430b861607a43a9819b05390c2e2b280690baa0c2c08b913b045a320c1738c3e861715940348843185e0c2c17382d505c212345978c6f224631c2246c75303363144620430b8aca01a43a9819b19062cbc62982df18a23292034c5650ea6066c61990f9031e0b9c16f874d01fe0c2c99e8913194a31440cc8751198a0f2424688050f1e01a48c1910b21ad01a6596806917fd1d363a687510e8e1ba40cc81e9060a426a3a6c565031e0b4c16f85d703d2210c61785750aee135c4508195197a32620cac843185e135c2eb875103320c140e287530e9a0654341871105920b1c394800d06aa42bc0f2824b002208e499a85a69143210c61788a10d661a0c64c486189b23a6a2b2c843185e15d42bb856517262e822b2c565108630bc07f84d7124d15962b28a67108630bc5d091370dca312c171886097432e8463482e718792e8617182e518a515963a8819903d20c144218c2f0aea15dc2b28b9389b2218417282dd13763292430cc5d180e106c6334565908630bc40b856510c2315c1678c58924b0b6c8cb40698452009c0348b5312492cb65968c5296b700a410e8b54965f17541169118965b04c45ff4ae795ce00d40158be695cf31140138bf294cf299c17182dd1881299e61e82df18b1288e17782d1282d25e62f48f5092c30a3c144824b070524e618c831b13c924de01c810c926b17a430a493387ee32b2496c5cf05b24e6a495ccad265a3222494c6770cf231849928c56895f006c257452d92ce25842968962924f1b948b34925808a244a491c1b31215248633b8679196a4c9464e48439086330420e8c1c9087105c20c8c36818706a406148378a22402a225d199089620dc42191f080df002c037491f944601da48ec2e70262464a48dc0dd0976124a3ecc41d1f050f163ec83c4923339bc72e82d91c99245e1ac936e921b174c35a490b854a4712484c0930546478247fc78302e923be1ae936e814b18f415280a491cf0dbc5b8450d854602ac4b7413b8276069c286425b80020014081408f84b6023c7ef449581ba1252471c6f90e59237e46c866a8fdb14d431e87ec91b71d6c31891d691b31d3c3a286e88187028c08e805f0572030a0cfc541033d235e1be817a91ab17a40e385d30dc243149fa862b0b7517ae2f593e0802300446da431f80220c7a467c0112249134600884d08197004406548cd8022519a465c011289d231e008942e918b00447a7414f8022053a461c01128b9230600893d8917f00449e1478380221e0a0e7c011039d22f600890c6917700449f648b9802248b245bc011282522d600894089167004459748b1802231e20a3c011028d22be00888d6915b00445c948a980224922453c011246922960089144914700445ad42a780220a9a43fc01110fd226e00891489133004488f4833802244320bec01102f9206e0089106901f004485241278022049a35bc0110d6d008600880208b7700442dd479f8f3e371a403d0b50f223c749fe47c985260a2484147b584da09bc70d479f84da09bc725476ba8e23b1a28fc6790a3d1d7685d83828e7f1d7c84b473d86f246b239bc37324c91c6e22394568e331be471746ed8b8a4ad2342c0371e8d0c5e2e283168b535084657459fa842309a250d42119b1116e008809d231910b62dc84a086672f345d642418d020902102c2051d6a084468f43318a822dc217ac1791fca03ba179c47110e50ab63b882ac850f072c0e39156813b071c0e492cb0139099672d82d31dc9027604e859f085a18fc23f409d813a0994962845b050e116431f88b084cb099496292610e9e23b445383091145099604e81b105e60abc8f6826505e60abc0e581c91ec60cbc79e42f38c7e49843a788ed12360c4c4664265813a09940e581c70392498486582970e962cb449042878b3e071c0e490cb125509960d882af23da167c0e281c906b216a448e8265050e239a132c1c5039209943cf826704f23b02132c1c50392099413b8ec0813b10b42cf89270c7e24d431e85730396071c0e492c524c20a5c456845b0e9e1d2c04e819311da0d5c48c891f0396071c0e482af0ed206bc7b18f3d1e4e0cc419982f305ea1cfa31fc1c70392432a319c6ed06fd116e216859f08b618cc456445b885a167c237845b124d18ce22b88a88b53072c0e4834f06a2064c3a593d68b3f02d432893d6885b16a493085b91eb6384496281c71ffa072486592610e8a0a5c0c6858923b90f8e23191e487671c6c39b871885730e9440d8833085a1cf49a8413d96b24b2a099c651168504be33c83cb0bc217340158391008a06fc16a82ef1e2e1f343e587c9100e1e343ef859f07664abc033878b057218fc1f1844f014604cc097813d0f6916de2f4822f22c516d627292008b5f1b7437187548b4f1b0c2fa452580221bfc38194088a3f0b6493a451d9972462221fc1a70a86119404a8ae6887b149428f86f90ad50ff609486d1235d0f6e6f58f7908363e6a1cecf2b1e810e6e233844d12910e661cc8d5b07a23fb21ccc3cb0792358a1c5c0110d421aa491a40c78b9a0e82052c635238901ce342912f1741007e0da892480331dcc8ce40118032007c0084019814a22cc18c88b88023)) (q (ReplayFast.packedGroup 6 0x315e6e682751e5d314e46c925a989b0a9492d914098971b1c3744c47817e02ec6af4c458b4207fa620c76f0cd60464577887f0d3e236261fc27501763592152c2a5144130f62b3856b118e403a21ec43d0ac530ee95182751c0930de3b6872c97db0a845f64c339a563c241e58efe985f07fc3c1880f00f5309e00a88c0984b501c1294c1d89ee4802607c7490e821ba2547c37106de2a3a603c62b0b5d2ffe095807a8a1b0a842864bfd9fee0f5c6ae4bf7a52e38025f9d21504a52fb6151896e97cb0a4c2f48be497d30a9455e4be79fe6357c1e58fe697cb18445e3c8bb03792f062ba85ba975b0f5c7f7497792ee49a23e8c0e500411dae3e8876a92bf257c5d6894101fa24ea5d6c0f901f6256a4afc94b133a03dc4af4ba1836a05240ba4b9390361caa5bbc2e305ce3b6a5bac8c712552c6676d8b191f6d2d2e94691f51f452b9e09384f284ef3b446f682771ed92a1e3a1874f0cdd26fe49883050bca18423e8c2eb0fa124ce11b829c9243173c019931088af0f84164445388ae24842298ffa9243115c5bd846916f1098649089331c4e09847aa493384c609ec6ed492b8c520fda28cc51922d5148e46385229253149407f492785ba0b447ae49219b763c241348ebe88af2dbc5b3845716d9244e0a8814d0041240e8ac917e87f33e4c7c68f9b07f23e0a46ac4752181226683283509117179c8d8470187d21c04a1884448a1709340a8850b0535015e02b805300f508861eb822111f121ee33b891a90df170485648498b9a4682421c2db2499208e7628a86902700e40ca4805900a204c75384bf1d11204e25984b51d2120167528eac8fe3021c03d47e78fce4ddc59147e78c6a2f1a3f0c3f307e218a429046ad80f61e0c0ca467d8d5a1f8433e867f0cce19a407f47e1a7a21ab23dcc5cb03a1001e00388d48bd7001c2f545af800e16ba3bdc00723f51d5600391648ea7001c5a54751800e1f823a3c007216d1ace00387f080b3001c02c469b800e5132343c007274519ce0038bc08af7001c61d4579800e4f7a2bbc00727fd15d600393f4891b001c9f14489800e5042228c0071af5101e00390e087cb001c97943e1800e1a1a1eec0070fcd0eb6003921081d7001c07542a7800e0a9a1d3c00721f50c5e003886e8413001c8af41bf800e222a0dec0071131067600390c48337001c8794199800e42e20cac0070ce5063e00390b281ff001c3aa407b800e0672034cc7b20324e5a003c753033601a4003807b19ad001e003806908361d4c0cd8c2500f74cb414d4069800e10040038403186d012634192e8800f063c0248c55000e01a403d8cad265a37641448af680f7001c034857b16ce15dc1f08b6a8093012499f8cb08093330420a8c1c800f063c99a8ca91046001c662892100d2210c61785750af215ec28284ff0daa12c426c84cb188a32d406e807b1866170434d8875104a30742498049005a0e941d689030ef501ee4218c2f0aea15e427f84d9188a132c65a80dd0962141436a818f266a32a44118007198a248403485770af6315407f8c5d07560e941d681bd0b9e00cc5bb869b10ea1ee43bd861d00f60f9449940ff800e33140ca818f266a32a407f8912832b01a43a38751255a30ca07fc57b0af201a45ba8451031e01742fb83dd10262124050407f8b5a169430a4007983a210c61784d70092249c104802d000d012603f807d1255001e4218c2f080e32d406e818f266a32a449380ff009230cc10981bf03d20e5c3bd80070f761f3418b8f1718ba0bbc2eb8c9d0d060654359418f900a210c61789bf03322fcc0c78bff0b9e01a44218c2f0aea15e45f384ff0a0a2b9c26586d517ee19dc34d887b0f8a0e9c10b8bec8333063c0348843185e1d1c2ba85790ea200a410e880503324cec25884cb0a0a1b543748ce5091a173c93989210cee0f2c66441998aea4ce4402818f043a01a44218c2f0962136447c8c45198a04c40c7821d00d212c447c85cf249e081c0238c0e831f063c5f4931f091204c436a806918ba06646198ce50dca317c63483cb12524e0a244d31f0daa063c5f48069187a12245c98c3319ca1b9462f8c6918ba24a425c83cb273d2e4e0c785f701ea08246034ae7908630bc26284bb17fe101c5fb419980d2210c6178c5d0b860f5c9d38c61080e4c94634819918ad24962d286128913210c6178c6119a630f2103c029040e12220ccc5cd1249063e99d84b1100a210c61787470ea22e8426584d915ce4c7c3748ce5031e088c64b86d500d206646228c4d188e19dc1e590f08333088c36a8c8f0446173448e8c92831f20143a88747263e1ba4672933b0daa063c4218c2f09b22b9c2658199096201a42bc857b13d6279c4f2848d074a311c6648ca90b9a464a596c5cd22dd063e99d8843185e136457384cb174212c440280690aea15e40988b2d031e31146268ce50cee2e4c6234ba197e62ff420d8be497270f2c98790f094cf19e4177924d216248ca0ccc8050ea6066c3a3875103321ba4116829c8333210c617933b099612c4402806903321d440489141060a08b4619818f0dae2ffc6628ce101ba48da402c5750af2201427f49e18b5a1aca489c0690aea15e42bd8b79074a2e22411c391072632a2402c84309ae30ba2b2c00910450c2e01e84dd160901a6185806903321d442b283031009228618489428acb) (q (ReplayFast.packedGroup 6 0x183c921426f8a0a1b448a0426d8f6a0f2c13687b507964e041378e26981715948de4bed8a0a2fa6317914097bf1c149ca4ae9829a01ec074835685470a8c8d34273802609ca54ad0cf2401115e2bb915c875b0eb422b48df8ee6237a53fca951f8e28f2136c26d273122660da837e875b0bec11c42758fc203ba12ec72118cd077612e81dd04ea432c8e891711b6507760ee825d04ea027401182551126476496587450e9604640df88a518f20eb212ec27503ba226413a81dd04aa4e4c449825d259522668e88bed04ea432c12ec275013e503412e486b8e920d0418143ad87020b0444c405380a607fa17ec013184d0a8665c8cfd07ae389213ac2fd233a1dcc3a1864703ba219c53f81dd04ea01dc14881dd04ea0bf4336919d0ee6219c3b7877700460954067850502522f7c03d427590d60bf48ce87430c8e29fc0ee8ae910d60bf48ce876f05421ddc336802304aa0a445f68275253648040778129075a0e142b58567099648aa1d6c16f075909d6323919d0eee1dcc3a0827522420f942828c0b07fa2eb43858d2885430a8465e4bdf86860e02574c2fd233a1dbc644486b85fa077439ad19d0ee6219a17ec1dd04aa224c0558735036a035c5f48ae903ba095444980ab0e6a494c0c481b5013a008c14983ad03220be409082fd272648545ef940b054e471c3da85af079221aa17ec2550046077444980ab0e6a06d492980d7075a2ba490a940b05f90eb61d6807b229a48fa574c25503ba224c0558735036a035c5748be99ffa04f46704ae983ba095444980ab0e6a494c433818900460a4c8b191830b56471c3da9393242a4d241e4940b04a600e42d7833d10d721ac5f4473583ba095444980ab0046334c66c818919a21cd43b6921528162ba4672c293091206fa574c09d1ffa0a7423c864f0c962ba239accd904aa0774449818919a2033c055802310ce4854a0582fd00f60d0c8a6873519c3516c23c4cd999a6077412a88930156008c7548cd919c24e4c5f58ffd214209d48908635144133863b686c706fe0cf41a28307052603fa66cc25503ba224c05580d10372008c433837f19af141419e90ce99a709541c3802285fb04a45778fcf0a0a0bf42c980fe99a347e462c4cc9a142483a13ac27518c133163b68488988b077c0f08009188931e63278c7897d30a845f44acd86262b32660c20903fd32f6151897a994b32946dc4cb99c1e38641e88cfa996b32d477d84c31e0132d626084c51e352a3e547907e996313044024caf900a131483c4cad8dfe16ea613c009184d1b361da86cd0b7510fe0c1843e995325041898994994b36ec1e48dc2920b241428342b5a5d6137c273850483bb077446e82b503b9112e2a0844a993b1ddc28344ef8a061654277807a991f15dc26f425d8d7a097463041dd83ba2e141524c79813a2bbc3258c71802223625fbc7030b752eb67148e1d0796342a251c8c70945127e7fe8c5e83bb2eb40ee803b18f1077612a8bad03ba0274857811918e2233c00a807118f107765d6825501562fdc9298c8f04aa2eb40558bf7013a008c1bf824f093e077411c81f503e20a4c5e39140992f3ff45f5449f84aa008c1bf824d191e2eb40558bf7013a42bc2eb8119147207cc01080d10372008c12a837f06863aa419e8c9701e6327424f84cb19253276011825506fe0d0c754833d192e03cc24d8c9989fe1db47a64c9781ce008c12a837f0686465485d8c93a5f203ba647c255175a02ac6448bf7807608ac5fb90ae991302ac011825524a60e1a641c4bb098a390a63dc0eb22b931a66d18daf097236aa633c72701fd317684f8e9e98af368c6d684011b4d2ea651e8313175130fe2f583c0987730ec7468d1707963a5a61dcc3b07ae0f246894c3b9a220f4474146cb8d9e1b2c2dd44818902423c94646298c5203fa0d6c1ad16252eb663882348f6b1ed49ce4afd84aa2bbc9138a3895d300449124a8f898a130c81e497780d601b404e824d067a1adc216850d994213fa139c01b025509c623189a0804725dc12a8023022e25dc12a8023013a09c45478c3f15d242f4139850c95d3095404e897700462a3c61f827118ba2eb49c94a8f84e225dc0118bdf151e2bf462e8bad17da42ac85a8c3a951f09c40119393270e0e643e78c3a84e325dc12a8023013a2a3c7fe8c3f04e219b48ce918515d130fe01d81e30232233c14e8015234509c6011827127252fde08c829c951f008c4bb825521ae2fdc8ce876f04e2008c5f6925f151d2fde4bb802327262f7c1384be797ce2fdc6ae83c71ab52fde1e783d51fc509ce5d68c5c84e309cc1388e1b1a120f5c724402384aa25dc100838918ce2fdc2ea8cdf045a42bc89d8c5d1ffa315c004802322a6011463483cb15be1f343c68b5300ce30fc6d04bf797ee46743b98b9722812fde1c4825512ee319c63c803b045642bc7fe85a1023249fc51c8c6927160f245fb8275201931e611c8c7183e20a924dfc197137e0a92637cb6f063628ba634cff904ea380a633cfef04ea3802454c6b7115202321e6c3cd272240041e48ff298c341649978d73079235f235ecd3518c21af469b4c6187920f2c69d4bf797ee382a62fc47d189238425d6cbad04ea382c1eb8e00975b2eb48064bfd8132025c4ae439987322ff47f146018dae17043004c5d9aca09d467c4c59a16a3842623cc471c0d) (ReplayFast.packedGroup 6 0x40b25cfc41b1d21126e282849b25b922e647688b888ef11dc23a4b4f863a0c6c51f4a31863628c223ac47522812b36141933088eb237423a4a1f959a284c1848a1e959b0c4c18d8b5694372d3c184831b14351cd61898ba68a2b2e7c1898a2c88eb219c23a88d30c061824962864718a62f1a23ac86700f21cd456680d5169a19a423a93b1254a180c30486df0e8e16148e8824524be314c28a88b50aee09d2629c079048e4742562cac513d130f6191831114392b3639a85b723092aae341871095472b344fa42c7858a32841634515987a45ac28a8566954301b435b812701d613ca1edc3db19fe100468443db8836100c6c2431f87b60c7a54ed079195e40d440243db87b610042048de6863f0f6c8f38df480f301e418f89889537073c07f447783e2461218fca9b08ee01e46b1860f260e1dbc928831f18a60c5c0084a9ba30a11dc03c8a9b211207c49d54a9ba7de191c962847700f21dcc00c860f0c12180c4ee8aab154a23541898aa115361b1c2448c67118e2a742258aa29acb033c066807a9ac73ef44ee46cd8d9a03fa6afc773063d34d669a8b068ed703d43b540f38d0203ca6acc08907e10fee1fd8d6888ef01e41928d590402006423b8d5f276235643638477062e00643018609013a2f1a6afc6c7062e180c3048d5b802e191c5e344778032180c3048d590ee623548ac84770cce12242c28d5b230a071c46380ab24a635762b380ee9a37085c68d4d5b9ab21dcc00c91590cce122430186090d8e080490a801718ce477c8e84b1f95f601cc58f4d5980f234ee191831113f134e622e8b709a6f15d49424d3586e62992697c8bd0dca4012694c6fb2009342e2a08a0a94e30db41b58a7099fb131425e8fe899eb103420a8e008c6718cc1c34a09879e3bca192c32506462822670d0a903ad2be657c89dc99bf14442b04cd997420e0266bd10f247d334e191832514612a061b48371150132f6295854314bd323e4ef8c4d864e02421c2c541070929d61ae836f14e9309e407802100f603b41834bff8ace13ec2b44aef829e50aa563c9ef06262b1a562c31315892b961d38bfe95af150c29d8a5a951f2b9429b8a60870b152c53041dd806a36720a8c319064a0242046c08d0f0605441c2407980f20774336491d89822a3a131c26304f6377a1fec3fd0a091fee8279031079241c2134c0271239099e134827d04ce3772134ce0704d23d0a0f1c3f31c21077612a807901aa337c24090e501561dbc06b81b5070d01e6577807903ba18240f1825503c234720f1cad700f21dcc33384890c12077412a81c90c5614949fd825303f6002c0f180750ff6120256bc1dd04aa2b5c0f081df0b4200240ff918495532aa47024ad79a3a2b5c577c01900f12b5e0ee80790ee6072418f825509022bbc56b4bf39b8609a47614aefa806502a56bc6670e8d2aa62048ef08d7b0a8435e826918c126fe0f081df0b46002c1f9497793be0c744f943439ee234fc1eb8f6880f347441a18ea908ea42d403c925103ba09544bb847703c2077c2d08009078246bc077407992ee077403c425984b2008c79d8dd48da717943694977868611dc28282551a3a12043fd833d219e45023fdd25f06fd0d0e0ee825521ae033c066847703ba120468e897706861fec03d49779a3a12040ee825512ee234c1c047fb8ff6219a4bbd40717e522666f98de7079237a2321cd1f1d9a0f2c765449fa57628c418a8a1a84ef008c13b425f8046097a240c02310da3b246f2827b1ee509b67358aa91cc5077646e92428233190c638407984aa045a011c26d00f202740ee802304aa224c32381190c12180c3b986df037a25da152c95900be295a136c2a503ba2264303826d00f209549c589bf090213e41de849f045e309a24fc07904da0a941198857093d26fe44c81dd0dbe194455f8c4c854b0774116825500462264306826d215e002c15289bf170a455c19e924094df04c426284c31add23e60988d95098235d244cc8991b660954577826d00f207740118db103e208cc14e8857032e518497d82fe9133077412a8aef045a0a74057826d00f2127a3dac00d0af50a8e2ba8c8e84db07743078119854601e613688990f6a077412a80790232337c6d98023242a502c3a347b5815603440dc925301aa09b403c889903ba008c12a939302320a742f486150baa309c9ed87cf0e8e13dc07787210ad509b60ee80791132186203cc7b50ee607748c285e90c8e474444c802304aa01e48b192152816122203cc7b522b2503c12a889903ba1dcc3048647230a4b14055802324a632f4363918100f209b48ad4087810e094a3dac1dd27de474444c802304aa501c3da8867242a335c12947b5a7de07748c285e91132185c2ea850709621ed4a03864701aa01e423a940f04da5004615821915ae23e208cc11914dd32f63018929037a0e1264bcd591fa60f2c7e64c898b9a17449bc8f2097ef174c38f857886af0d5c37f8bf68d5f174c2ba86ae984f09b403c4afd8baa44ea4bbcc6707012266613809d03ba008c12a8c971b662bf4117813d1ffa28e408c8aef114a1b94a2d847912ee22648954afd84aa077461380ab013a008c9298afd17d619446444c978156337c1168c9699730a4c1194cad9d320f2c68c4c898c1a1b7c30381bd0e8e0e1463cc6ff0e062332633c0ff0337066c6564c2783ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b746b28ba7219d177e65a8e53079239421a6c30700e62b420f4c1e922c617b42ef9163037e168450b4307956a0aac5c1422582a213ec0a8806f00ee033404e8307106e1aa435082250b6e2faa112c837060e3aec0a886a70d421aa49338a6707d201dc04e806f019e03340c48447112e2fac45291630b5613dc2d78ae5069a1c1c6d388cb12060c6c11287ad8f5a27ba41bc3071baa0c1c03781511d7613dc46c8c0f242a01dc06780cd112e230451c8ae519ca00ec8b1876d0b5a1d4c90f8837051d232e6e38225155920de1c181690296466a3a9c3e90d7f008c57c430782a20c1c03b806f019a1a84354809d17d622940fe829b180e232a183ca6700de0fa40c48151242a11e418386e7106e3ff2183c06f14ce11e47fe807702a21b1c533806f07d2485423c80cd0312236422287911b4e033c27b9081060e0a6c3a9921f21b908961c18225042e396477686bf1949369e0a58da68ea734ec3a98155287e369c1c34dc796de0aac55843079d76485400b806f0076435c8e99349060d20de04f876319ca20dc3c847ad8f5a272a183c80f0b4a0c1a6d3c555214d317637982888f5b277c4f187ad13e9315e62b8c5d0812106c74245a783fa169a5d9c2891b4e0a3a1f4d21507d1218631483ee87d30fa475d88610fb1285e38f86b487d30fa40a8806f14ce1b8c36e831f0fb24bd4432843101fd208e73084b31ccd0d1e094862f219e35949958ba7068e208c96e43e99d760fa45d98ac521a239a418f8fd50b66285a5d9c3e900de0c7c3ec8bb319a64a5244bc89725952ace1918a1087d3371c0a884fb07d22acc6eac5b714ce01bc6c8cffd08f12ace1f4815109ee50e437384fb00de01dc0668a671b2211e2183c0cf019a1b1c1838ab31ac92e8e4fb832315310fa6037815109f6299c23c83e900764d247fe4ab3867e0b2c1a3828a87d301bc0a884fb14ce11e475d84f700ee033c06683e91baa23645bb844515ca1f6444a8aad0b562e8a1f4c06f02a213ec5338479002e01dc06780cd1bb6236422287d909962acc6ef83e90f21377e44a807b05f228e2559cc0f0d8e17648ab868f0f22142c5594d91863e1f642188d909bb701bc6eacbb3063d37361b9936e9b23364443284889b9716243ec4dc789ae1f626e1d05501db03b4074807a9b7b18a41fa47d99b7a379c3ec8f7e9b7b36f420b84191be936f67d7841b1be135f668e833d090135ee77b94631b7d01be6bd91d30bae00ec88d815111b2323c0c4806f285a168ca008e109af7323c0c48a671af635a46be4ab78eda1ba2260ceb109822ada6daca1106462ad26d9c2e305a63b1a544ca2b16d203dc54446298c4a18a26d8c96b157a11bc55d4d679686359a648c6fb0d6924ae4958c91091112a628784a896ef2ddc72682e51cdd36ae18d89dc9747458c5d14cc1891233026d3c2430705367607389369b2b1a940de4c6d995e0b2a48cccaf26551dae3b58918977300dc5dc473b9b96007479644c19d6231b4260907c827f1cec09f4d918e72111497a4bb3885e2ecc93f472f8eda1cba6bec23719a247626bdc8931ad333441444d678b0a03fa19ac33523f1309e2ab817a930f085c1128c27130d356e1238ab29a77027c8a6876295f334ec57c4cd3a19e18e496e4c67a3f242d20eec03103b92ee601780331b452b465dc82ab15a1314e7ba8e5f098a3da261ec77921dd24962d68924958b30f45624c279cb212ec77e406f80de29c44604443915e110a5f5c8a505392d6e66993ae963347cc4564ab7a086130c81d4897809e02ac44b4ab383fa16ea53ac6cb117129c6006916894cf01e403b49eda4a222e24dbc18b02e524a63b989288f3f1e7c58c49a585ce299a484c2e516b511361b7890884d312f4134413b8a5e04ea052c44d0149030e22a80c2871702741c548c3813a230a080c219020125de31a935491fb23bc47e493986d229c2477c36914e9236e01188ee919f14d446d48bfa4c2233a40fc023103d13462d184d08c7f18fc45f457f8ed215fa453c023136d226e04e88a68e03027444d42b180460ac22c1c1a70b05142e3248700815f02bc28548d58242484a17bc1a305ed040601481008f6b01e45f5466386de26922fdc4b11f8d15fe2fd866286cb0d942bf44778aae4aa211bc023046d11d67658f8304f6379a225c0231c9a39b413d8d9e864b0c949d540f38d0603ca18bc379051d01e69f78078860f4d74613407992ee1dcc8ce831712ee18243018079060e11d436393b1169a06f218bc9770c12180c23a86c7060e0c5c23b8d5a860f0c1c00c8976860f11d43da812912ee1dcc46a81250c06182418386670912161422385f70d8e11dc03c8b4d1d52319c463805d283e0a3c1ac890308962046408831b063227ba408ca1306462aea225c81106360c644f689f513ce112c4f14811a6de0284423893910222acc8df8ab69273085c615490398a624e41918a0e8f6b25dc23a87b528bd0c1e479897708ea1b1c3da84770c12240c1834d63860623b440747b592ee1dcc8ce8d6308ea25dc3638773039611dc03c866701fe0f8449488b50c560a243da911a9ac745644bb4cb1896e32c481c4c8f991e37d48e48dec991f323c7bd841b1f45323e20a840f1f0525de23b815182a2323c18d897699ff0e2491c4caf85120cf41474aeb95d60c9c4f74c5392722ac25d3c68d0ec2) (ReplayFast.packedGroup 6 0x5e2778c10b02120082776c23705313b96011934a9d9b07c4317486f8dae21ba761c4b91f0d3b068f981fb0e9e22e2514ca290ff9196e3a1865a825f08440974ebf864e273a75dc0ed058914de2a585369403482c5004eb7a2da0e0a578d0a10ec527268498020935f270c4d747158e2a27245784e9583e63a5275ac1f311593ac60b58165074d3ab67fa900707923faa564c00d159116de2db8ef69d4f091422d4ea5a5260742343c68702e53a867c893dd1aa12fae5f58de69c53027c3da4d99805201926aac3c91aa936366c68e2907a60f546cc4889813e22221dfd3db016602d41df42c38e020b0c22d4e9f9d0e3a841eb8d149113399ca0685a11111348e27a919a8a6f14dc5ee40bf817e348a1e2c565268a0f1274bcd750176387222dc45b052d3a5614988ac935f42342338463135d3a4681684de9d1b16241a34e89947a0abc4a54e8383724c5225acf7d1f0a12d47bf4e819ffa28e423e4e7d813e4be43b144b7a79a12dc9e74e71839207d41498bc69baf039c6bf4b17855e2e420b3c1671bad0cce1998463162d39be5b782af133129561ad8a549ccf027ca06870127660a5a72ac03d1609390e2af88d69c6b064c0c681729c630a6438082970e9e1d2c22d80e5266538be22d829a9c5335d41ec90429b1b41cc81983d71b1938968b085cf03ae49c44964a8f997a2a3a0b3c16d02ce01ea487c00b250d0d2e03d834b0ea51d8653c853716fd09ae37c826a8d1315dc78a43518a92151c531434f921e48a41a8834f0d121d82443c8871cf9031604a80c48d9b00c46df465b8e921d3c366427184e2196a705d1311ae6107467d4e09955e0d7c52948db91b62aea702d36f1575380e1738c83a71e416c80e83d1208531a66348c8322ee3872536c98d012a29b2700ce31080238626f9cdf305ce0b547384df39d020b4c7df4de989b64a1217ec2fd239936967bf8d4b07963e2a69fc3cb1b4933e66f483cb19ed311e40d872c817f311c05f80c119f1348e6f28f6d017a34fa3f8c0830fe1282622e846113190f1e1e38a091a410f1e1e383d51a4537b6072857a947f28fc18e8a1091432284654496d98c20a8420e841b12d92ff61de83bf0b564b62194cbfd065137ae207906d09763a8a6efce37097636a26eacdd52281376e01190889267008c4994dd58c5e140a0e7c1cf21bd35fe273877a817302e46bf847128b642d48654dc7817635ba6d5cdcb1b4f008c4c44d7f81721ddc8724d7b846e323a689c3c71a2502e605c8bed1ab31dcc6a3c07913c73c4433546c38d86278a692c71f0b5d046604e86410231346e1dc84fe99cb4af449f4ccb847e2812383c3490e0d32c69ab89fa81732fb465880b9126132d63b9809d125215ea658cbed0c1e0c42652cac1155e2aec2c18a529923139479b4c4b878e35fa603c4f70546466a5d7c41b1add28c65d78a3101212fae6f983d719ed2be604283f494932be418d8a48974f1bec1bf4ba382f633a43994b639c1238047f7841d1fd52c6626c856a95f302441938a1294930c745244ae5a6de2a92568c6a30d5616ea563d24b07052b168ab8310894f15dc2534aad8c8e2c623a6c21704463492188c3110e9a2ab2551d0a903a51c1e31587068bdf50342f74a9d8e5215aa41fc07908f5201684888051ee9160e41f8582942f3b4410e8d46840b346c1024a0d88a216ea365c6cb060917be31783bd199617bc18249b78ca226da4f1c6c5078526de05a829e930f17a45b1490d8d960c02465c023224d1d3618d874c86230c6419183111419230637086db037a15d448648978a7226f2440c079133120de16a8ec6900b0b94764475381da0b2a38dcba3063236aa087c4d9021d09c623382708d7f135c2b546a9881e3fba2d3c6c7114a169a350c4d909391046440871b082240f420a8e168bdb091c36545df829e35622dbd03305b23f122d3c5a7037913069618d7a87d3194485f4365832226da0b4c16f02d201ea1a6c45d08be2eaa183c45d17210bf638f8450844b231c29041e981da46d2039c5a1233d01be0768020802f299c00b803900de01cc30c8ebb2692044c27d8d9080eb13ec0a84073802e00e40398151002e00e403a84db11b20bf2039cebb0225005e037801714ce01cc03f861918aa3aec11283e90b121b9427c915d03d20c1c1a3ca9d100a130c6584307860e090618d89e883d307a410b8e5483d30c64183407380e6499c00b806f00ee11cc1f481e918ba1afa0f4c073002e01bc2c4859300ee3aec90a8473044a033c06683e9031207a436384f904820d1c995924b10c2516a1a3d45f03221f84a2d41e98bda140a039c01700de164c03b807302a2303c46c81bf147101ce03783e900ee005c0c482250b2617b46258502802f299c037801707d2062403b822509fe17b42db8d90802f0894037850700ee01cc27f8ebb068e1b8c9339215002e0fa42238897069a090c12381e91d6e28e43278c71155a2b145638aa306360d944f141e9a4ce07a4147434d912e1b8c11b8575147216bc8b1862b0b4232441294073844a141c75d921500e600ec46c88c080e7089403785071d764bac27f807707d2062453386a10dd223643b68a3922c616b4164834d0ea6487c2608073120513060c48dc7155a1304147838302d2359427489868983130410d85de8d43089403784ff00ee0fa40c485ed8252)) (q (ReplayFast.packedGroup 6 0x127a5e6c22f002d2d3e3638ab69547293403b4a3f9fc200746ff4a0d8a1e4be2492c0791441235e3b78892858f40b496e82c688f7174c37284d708f650da468cdbd00361d520bec0ff0b5e3e940be48cd821e0df446691410eda3c3c466831122821a7c352876d06fa027444d8ee705161c74123869a919b23341be93c709b6390a466c09b0a0e043c1be809d0eda1b1c37486a5119a1c7440d81fd212a24c2466c10f0eda1b1c374869f0d4a4ca404e809b01fe22bc840841319223d6a439c22b051d146e51f8b4f189912b647591a4821f0df4256810f0a361b6e04e876d0c0e18346234627949a494a28dc37d021e4f1c0cec09b0a0d043e372819d0b32146c08788d68a37157c28d46138e863baa256c37d095a14062ea828e895b12b41be93c9033a1862256d2f72272067488d800d0a024ef42564501833a39ac36d837d02f61c74391809d01fe11443138010895b0df4256876d1dd60df41b28c27033a026c03f937e895b0df41b28c27033a026c30989250bca12b4280447b8e461c742ba8a0c833b01e404d819d08f61e5a0cec87306fa4bdc79b8e3506fa21cc32288d70abe4bdc9f2819d0baa185c2f38445173a0a2a0cec76f013a22f40ce8c3690e74bdc79b91388c3745fc05c455d813a13be45e93c4896b172c55142f38df6436204dc55d013603bc179809e896727842eb8bc088ef0a7c3b144438e661cc44f085d710351016a028bcd1d161014742409b813615740bd809b10e616542ae8cd702e90bd63958f5d0dee1bd446642f38ee24be4881932906f6453204dc8730b2a1dc42ae809b0e621bdc17a409b8aba0df43ec82370136516c3b882f318fa375c23b42f382ca026ca2d877110e6157417991791a4a3e941f7843309dd0bce07f93cb0b2a10cc6de800b0ea1098e25a84b30885026e084855d28b6136c2678c7d0c361dc439591791eb20df48a6816509f613d4439859509624f2c04d8dbd084a0bcc239842f00f6004c42b812b04c6234430c42639ee2098c4c44f71a4c6234646887d89edb08d400b4f5d981e1caa7adc5ef25b93d662ae87329eab080400b80689ea725f457b8061153136560a3801694cb43b492591ce907f071c6ca4479907e11e23cac6c7157d0ae605190eb05721e524e6c9cd063629925dcc01701a92b16562815083bb2ee40ee4f4f97220c6c5234bab80f22eaa752c22f1ff936462e78ea4949b005c1178f4f00f229346c84f5180f2227a7a7c017045e3d1e09e8e1095cf1b145734f4398b20a2279ec8b92281293679e8a4d1e8311cc3794f3d802e08bc9654a4d802e095c69e80a7149a181c30687750dbe359c7084a4d9a7a01e4a308a4d1c210676333819d1a6d3cee03c8f3a82331dcc08c866a9e7725ac18d893c9e3f01e478f4f398bce290279bc22d0171365e01781d28cfb162441f92f485b71b9433e41c385b6070a699cd331b2d35467c28d5107ae3ed2797d19501dd3cb63a18fc29e5706cc0d58a129e4f109c3ec4f1d846e0c7a78dc1b923852d162ac873296472d145914f119c8240dc2019062860f117c1834b239646118c5904b4588ba117c5a24f0380f2485a707ce0f2022102480d4c7b8cae0ac2566c079066513a62748c7a8e0f0f8438380fe927324e473045dd959a0e1a0f7c5dd03dd3afe3148a4c9d2742d40774e6b924a4a1232ac65527811f9e3f38f72936317ac1e1451b8b324a121edc3db1361022621880890a3645aa722d0451b360f2c82e44138826433a67fccff073138ce1b58afa9c4b1c8c38e916a9913322488b4e19838e016c0104e01a2ea2aea5d3c72b174e1cca6fbc63d2435146e28d83f493c316844f04dd998760b7c1cc4d99a2ea2e4232dc65b09e517261df8e7c8b8317242e090430b8e41022e0c5bf0b8241126cbcfb31b2e083479c4d0f87963a4a49cce6b07ae343a480c939120134d6813923883a307448738d9895034d8c6d2870b1d411e26015878892032a0469a4261920237641e5826087530ea41728c829bd32a641558b0294531984554487785b23892131cdd904c624041308a2910ed378e580836f14f50a7e900829f136e3cda554caa9254537266e48e191c92105c7224dc99b92410420c907a9b93107420d903a954f2a9c5f9ce010812409259ec079167a03523aed24b0eb92cf659e80d084c738cc5f982631c65367e78c8eab05ae3f7267acb711575099e1338f588d5333d43544d5f881a34221fdc3fb1ae51aa63548e0c9a1738f4751815920052f3620b84011d39234611b88d095db07c47fe4a8186de2a02531cd9f1bee0b6c6f14a179a16281243ecdbf1c7e0bac6d444af895e0fd2259c4bf09663eaa05ecd41017a379a10accf7042a37223a6c74d142d10fe21f887c937b243c1f94967a27a0e0a4b1c9630a82259a34dc01111761a6a1c2c38515da298a295c52b137a14d44e24aed8a862bb24e4cebf012114ae2a0852b1381110e7d384b91f61021604284428fc70afc4e4432b8fc60caa23ac02308e90f1e1e38f0290df084c4374333979a0cca29bc5430a6d043e3728de881c7038c0874b1b86d22c6a465c75f119534be2d88d5e89a3027426847d183961f42046c01301190eb63a183ac89df13bc9754c2f838e30ba5f2c1c717c922a603688a897ef02746974a6f8e4a2fda47cca6f11f119f62e9867c9b8f371c70b4efd8f06) (ReplayFast.packedGroup 6 0x331c3938f4d0a35021e04681b5015634241268a39052e192c043424d836a02ac684808d015e07c475d8df31d4d03ce0da80f2811b06d40558149011a342494e408d8156494c0da80ab1a120dec3138251049a44ac5d0808d013e0fbc2a884788c4f06d40558d090c4e08ac0368a4d03e607c435b883301da0efc58f802316ee3a9a313c1b5015628e414b874f0e8a09349298a4d00d601b441986e90a0502be5b9862706b202bc327868706d20dc45c3468796760db457d464f836a02ac84c925301da1ada313c62706de38ca313c9cd06d229e22eecc71178d03ce4d48686802302ac04e801101e606d492f89a91bc23424036822b214e01ec9b681272529143618d8b5081e7004428d80f304562ecc52680ab1a9a2adc36082d79736226a09ec243051103ce00881f303e207d428d80ab013a03cc4bc860d113616cc7418ea9254a0a3c09e83832412090c1ab8651191643b432d84fe827b02ac03c8be51c5103ce11d8111002207cc28d80ab03b6076444d813d1a9a03ca09ec6c10dd223643ba84ff115a440465084a501aa10bc68a80ee81e702ac0ed889b0d0619fc0ec8ea9254a03cc2ee8e950515004628d809d05ae00440558ffd0f6900460558297048628e4327874b1a6613447fe86b70c4e00441c1813d051e076c286889a827b04f4a2d46278c4e1cee0dc93588c4f3ff469986b7015613fc650889b03b632e216bc0ab052e497c0da809d13521a1c1418d330d6e036451c806b00da22cc6848ffd0c9e49fc313815704aa080485a8edf1856315c777810505ae1eec39d87c715be37ec7e9841b1f8132e60558a3919720a5a753ca1116a30c4c5a847358e6a28ea74fc0ff0df22182684c75100720342548c76f1a6d20a616b882882bf057c82b46af9a321abc6844339a1ea0ce409c8a909cef1f645ce831e9ceb0abc237936e800f0a4c0034e7385a20b8c73b8e73079239d274cc2d105c639da73fc2e5173d06a60cb9046819306a4064451d8a3a09644e64a71845e29c4165857b0c8e01fa736c22d022d26ae45291d88f5f353c0988e6c8bfb1ebc2fe419b8e92066a199c9ab0665189e05586269a67002c6994cb9852632e452682349ba32bb423c4d4d8d4a1a7c79a41e9815602745c281f103d2091451c86b715e9352e2c48eac9a67006c7534d319d6a22fa209c4f708252a6e928876f153619aa683c451041208e2679cd4f1a96105c6a04a2b94560c6c5b44bfd885e2ff210ac4cb2451083e1008017042a083c679841b1a65083e10a820f044e0834799420f842a35c41078d3099e7353410a8d07041e33ca683cd071a9b374410ac2150452084479442159a9a35046a7841b042939ee3069140984b34a46124da19cfe368420d8e7a9c1b13dc7064e59846e47649c54e47813611e21aac677097a4ac2124c24b049229d2142ce5b1c9a195c72c414d813a090c0578355050a05340ec802103e6116a713cf1f090538964e580fd13bd38362728d159b5e162421e8c0f156e4bba596c589120910f62c484d709fe19f421a8daf0b12135c27284ed09d62cb421e8f0d0dca1aec2d793c509052cb671292f08f6729340538017260e1ada38bc1311659057e74c815b1c4d05760ae8e7f1b5a057c75546af82b6364a2f0c6690cce1aba254c4e5095107b602385e1041a07b2254c4cb0952006c917404382721c5c3d9814111220704021818687b313141ec415d9a2a05740ac8e469a2b38340ad90089a2719e48d4402d805a009c01a8cfa99fb33f47f843d98b9a036c33c92d087a73a7c9c48e9f07b20f4a687cd1307aa343a689cd131a293dfe1ed813118ad3b2670585451ade106c6824e5f899a141a493c8051d92249c17193471cbd3dee40d87309107214444141d78b9620b441287c510ea3dec0eb432b85da0caa7bdc6371f0d238e12d856b0ac6141c975876d04ba238a12dc4d70d7e1c8c38e92eb01fd074612d81d09ef30bac2e38677097a4b8ca2a4b8f9e0601e491145b9813a2e3a23bc0b508ed128e2dc84a296cf1dc45b34efd8eee48f2058c0b127d10236005808c9183174c46043ad8e9e0eb26bfcd7f08ad0bf639282fc9bd7106c6f5468b813a3bf21a5c68b0695128e2d684a29ab707246ad4b2d85ce2cb2008c01127cd3dd635393e696cf1be48f449a9828e4a92440cc810041116618489a888a72db45b3845308b222024d5c079135502161fa808507dd3dc627583be9eb713941df4f59a2ea2db279ac0ab11353baea2c87d087a7345c1e98d109d6728b44a3846f145d3a1648f82389b5f10bc33e49358baa24d20ccc81b03312e7e7598b9f1b5d39ae10080169c8708ac00b4dff85a228fa603c64507c91b263538c0689471b242514b799e6a11542358b7896cb3bc42834b1b8c1e141a274c68109d1014e0cb830300a50a7e90089b727aa0a7a44bc1270cb5151681e8d930796415a17fc545112d049609282fe9223136464246f18e861d243a7817c856f1bc415b891095eb0914149874f1972076445c4087810e05ca1aecb1b15ea2c1c1ae8b6495eb1c241b88af49baf0efc8fc4cd7a06e411425e8e8e80df072c045806e971f244c8a84aff95fe434c5294aff81ee2bfa354c6a9171d300e33b8c02909313144244935845a24d23d1c5d32571040e06e87a30262040a648c61b0c31311e2e7802905ca08740ea4c2783e2))) (q (q (ReplayFast.packedGroup 6 0x5bc64681eb190e022c85a931713da11c492d87a682df499c00e41599e6e499a0a5c01d013a16a40638cbb1e6e199c334857508f616ac8e640c78b520f446d78ca680cf019c33e85a880cf038c03383a70b5211cc00e843109ae3c342d7871d19bd019e95085a880b315440a581b702e9009607180410b52162402c801d09ae15b400e80251886038c5458159153a328a02cc025188616a42b7856d00b216245df8555176e15b451680fb16d900962d480e300b2031c012405981c6010665b841d197d0096653816f008220343e28025197d01062b98571076e01641d88c7317e201041179154804b00740128bf115aa316c2e58c8d0046239a012c01d004a011c02c880d0f1e323405d93bb00ce316c10091aa82df32ec2ed83af0efa216465f816f10f22fc20b7ccbb075e1df442c880d0f8a176c2df816f18b609ec10f8d9682df32ec00e8be110663232071c0e3183505b633d80df1671049e00e856f0ada2efc95985110b5d038e00e859f186a105c616843d0b12100461180e31802136c2b68127252a334c1cf851481c7306c071816d09ae00720b6c16d185a30d420b8c1a82db306c0b684bb1852167c2c4801d0d0230d42008c230406143c935801b0ac2139c3918dbc82db306c61a84011846049e2cf801d0ade15b42c4867d179e144478684310b5d031e21e801c80b315cc2b89418803b0164063801d01c730d420b8c2c818f007460d4059803a306c02c8c01003a30d401a8687098a100461180e30ade16246d78c1f018e30c40938c2928aa45f44138f79079620246028be3076e29348b88c08824f15bc2b684cb0a1e2f3a02cc01d186a038c02c8c05024e30a42c4816d0802308a0b6c4d30a1e26ec0b74127806e007461a86870972123c0eb82e9024d016600e80591852007409386870972123c4128875003a30d42e3870d05c23e1a02cc01d09a601640b7816d184505be00e8c1709a6038c2b7856d0a1e283431c9423261230341a78c130aee0cbc2c78bb082db00742008c34824f109c60b40e38b3e007600e80318062128202cc0e7022900c620d85a8803b00c420d8059003a1a1c0188cab02de32cc247882d0faa038c97c8fdf190d038e02c8cab042a1a1c018816f08f210bc2188433003a107465b80e30a26142c1f581270aa605b2093c41d196e15c42b6827d0aaa049c5ec8a970c6202545eb80791371049e6538cb3091e209443a8827101219dc0e292dd024e062c32d84d90baa310c9198cba824f0edc63981c50ae2015c03d8979024e32ec01d928117e109f62b68bd30e1a18dc6518c51166d0856018841d0b1232da0b7c03102de107465b416f80b232ac00e856f0ada143c2c484cb179d038e02c8cab003a00c43438c5b083a32dc0718cb30a1e05bc10a8c9a82df1a1c62d8031003a016465580e31966107465b816f0f822144287827b0ade15c42b6892d0c6209f45ed8bd109ea2f5213ec50f141a0a244ff416f907a435462182d909a618e464d40e3883a32dc017856f091e3de40eb8c4305d2109c6514059881200c200ec4b10d0e00c41f280e30b1211e44bb801d196612f402c8c4282db31f447140598062162423c801d0ada0e9c6d784310b7a4a5495992eb11c613cc0b68123013a01640458b9d15ce0a9c4328bc3007a2e543a383a880b305c4651827d013a4b741d3856f0ada321c02c8bdd16920fac146803d15cd01662b7856d0eda155c09b86b30c4e2ec200ec5890ade15b41d3850f0c72283421985610ac6007484c8c8700b22ec40b7832f194525de20d8030876f15cc2b883b681c7038c4bb803087cb038c01883e512ef106c65b43e58b121a1c34a80310e1212c42b8856d0cfa15844bb850f1b5e10c42888b890b1215b496e83e5090618c45d5497780620e9e204841b1955038e20e8031997e00c4666840319aa36bc51e40318d0e28cc673803107962fec52680e319ba12e4201848f19aa20b442b87c50832338c2c488650906389c3a3866908a23254011897718ca1754a1440e39466339c01883cb17f62934343841919c616242658a1d098a313c6ce91bd0072038c0b683a6943b15bc2b68403179e143c66a403180621a1c201917d19aa337450e8a3d8832338a50ec56f0ada2872519c0310d0e15bc2b683c9018e100c8be84bf19aa33746718a1d8b12143c5df49ff8ae615bc2b68b2b08e22d024bbc5cf11cf085c6cb48b389ca2ff2063c3c9018e436c1d746878d0e33aa34cc4790d32163c61f48338b7e083c94f47b58ae615c402383cb07611cd6011821903a51a1e61c841b19850d2e3a4834b0605193e188945f02a1192e4bb92d71605189e197801c84e7008c6f44251a6ce3c02043c02311cd00460438010849b28f418d8b82815f28eca228a9280230044046c9e906362ad2043c319156500460088087015e023498a40af8a1a0296526934318e9023647a850c810f004404e808704a21432043d21d010e02bc03c8447049a11cc1398ba9011a008c31a862703560c4c0528ba48c4f274c6fb8a328a1b143450e8309142109ce3798b84849b02bc223824d04a33b3427f424d8e6a4dbc011808d961a0c4c4ff4087811a06d4043824d1ffa0944895424d836a44ac055925303e607c4043808d036a02ac526806d028e093441983bf1a7609467238380849b06d4055807b04e606d40558d090702) (ReplayFast.packedGroup 6 0x4a2c1bc81e7067a347413986a725160de484442738d060b24006928b06f2079c00d837b0e52299440b87250e3e072c6be8a6b04e6101213ec729082109ce1fa93090b4605f212dc9d9063a273a0ffc7250e3e122445b892a833b0bec2f881ff002a1aca09bc09d10fd02f604e88a48087067405e804302a202b604e86a50d3e22946924043817a067446680ad013a010c4498c4117ee174c30d4043833a054405e80ad013a026c3b686a70d4a1a7c37288c500861bec09b82f302fa2e7445b847f07f1010e0ce8017017a010c37280690d3e1db4056809d0d4a2314466809b04b62a645578db111b5096e0ce8017017a010c37280690d3e1db4056809d0d4a231488186a7119a026c493852904e61c74405817d116e11fc12d427385ba3b52021c19d119a3e5c05e401d803a010a0c3c01d030d067615b82ab04e6067413e80bd0d4e233405691a7146211ac9b78359174621b215bc0bd033a1a9c04d8a4885671c9438f80fe855702f40ce86a7119a2622139c8cd004602f40ce86a71311067613980bd033a1dbc92d8d37234906760ce82ab04fa02f4159871f02f50ace05e82730b5d0aae46680bd19d209cc05692a7013a46f411d82330bd22304a25427d84e602f4391871d0abe027413e85d702f909f613980bd0e3a16bc46680bd0e5212044c442738ca2233411b87d90aae1d3c3a28861119a3c7212dc2dd059e0b7c7688f6306163992129c7d11ac5041611a92c1047502f6082886304a6041405e9179157d094e8a08105017a078604e81df8eda0bd2082c1051c22155c5ce8117813e201a082c105017a02b48a1863f20090416056809b020a389c12e87210e4e155c04d8479013e3ff473e85c909e20aca082c37b06fa155c7cf88071c2102f605e88cd24c6096c08288cd0e35041605e817106f6233493180231a3a453439c40bd919a041408b80bd004609cc1bd8d1d229a0c7a082c1050eda05420abc291185d041605e8023119a04140ef81e10016168c0ab855704f9055e466810503be09cc1bd81e10016168c12980bd004602b404d88630cd6027c847847f085104160ab8017210e3d5418882ed017a008c3cf844b16ee04120abcf55017a09cc1ac80ad0136149c01188d310162ddc67a4105817a008c139837b06b2026c384815715762abc8ea87ef0fca0aac0828d1309863802159c29102d21caa082ca3f1cba3b1c7b285cf0986248408287c1056e1e02155c37b155e0d64159902d21ea31f455c42a780461f6213ec3f5063d02f646680ad017a224c46b881f119a02f40568893046e0274192827b89de1d1a05ec27306b22334056809b04f609f43b58a6321ae0c644b48ae5081e02f213ec27306f640b4868809b119a09cc1ac837b205a09ec15387ef0fca44a413e42a7a3aa0c64552427d86f62c541ac82b3205a43d463e8b3484f709cc1ac88cd015a026c4be8b0123aa1fdc425809b16021194050427391d638d414d93c7119a02b404d8e77112612b45fb850684b7120438d42039932141a0bcc4b710464f32056c1b501362cf4101817902e202742af80ad002e03340794179836a096c04e8ee702f23654929425b86fa0dec12d809f229a03ba12dce47015908561158ffc8407080c85392a5149a005c9838d948407157c0da809b167a293400b806d00d6230c39487271209035e975825c815b06d406b80a7015a10442ab8f6683af183436f81bc830701e411b892f04e505be0118079140e08dc155892f13b905b671d86571c79054e22681830cc5052e26692be824f175464840e3a0ce41844da8e9c80cf174c5e040318cd23ce4217801302a613ac10a402589d62ff200ec031003a1624101401d806211e4101802500620074093843104b50096101814b02da15542ab806700620094071801d0ada100c20d8cd5189e10bc2878ccd28762edc1e482db19cd05b6012801d0ade15b45df839f2885052e23c803080cf019c093c0e3004a100c20d8cd480cf019c10140c781360442033c0310b12007401880c709ba29a421784310cbe019c01280e30ada106c6668cdd193e05b441388090f6a0edc5fd8c7f002e08ac439812709020e7c59b40c7806211e42c4803080cf00c400e881702de075c033867d003a197c2b785710ada10bc96e8bbb177a154408840678062007440b934702de075c2b78571160a002c063924b0296019c5dd40c7803a075c06342158c520fca101c02501c6106c51e41d789b600720b7c01d09b605bc00e802500624d1c3418817160a0024005803903ae1b1c10186b50df61db4662862908620fca101c01d0ba6339c1eb8bfa83af1a0c94289e1148231820b7c0250836038a0a5c01d0ae615bc2b8856d07ee2f2c5e484f91f49031e063800b1609031e26a868301ca205c78a86d1018e10c43bd85930dc62c72063c47907e651243144067885e4b72018c03101c501062c58f0c804b038c0208cbf01c6019c0a58c5b004a031c5338bf0818f01e42d485730ada323410c80bb12e211c44ba402581c6052c62d827b004a019c1d380790b5200742b9856d040244cc3dd877d02de2fc40638cbb0ba618143338669191a15d405d91730512263477e898482df16a400e8159194e0edc639822f278a135c2c48c070cf9056621780510d31052e2d480e3004a019c1d38079003a15b40a58bf1007645c463981591976)) (q (ReplayFast.packedGroup 6 0x80432982cf05b2385c6e3808f1e950b66302860f0c8e027401384110cd2019c30e82c9006a0c5401680c11e6e0804329841d1b7212d438485e08593030401a80f5004e3cdc18a860b0c0a02747c1903d1ae6386c32380ef0176056c20886690562010c0e782d913990ac603c83ad22e615dc19741ff813a194c3848ad10c3a12d20e8c60f0591040e25a859d0c3a1a7447d8a3e81833cdc23a40358066009c0ff403385ea02e2013cf37062a080432983e509b2135c6448027006a00cc7308d11089600a40e987bf0fb6368c05d82b080673cdc01a847507ca135c0e88a45006a0f9426584d703a2080425880c10b12009c30783151e6e13640198c8903a6040c3dd882506f61f0c3c68daf203a011c0198e97258d074610083e50962132c26b80c10b12009c01a860f062a3cdc26c80331912074c08187bb104a0dec3e187a505d607441be8daf202a011c70a8101826204021bec03507ca132c81b902108123852081c7c30f4a1eec41280331f0a07447be4035804e080479b83e509b2030401a844b096235dc18a81031b5e32b420d8d3f19dd040e1f284d918ae00d61f284d70206291418a83e50962132c26b80c1004e080479b8589006a008c6bb81031b5e391420d8bac8207009c10083151e6e0f9425884cb09ae03042c4803500461a143e187a50f76209423c803703a2040c2178f110802106c7164103806e1a143dd88250f861e940e88d7702060f2c829841b1c41040e01b86850f7620943e187a503a2363c20d8d02806b00dc64480350f761f0c3e088250f4a200c1d08479020610bc75081d11f120f2c6a441d185d619dc24a8b55219a14249934103806e0744175837d0802353c0818fa886fb35140818f9483a33edc2008f9c806b1a14490879e804f030479b83e509ae132c26c84b1062a009c7658ed91c9a3b6c76980dd006a100476740359a3e3b2c6d786430e2d009e06085891e6e0f9426b8c8909b212c418a860f03a236bc23c8425004e00d47298d0d008e00ac1cb40358c1e0c5479b83e501820744013858908f210946d784d71912132c2588201006a0eac1be8f051a4e011c1cbc3cb07421ff43be936b07610df62c4837d072d0eae01a82511a5a30847854397a6d621ea1bec0351b5e322442d8801074230cc20d8dbb079633c2013cdaf0046135c64484cb09b212c410080791a42394477c8f011de6009c06e80471b7202ec1cb837d10590e5e6dc8677072e3bfca2984930a124be41448ebd13062274310807d07561eda1bec0270f1e4b1a0e8cf371855030679b84c106fa0f9426c8315018200a49be40c187ca135ca36860f062a0f9425884d90996135c647802321ca1ddc1be82011e6e32240e987bb104a0dec0608e871d1e10546d140c1804608040e987c30f4a1f0417581032056030409881d086f734446b6837b1ae90df6647802307ca135c26584d909620c5410083f90d0a1f041be8405083610a4a368d011b5200dc2014429899638da202c03720da362c751907508070bac081437d804635dc20683d51a32363c1be8d9a87f33cdc260437d86fa21321e7d033203a0f3c6ba43f78aaa511ca1a81bb0a2601ea1f9cefd26d10f966db8b1a874f00cc1d342ff85fe14b21dbcd7f08ae1d5429184e70a310ebe6e28dad1c96421c1d38e4085ff0bfc4e0852f13890eb61448d1d132615042a58535131a273402c898a865f01e404e90b525f23bf4463832e87530e9c1d480bb083a3ea21d4c9210f8221441758def1c821c2c442859d004612d21d3c9210f861e943dd882505d62d54a2a853921990df649087c110a20bac2e7832718050dee06e867726d6124a1a7c3e118d90cbe2958cdb12c6150c2a589c4862b0d3c7088231062a0a241178b58862b0d3c543822f062a0c140cb8933191d043601c91bd1d62043218ac60f06f60cbc03c831519c90dee1a782311696183c844431586f60c54592845508d62cc477e8b4686f72c2422a846b16163bf458741a989e610dc0d4434f86f6183c1a78dab0a090dee117860f04620a243d58bec869f08bc3078be8867f0b8c73f432f845e3cdc0118d1d16b20c7a185c28913110bd617a860f065e183c19f85071dfa5034185822f1b96350a19fc2f50c1e13643ec832f804607c484442f5845a0bd477e8c5c864b190c9b18da51d42105c3858f7d1212350217ac22d0c1e0274959850709b6073c282809d051e0a2417a9141219e32bc1c1430b8c1e28c217ac24502ca05ac02b8b6485e72de422942db90ae312216cc289059f18142e9841101de191c334857522e50b2e16892cf0f710b2654886b0856f090c77242ab9c120dac52a41cb8396359406680cf11621d4a13ecda70fb109ce17d823283ff3a2c747841d1b45034e13987290e4a1c7c155802301de10440698379056d034e13e82730d060cfc39481cb205a0b2c2f9801b01d21f840ff8d6501a610bc24d42ab8e521f6213ec27d06f21ca42f982ab19260a22155c68304fa0de4165800d01d2005413987250e3e072c2eb81e505560b2449885791d090b26341872504fa0de4165801b0e5217cc13982fb057f36f4077427d808609cc39487250e3e0dfc13e8d7d0fb20ade11b8489131109f6139804306fe0afc13e87250e3e1a0c0e585d726823e5c68382ab08fa22bc159819907590aae79b88c484e709f434182c9001a) (q (ReplayFast.packedGroup 6 0x2c0c4d18ecd1716285408e81ab03e24b7c021809117321b1c8ab89310ebe232c07487f716de212c02f923b03422e445bd87750ca226dc24487070e0a15ea051c9a315da2dec05181af170a090c5b08ecd171608f40f88d330722010c5cc836125be061c04881430d8e455c5c68abf205a1d2c62492ec8723268c5768b7b014606bc5c2824316c23b345c5823d03e229f45428139030f285496f811d0122061c8ab87e9162107a647a81e886fb1d1c22882f486f71db438c43658dce1b7c00e417b99b205ea17cc2f91ed90d567a28866868303fc1a0857a865f06d447f431585ca37fa17ac61700061842175c39b146e113c4a942d998f21d1a167d20104650b2686f80ef0df24be2163c03b051d0b062e98c908437086c2e285fc857328543188a18856b27d431889f0856336a4743841b1d450a9e2f38294854734cc62442958f46000c8e6427f804609fc03c92d284ff0a54011827e852b008c1548323127d09fe4ee831b1f91085e2588217068d09ce3f3807906523792081c33f199e343207ec10301fa2742130c3cf07aa312a10bd27d09ca005422b86e709f907fe0ec822b1e79042e7db86d71f65030608580530182494413f410b821645020f6c541160d055e2c492ee82171dcc029919c8183014c00c815080a7000c0a88003017217a404e80530dbe07b432380530182014c36f809d12521dcc244810b0172433ca2f92011a76331c33e920680a7085c30487730216000c00b80b90bd2027402181ff0d8e191c24488c703f6014c12281570e0e00fca2f828306c9014e36386090bd2000c14d8053051249bc65a42178172010c0c5818d03fe517c32386c70c121dcc2f4809d0912231c383829a83ff000c18841ed8c8e261ca0187471252477a060c003002e02e40f692010dbe1dcc4818e6d0e36008c6a18667196a122406084810036502a0f6c77303da0f8416086451d8a0b1a0f6c6090ee617a404e887f116a1224463862b1cce104a085c10b00060542085c10b0ee6182400180b90bd2027418892a7121e1b1c1298647001a03fc65a88c7219e014c14d84ff0c560fd4a2d410b80060c4426c810b054e1c6a085c10902162ab20eec71d0e4603fa0e8c1b502f6042c34541cf800619b20e1c51711a1068622a82b882bf12ac31790ec8237303c24440fd81f203f4507410381f203ec53b4101842e0b8c92b40d181a2194423c40e3926a0a4c14440db822206d468440d183721d143a78a4d01a23afca2d40c18e360984481408f886211e201ac25d03bd00ce001823a805b1d2436289b0804f134453a4025870632bc1c3401d81fe231c6de4003804e0a9c001801d000600cc01680271e6e0c5430786050402027420882cf01de191c334828900ce18a401285e10962077403c8043139a00d40af86af079635dc1948dc4806b105c20d81ff1b8100c60698696803b191c0e840038006009c15340038062183c79b802d000600d432380270c16181404e841708163bd400e8f1280630c5479b802d000600d40608c89011e0e8c20b8f211a5630cc25f802b07421ff43e381ed00623ae2060c4171db1023e77e8777005a009c79b860b0c0a105c77a808f1e1100d60018034811f03041de40359e6e009c78c802d08363702018c60f184d00763348033006216ec15a8628800700b4100808f0d0a000c20d8d770066105c20087bb104a009c18a860b0c1e181401a84df0a0e140c3bb8efd09c2038c00e80c189d6454c0098d66806b000c0168201011e10346bb8417004e0c54307803521ca361c3bb83cb0a0a13948254035805a08040478003083635dc20b8401004e0c54305860f0c0a027433486670aee16ec06080350a0a0fcc00e403589ca139c3148034818300b401383150c1e140c272801c811f00cc013860b0c1e181425883470c8e141c28187771dfa139c07f858501dd00d66c183cb2091007671183cb1d91000e0138003003a00cc755401d800600b420c80331b59000e100802d0d0a1f0442887c30f4a009c79b8315123a35dc001801d0832392c1ff840b074e00d47eb8fd91fb622cc64b403587ce152c496401d81ea1a143e088510f861e943dd87dd006e0e446c9907f1b3e3f741ec83e70a3e24b442181c301b620a40d0875902360072001c201005a1a143e088510f76209479b8c89004e182c30786050006141c3bb808f006a41fc83b82eb06a9023e04e80f111f619041db4035805a0804013891d083203d479b8315075d000e07a802d004e182c30282010962137c6bb88fb011e00d419f8002806b00b401383150c1e1414272854508160ffc01a408f8c16181401384df11f6190434680f11e6e0c54307809d0eee13d469188c701fe09cc369403580f2027401381cf062a183c2828b1d056a1394295829500be19a43148d84800700b410084b11aee009c07a84df0d0a1f0c3d2809d039e0c54001803509ea139424c85370a8900d6100802d0d0a1f0c3d284b1000635dc013809d039e0c543078605006a15141f98504806b152c50c40318546141a016c0270fb20b2401a8315005a030407a80271e6e182c3028201013a194c32380ef082219a404781cf191200c4705841d056236e470e8eef09860bac1d4870b0f8221dc428810280633cdc0478027082203bc0188035062a3bec6b78e17207e405c17580470201023e01382c9062a) (ReplayFast.packedGroup 6 0xab430c82c1066e01e405c8c6d27ee098412190cf15622b044b5927b02e2350c540858919490ab6095803d001a1b9437386df0e8e09f41a28ab115820e0c0b8c12b0072003c00580091de205c455a8a8124fa098a13ec80506820982139cecb1a3e0f5c76b4261862a20dc76d42099d260a220b5c28f027b109c208412b82d604f40958f2f02d604f40958209007a0a24147800b0c5a0fd408884272186133c1bd8ac6827b04f43638209007a0a24147800f001a002c05c8d2f048e00643e488b50c1232d421387470dfa433c07785c916e905ae0b5815084bf18b4708416b807200f40b5813da28200f4104813d007a08241448209062200f41478039007a08ec30682090466097c001812b070505963b6871f0d4a1a6a095c03902ca497c095416582ca00f401c816b83e208ca0b2c03924be2fbc18d839c825704ac0b2817108210596104803d051d04ae104803d051e002c0b880ef189205ac0b28261052204ac03d4261841200f4144412b801a0024095914109f2120a12fc2471ce1082613f82090006093e05080db06363b9210ac6c70c1a06f2104c27f007a00e411d41d78e9221ac6f68302803b10c400e41cb949a06860018076805f068401b802f1c2506863668ef6832b1dcc9f589e28323181c46041838d8e22e20c0c76d0d91036e011934f140d02860c180a1003e3a0a050c18104fe08dc51c81f5013a02840eb8194814309fc11b892f0046422400f827f030208dc51c81f503e64764055892f01b600b43b6827f0476010c0118c6b1996028461d8ce9232a2e9a050c02302620282016c76d240200b441f8f4c81b7010c01181a114d6036c68b81911a310686353837b25f20f6a0c0c181032b08dc13f892f1bb506060c081950046281403c8a0708c602820cac023030213ec00889fb00f2281c505845f171e151c1cf88f08323195c7a8418384fe08dc497802319610606189823704fe24bc011823f13f105be0018c7682cf09fc64740058fba1f1c17782130f1600140f741618ba60bd20aec68301a61ad202ac4cb223a16b48d8927d00aa059a0acc5d5028f179c17a4097812a025c4e6412d8b1204b207ec0fd151104b60688e26803f04b40ac801f0046005c03c8a491462450497e845d0c6a37447d1401f828e010c096801f0046056403c81610c9605bc223815c82df05bc18980171f4611e49b78aed16ad05be5098a19141e150469c4161802e010c011831b06120584223847915da287c1988a2482c3010c78180231f460576a138332828f007c096802300f2051c1c38f731e060c6c3254147828e04b40adc023191d051e3b6812d002e2934983815908f2051c1bf86fb02b63db468e820902ba093c2ee415d8d4a17620adc215002d051e10a8480803f04b400b806d06b20da400f890111fa1db437d872d03ce21b200fc359025a008c00b8a4d260e056403c80430c962c9c183801e825b005c526930702b201e4591812d01420c6c1898af303064dbc1ac81470086192c00fc01f1f45051e0ac8989002e04b403c8b2301420c6c1898af303064dbc1ac86c7149a4c1c035806d120223f45a790811226395c34f81290396323a050c07913ee281c050884f0ff2056c02189cd06d6051c8f7415b942e282c1b69175028f0c240b789f8825b056427140f3830204b40b0401f828e033400f80f282b3056412b86f282b3065400b8a4d260e06e4035806d00f2095c1308901070e09644e681590322064c2ef814f0d5a36840ad80f70c96263c7ff415b80f2281c47089fc82b309840ca838700f2240412f8017149a4c1c0ad87b3126e22a469e81590a3a08dc8ec41598a4e05646a5415b832a09841c38a4d02b64b2413980cd0a9a04440d0415b84c206541c38259139a24040dc8a4d00f209f406688131b4205740ad82d30c9509f603c865524d909ce0ca8261070e09645ff898884c3005c526930700d601b413080cd04e6036c2c4832e84e7156c27d827c84c3095c69e80a704c22df47b342619a7a029c00b8a4d260e051c12b819500d601b413085511ecd09860dc8597214e1d043e890c8828b156c0a2425f9cb209ca0d0c0791202368432a8a7e832b010c0ca801700da2934983806b06fe244c0d0863301a62d9c37d81b904ae097c2d185b31355097e00b806d00d6244c1f788a915d2033470841a180861dc40d0873b174d06860ca8257216a1ca40774195802e01b40218771032a06e415681a125f2097c2ac80ee84bf010c130825f14d6315a12fc043002e2934983806b00da02ac12f86fb122601ec1a981e705f2370a130c043149a184c3968ab70df6262412fc8ef1551068600b806d00861dc40ca806b149a16e40d093410bae2d143098ab71312008c4778c530a35068612f801700d601b42dc80430ee206540d08a6b09f626220d0c8fd1b4106560dc8111032a0334350418785c20b7c5cf415b819a033c0768fbb02b637e20a1c0111d1103a64af82af14fd030e0b2816b00f502962d585a305e9028e1309050812703a404980a31605024e50a8c4d014a29f407489a3012628547668b8b0d8e030c55f411d82223682061c65116f6030c5b740e9814a29f47668b8b03e224bc5c281e915da1d3c11b8b0316f63204180836f07d24c847b583a516dd029650a80e9125e07a45cb874f26323aa452680a5064e2fd2074c0a31dca))))) (q (q (q (ReplayFast.packedGroup 6 0x261a087c10f01c6240c3068a30821f0bec0f8819d05f6175414485010376071c087876d0c122a8c3638293052209140fd825d01fe1be40908111007e06044568d630b2a03b20c0c111120617dc408936509fe104c10b83a3049a0044030858682431db436380ff0df2097418b8121101e08140c043178c9e075c74842fb9cf60c420cec619033a2d6a0ddc5d5062d038e07181f1059206ec44482471cf62f920ddc0e3244e038c1648935045e028c1e38201038e095438486d50db6183436f8035017a19d41728d9081c70b2420082c90c321db408780e324024284a28805b1d8a330427c80d5025206ec1a540e3859224d417d80e30c321b7c12e841085f70b2408788eb17ce1cf454282ab08be1d32164c19d0f2d09866c093a507f5067605c841d0bd20a5420c809d0006199c19b8261059206746128d291ead067619e819c8593000c13f841922fe175402186670ede01e468e898705f6101c6f68a7116ee3c1c7a98cf684c31074001827f083245fc2ea85e9052a010c333876f00f209847838df51bce105c6f8867d0592010c39681611bc90b2613f825d085210bc00b8cf8833b067412e82c8883b1064001917f0baa0a3c14485e9052a199c021841d08e20b2412e842925f2154c471442995e21d8c3689200883b1bcc23c44198cce103604e827a866f16b42d985a5178e0cda205c4c51a1d0d4645b82b28363017c5b441ad836211ac5898351035909460fa8ffc849301444d8416191fa1bec480410382060cfc12882e71ca60f2c72840638eda1b6c787406182c2018c030894a82c325cc02f89e880cf019c370816083cf020c045844482bb175c0e28aab02ba079c37890552656320412485b8880b10146aa8d56880b0f2c1eb8fd08807000c20042cfa8720b3a200caa3045e293442b8ea518bd0ffe551822f1c2231245268856815306d40c980a701523bc40ba43e787ce1faa1fecd89017605b2009c6c10d1d0026004801303f622e2185c66d19a20ffc5c283fd1e7e0c2c011889f055e33921ffcf3f04fe0ff61858c631ad20b6e72182db1c210c2e1858c6307fa50b43268649284e005c98388d918e2095c35f841087fb318c00f8f3f00f20fe447987fb15c6316414486571c8624c449243f988be112451b831b16f50f36815841b1c6d0c2e1fe83cd1e7e34f412b80a700460fe418543cd87fa318c72191410c5e140c78d8c631a7a1ecc0a288d50cc20e0c1e643fd88220ff48a043f984be078a1fbcabf0bda2e121f9c5070b6a0fdc26f43ef87de11ac2368a4687df254c2348950821b2b2408643e98cae0e46011926c804f2e141228026870f2bfc71240c3818615921c2ccfb1abe43f21a8c185228d08563038214864b0e1c1728390854b061c6f9408d8006191c54d4075854a010c152832500ea151c04680c10e2902364fa897b15b201dc1cf835080eb01d4046435180be350203ac07506a227d418d8ac0864b0c9415243518a822042152c385054a0d4452d854b15c10e16152838507de0fa44e543ef854a0e142a583e913e90a961f782a50a920fcc5478add06f62baa1f9c2a50a9201d404643e989f60fa2152c3ef0a4e29841f98a5b0a62297c1fc811113962bfc37c8a5b0ee2295c1cf83ff002e3444152847309f2296424685ff14b90ffe52d8a57073e1dc424e895908c23a1a1f9c3f307f30c5419389ca87e70fbc27d8a6087df149c2a18cbd15ae1be44e58f7507d30c9c18a43e7907247fa039c29500e617942f182b287cb291462b8c11154d0f867058d05175e364a1ecc02103e622fa1eacf811cc23e1479189a51ebd0f3e1b583691399036e05080da800b0b54002419d8e8606721dbc0091d81066e3a0819a876302744d54145836e05121bdc6a706f504060118100875f00a439a4397899a0e5a1d6c5a509450eae0e284428753071425943a7813a1f8a1cdc76d1eb902263148088872f065c274439185aa0b9c7274387973e0b4c51f437f8312323a1a7d20101710d160c581970ea5025e04b89910132259209fc13f23890cee2a0908a864b005c92f4315a09a27ca183c565040a3baa180c047249d0bf61d2904a85f34134528831d14310bde17382e51cb50b0622c899884fb318c2c4896c84e70c4c5ae426386362762102c12b007a3c9c147417188f2323a085c483191d003e01c803d001e01a4102828905260034085834f18da1d043a38336821700e401e800f00d208142f48009052a4fdc147812b219e49ec0b88903084e133c0854171807a00e40078069040a17a4004829527ee433c14482931206002493d812b007a00e46a185030dce4a54344810b84c60c92007c17116b605c4095803d001e00e40068beb1f4248e4139827d18da32bc34182c51aa217bc172842f01221b5c08584091f3109f60078039025648e413e8a95158909f64338171801e04ac01e8039001a00240b88903247209f418882ad952a455a13ecfa1088e09cc147835918da1a0c1a78d510eea0b9470241718512236448c8171230e0a4c8ab41719a6a3e82007c03d051200340078293017201fc6368ac4801f00f4144823d051e04ac007800d01ea05c4021837905fa0ab437386df0e8e09ec13e86eb157a294c19d8aae855b0a3c1ac8619066e01e46368261012225ac5298aaf02721d9417b85270fb105c601e8289051e04ac01c800d0012) (ReplayFast.packedGroup 6 0xc6c5b891e50a76274a073c06b016203ac02186a702220284009807901ce29f44e689cf0c6a1eba073c0430d4e04443b6844723ca150c1ac836f11fa05840738731140208fc24493171efd03ee1e78de281d70284058806b00f2010c524825b25fa03ac1f140ed8ca224ba075c3cf04b60dbc9a640e793ee021c4e740af81f602ba06fc06b00f23d3a067c90102920d72058c0b1019e2864191831315822d740098980819f033c050806b0026111c0558371066220444bf8a1e819f01ac0588f2b014201e49368b0113ee2c1c38d819f019e08fa058c0a101be01ac223807901620c6418d830906d22e3c4fa8a4b149e2894067892281630c6c06f83750c6e01ac22380790ebe0cc44088a1f149223243638c81148e033c453912d121621c44348a4302fe4d94410885320de28ec2aa81d1070219941ef920302f628d47788431085e02c206fc06b088e037c18d8a05142e0db45b840df8636282a067c63b125d00ae01583a0819b1b5c18a40cb81a20b6205bc4f7262502ce0da806b1679020e601882b28a501fe035847880df034446c406d836a494c0c9817480d706e4009931480cf356c51c4065a8de1ba2022c05f035900a60218110802b0ebc6474007800e01144448245077e019c03282a709ca40ac00a83351ffa0eec17680291dee175449a9159028d00a68198c8f008a019c0c48d6b000e008c0e680290432173c0e987bb0fba01ac0368e8703762132036c2050fa101ae81986771f8a16dc06f82ba802b01141df84e52056001c4448243048a323c03381891ad601942f38023281a4fe41e08f310c2a01fc00a83b7041a40c42ea82cd1dee3f1417782ca80cf0114032806d045a0b3c0038083013e091412384410ca20114032806b1ad6323c036822d1dee01bc1d787bb104a179c04e84e100ce40cc05b8e1901b202cc07280e71f8a40ac33c84970a121e42059c06d000e020c04f804500ca08b477b85e7013a19441238067206601ac6478023016502de02280650bce02740418651000e027c1238067206601b41168ef700d6323c011812b01673a1c0dd884d0b6a40aa041c04500ca020c036cffd000e134469981e280d73a9498640658cda323c32c8045205e0efc0328ecd144101960228c8f03122a7c1138d6a808b02cc0358c8f008a384c0328d6b044602ec036896b22723a1c1738217206501b6185896e80cb01140598c8f007601b488d866d00c901b6647820b1c863cc2032c659153d01160599013013a001c10081d903b602dc11682311e62009c6b5804515be1f343c6806b191e384c88980bb00da019205bd01301660c2c81785db0402323c70980b704563cc456f87c710b220cc81840b7861601ac6478d6b047202ec0f882c0816747e47a1800680db0c4c18d899480d701ac06a802f191e008c77b8bb90402293481793530f7e1f6c05b8c7b206101ae06a8c8f149a1964817801704563cc400381db2062071470988f303d63d2412f86cb1249001e003806a808f02847724007991e09fc036822d1dee08bc6b580b3000e47e462c804681670ebc037c5cb2061011e64782371e9201b413f822f1ad6001c8098047072608b477b802900061eec06d81bb025638bc06c81c11c25001e0368c8f046e01bc0c6829b04fe07c4050822d1dee000c01190891dca001c172903280df222c647806f00da09fc0f9822f0006071c03d80b31f3e244c09581bb01b502ce0368c8f04fe020e0f9915280df01b4647827f03e602d48a9406d991e09fc11b806b00da0a6414e818d032e02cc0418ffd013a3bdc7988201191e08cc986901315be1f2c3e387df0f760404743812b04c6032c7e28a23205501ae035903080db01bc036903080df3bb4647406d80d608b4010406b991e40bc33683e880432d64708401f93ea0db44ef4013803e004c06682970511004e7a081c902ae005c035806d019a033c076806f01164be43168aef00421ffc07581230a0a053c2888013003e005c0668157149a0b5a0a7c0cd0392005c036806b0042033c3ff812301d614843a0820881db03b40e4801700d601b419789a9029e3572197c4790ec6359423c801704a246c2076c0cd019e010c00b801f102607240ab806b00da2934122802101da03ac1978b9b09be226c2a9867d1e5a10b437a83b50b910cbe06780cd0392005c036806b003e091401080eb01da010c4098157149a00445cd8e8d068e226c2b183ad09fd08260ab8a4d0e924cda0abc157002e007c0f4914082af005c066801f0716007c00b8a4d260e1b74371820900d601b406680cf00f251bc3a883c7029e35941cb91b102ae0fec19782250eba4c121fdc017019a033c33e929507d62a820abd45b01de055c3a591ba878f0f1ca2d8906878f4be498482890aea1c42104c0cd002e0824352869f078d082610486ab0d46005c06683c79136007a104c01f0a0e11cc94880cd28b6082485a82979c860a5a1d1c20524ed0cf617182d11cf10c861218bde848336d418c824084c703943e887f108b5096e4e4825b0642098a149c6971f720a4a19bc8b7037903ee59980f901f629ea18bc69f017a06f217dc5cb19c10a5678b878716a50a4e4869140842f0a542f185b10dca02942d6847b08220a542f185e91d020a542f480b883f7010c2b141bb9ad604c4743419d8bd2043c17a41818bd2043c30a41218912)) (q (ReplayFast.packedGroup 6 0x104426c814281b3056477440b39ba6003a000c3270002085c06c80fb006f00dc05940fb82b6000410b8e3b1b7e087c709802f0b8603640e987bd0efe452c70f80fb1b5236fc70982171c76087c2e1802f03a61ef43bf914b1c3e1eec4128c8f1eda16d49008e3709c2246c2cd816d043503ee02880d7237903c670982171c7636fc10f87bd0efe452c70f80511c26323c7b680130b6a46f46ef400181b20004076c4031545000671d8e131c7e173406c80051b7e00ec7218dcf042600dc437860110b2217c42e8dfd0f8e200c42888491b52039474d88410962039c1d0830d000207ba01bce43061601446478013123d00167098e3f0b9a00dc17286ed043e48343dd87c11c3e214407385b509ca373c0028dfd0956132c20840e79c7e38dc8fe879281bb109c71c40d99a0204c46d480d91a0204c46d48411057a323c1c48e0681b3136420840d78026323a06ac1a506be0e3a068c0c11631032e6bc8b3f07ae245205bc00302cd02ce0078c8e8163000c11c40ab81fe13ac12440a987de3aca050c30b001d004e0508013002202ac69e8acd177203b403c834d001f003c00880a904022ee2054c00f014202c40548ab08163003c050831b13ca02a60f48a1a80df11e40f1400f80de01fc5ad806f0ee64674037800f0c8e01fc04e86030c121d1c13d819b0152030405b80b1016502de4b78323128d02ce1548ad2816301bc03f82a914ae160c567400f80de01fc323827f013a1ddc05884f909f628ac63b86030c12085c3a386df04f6231c25386470182456c2b491f3068e003c6428252816301bc03f8b5a815301bc03f8ad9055226ca053c647234a45fc041c217021d01be737831b00dd009e0ec81db03e2009a03fc0030cda05bc6e880030032127a037ca2f055e251a035ccfd1b41019e13c870d05f500b620580a28027004400380130022019c6b48a4d00ce3db490084e100225034a1382571cd6005c0168439260e095426082890822022c97c8a0d0d6e142406c806b0962238a035c6850f76209424883cd20d9019e0088e431e8d00b60088e1080270354008c01100261b7c06b401380260044016815100270044009806b04dd004e00880130162076c3608f348027004c11d801102a200b636383108023004c0598010804b16b42f4931c80230044016806b002601e403380250ad6023c2b38daf159612c4284851101fe1de436a806f0e8e30ec1508c610b5e106c64185c105ce0ae40988d6d01ba020a037c06b004a023c481892f143501b61c186611b410096008802d00d60094008802d00d615aa012c4cb0049019e8ca8010804b159c75b922b14510046077801324be0044012806700da1754037815111b24762037c011004a019c2d285a100263aa403592f900de1414283849909be492c27981a90aca1f3c664842f078901be03680b105064be400885d5004a019c009802d19da198446c8a390f9e0e64481406d805a2ecc0584067805a02c4035807903b62e6c14782890c1a03441c18c3d25f1009600880130ba6175c11d80110bae00b4058828f004a004c754864e802300442d680b11e6a004418880131d5207f4182401180da02c45a68013254a00b42dd80110d02089497c89670515004603680b1169a16ec00992a5005a004487f92f905160e0c1ab88fb060e137a008c06d005a02c4008828f004a0e0c0588b4d00263aa4181914100de0c42008c11101622d3400992a5005a01ac008828b070601fc1ab401181622d342dd811100264a94016806b0506029c3308da100ce0044057853d0a7e23e44ed40a7822200b403586ff06a601fe47d9441014d01b607780b100da01fc125828903b2004c9528591169a02a41f6924b14ca03c444040a98b6602c403f824b0e06004c952859105e20a2480f802d00d601e431487790c4a16bc05380b709bd029e9148347002101fe0588b4d00264a94754802d00fe0a2c1c181b524a61aec0ba80a701520e8c13a407f8c5a03ba036c5a30162004c016806d2232497c4b0406d805a02c4009806d00fe0e0c077862d051501fe2d985a30162092c1d8406f8026032c11d4067802601e46d08f6f1ac2221c0988142805b00b40a8806f0d3e1a9405e806f0dba02c4037869f0d4a00b4159828b00ce0c42016c06f00d6004c50180fb0d4e01fc01684fe80ff03440c8402d8026280c07380fb00fe01ac11c802d09e611e403786a70d4a1db445b91b9038605f2016d40d086a0eec1dc802c81f701bc10b807f002601bc03582390476175c28280fb0f9e503421a8c1901fe1c8c07740fb81ce01ac72f84f281cf004c754407f80d609bc36e806f80fe01bc035850500de004c0588151140603ec02190cf0c5e0c1c0fc81f7033a2e6c11d881b03b2039c1bc83a70e59039e41d842f07c901be037806b01cd03ee037806b2282039e1bd84f70b9211e2037c06f0086039a037c06f01af02c48a081e902a101be07d806b00de035a07dc0b100d6004c03c84ff01d60c4450181de81d70e6c8bc88ed0c5e077c0c040e780d61ccc47588e281bf516415f40b181be0284058806b088e010c075876d174e149c0738b71143e20441438b4f00de0852073c35902c230da06fc06b016203ac02193650d4e0444050844701ce287c05780fb09c6037c3638da10c6a0acc31d91c481cf02c407580430d4e028422380e7079e) (ReplayFast.packedGroup 6 0xf620f1c09d07ed025e01b8096803b027400e4195806e06520efc09d06c903a601b80e883ab00dc17f4105806e041201ac09d0069074e01b82b683a300dc17941cb806e0baa0e4c03717f1071e04e8f7a810b027404241c5813a225a0ccc09d0331070e04e8b92838300dc56441bd806e26ba0ddc03704e106e601b87d6836b00dc50441ad806e0ca20d4c03714d9068604e8ad0833f00dc5da419b813a169a0cbc0371951064e01b8c0a832300dc4af418d813a14920c4c0370739060e01b8bee83030274463417f813a1e0a0bec09d117905ee04e88ba82f300dc8d34175813a22ba0b6c03710ad05a601b89c282cf02740de4165806e252a0b0c03712a5057e01b899c82bb00dc4cb415b806e269a0abc0371331053e01b89a0829700dc4a04149806e25aa0a3c03712f9050e01b898c827b00dc49f4131806e2512097c0371291049601b8956824700dc4d6410f806e251a083c0371305040601b899a81f700dc4d140f1806e24f2073c03712b5037601b895081b300dc4a640d7806e250a061c03712a9022601b893a80ef00dc4e34071806e11f202ac03708fd014601b899e809f00dc4a7404d92020584398404b867a099201cc03b006e01dc02584f924020024564814b0dba16542c4804d00721dd442b847d28b602243148dbd249605d469d809d058e05945d9404d807600dc03b8071009e012e10b82348077014407380d9006e002401d80711592390c061810b0bae012c026809d0b2a13ec8a082930696049402a91f6818700dc03b80d9007601c40808ac900a246dc721815d024a030c0bc850c818700dc721803b00e20144564807702ba04940a580f109f24502028c03701ce03c402880d900ee08c42c48fad1f02105c7d9405181ba036401b803b00e2014403b823110ae390c0618f9101ae060c080938d1eee12fc07884fb0a19035e06c80370012042c01d803700e2014406180d902023e2c7c880e7009601342c985951f1e45041a5870b0e560be2061c0dd01b200dc01d807100ee215c72180fb030604041188c0f0792012c028804d1f0a4e340618f690e5e0b8438782731431030e06180d71cd243b426f850c8203039c06c80370012162408540fb81ba0f2406c8037007601c403b8231009a01440258f850dae024460882e104da030c7b440dd806e00ec42b8e4301ba28c2078c03701b2002408540e7806e0b6a06ec1831435036601d803700e2014403b8231001e0c2c01b80091c8647aa06bce6907aa22649d483c91e4a398c7c889a51ec1004600892a0816f01fc63740b38d8a3832052c1dd1d3e03ba050c4051f963f041e88d5280f7000c6a3407980fe240a033c0110905017629c81a50e6e0f9c1b9840908410156018893120a900de00880d6805f25742378a8c80571f3c1cc400980f201dc001800913c61dbc060802f06b22404015828e805f002403c80770006278c3ab801300ba030412d8a49087e469a015c0790006215c92881ff0027072c009401588f20012009cd590013002403c80770006215c23887770cd62d0ca2d400980f2068433640058012001433640098cda104405b8797051e0a247a18cd1016a375c2768169176500162ea800322b23242000c0011c7e002410b866c800300dc6df800105d2381c348813d10f900060028d010d22002471e8e13006e36fc2e88001002600bc1108e3b002a1f0c3e0880310a200ac1e582c920be104470f84a91116179c71b80e7284a3b0c36a81690c6e029442688951b5201ec2c68b18802b384c01b8dbf0ba20052017ce13098a12fc06e8da880271a440048e3d0ca6384c01b802f1b7e381c03380130c3e188425f91fd1c5637745068e38800b1a4400481cb0009004e87180670f8216744414005806e36fc71d8ee10009002600986d500aa02841bf8d011c2600dc6df85d1001238fc1728c470f8221447ad80e680131b541bf8d01006e36fc10b8dd301660b741688e071bfa00241718da88013034c36e86e309b6205c072946f00120d0432883c0816700dc6df821d1c2617440178001040e07546e787c106564282050c055006e36fc0008e131c3e323c0508bb9042e38fc05980771a0102ce1e5830080ab015470f82011c2600dc6df85d1005e323c01180b280ab080400986d51c2600dc6df85d1005e0004647802303a6003c1df84f709ca050c8fe821701e2374a009cc8f1c2600dc6df85d1005e008c0098e1f00aa0804059c1d30f761f1c56f8dcf001e387c70983cb05020c2a02ac00f0c320c2a009c0130312003c30c8dd28027008c70980371b7e174401780010402074c3dd8825001e004c7b883bf09c213b42728e372632015411a8dd3009e46f40838da880ab38dc70982170b3238fc8fe887b24f236a484e8dfc806f015464780370165010626b804100b73e941d44037806e015607d8e43042e38fc07d80551b52384c68080d91c6e323c111810f1c3e016c93e40fb81f6085c71f40fb9b9e01546d485d51c2604041768c551a0203ec70f85e7111624c417a41019b9e040462a8d008203384c00080551b5204046fe80d921da38da087c4c50b9a0f2c3c48b5282030b9c3d040d980aa36a41738e130b9a000413493a70daa036207dc21107960a5202ace1318aa340410b8e3f01f612c48fe84bf1c72015470f8b2f1b9e04bc0af8dfc81f72cbc05c8001191e))) (q (q (ReplayFast.packedGroup 6 0x2dc6e48aa728d636bc630405580062fcc002800901621f3c20d8653016e35c413e808f2472496c05d8178806b042c22f84610d2601da017c1f10346009c7b640298df6053200dc01b0086003402a846100be00a403185f70dbe100403d8589005e122c230804300260d644e9824d239618ec01a806119e501ee2308007073e274c04a800080c7118402a805f005200345a780630b121184286839f000d018e3b6800d1eb9017e006876d05920014596839a805f00340f080168053015400d801306b2003401484ff25d6080c2fb805f0a4e097431d802f148e0abc8e5402f80260d645b8917b005e288202fc043001a1db40f08ba701d60c4202ac4fb0052003423080950002019c16488de8037015400d81ab010e01ec046844709f6017c021801306b20c4c03187f30fee1ea43ce80c9030a0c6c9ba8a7914e60c8c1c38aed00e1018e8f18062811b021c03d84fb09f2015400d81ab00260d6418d808d01f202ba046c05f011a1e643cd87a90fea4dd48f18bc4811b111c02f80c4810f0c6c01c407b8036323a02ac2c90231006e006801700360b24a348195065a11e200dc01b055e0e4200dc05500be023400d807b143d006e04384f9077e006a046c017001a3ff404f82471ce218345cd4087801a2d9c00b80710806201c130407b802e00345a781a315da078497a83fe80c70c6c53e405580aa11ac48b801280ab15f4014857d0072005c235805f035603dc0098359001a07842938581108e21143d4910901e604d2017c00d002e07845a7914f0f2a04b410a402980aa00e4021801306b2003403d806326de45d4223846b005e149c431802880c7010c009835900c6005a03dc04306360222031ce75063602344eb4055808600e418d89d48073004c1ac876d008600e4011805500f6018c9b78a7a80c71db402a807b001a09540218ba70a4e008c009835900c636641648087169e287a031c087029e1da40a940398072018c408407b888e06ec0e882c921d1018e00980550086005c1ac800d00f6018c9f3852722e9018e37c80630a5e45d203dc359103a039a031c81d00a10156021801306b200343b6821114ee2db4293852f0e561be45b5403980260d6401c8055016e055c73a8b6c80ab00340f0806300aa004c390825d0e8e1b140cd920100ce0c2a031c00d00aa06ec03388d9001a038c00382a320bd01563b6807a8073004c1ac8af71602051c235936f008e08dc92d4013802600340314029881a19c2009c00d0e66004c00b8589191d004e00b800d186e157401b400d842e1a7c352800d017a16ba006c00d002608ec0348029014a1a9c021871f0df60aac1c38da0801b02b406a876d0e621d2c3b686a5015a03540e38013007207948578d31001a286c11c8c1919fd00a6353802880731b7401c81ff0566002c06a8b4301dd00e63b680d500161b7439886f9057d004e0098039023a16bc37c86dd0eda38440b68dbc807300e402a811d0d4a1b740b382170d4e346c09d411d8d3e1a940ba8137023a015601c8054823b010c35381110d4a1a7c09b874b042e04741858c6f01fa060208ec76d0bd649fc83481ee81ab1a7c35280bd0e3a16ba052c0a50b5e1a7c35280bc815f09348f787f70f3a28440af846703620312052c6a700861bec37c80af14f2057c5af811d1702029412681b90ed203543fb87b10ec20d7c09c8162823b1a9c057804314f21bec5af835f0df22dfc0af852f22f6157412640af8df61a9c02182190d4e010c38f811d0d4e010c10d817d0fca1fbc05791d504820234074421b82fa1f943f786fb0e3e1a9c02180a50222072412682190ed23684074838e82fb1be437d871f0dd61a9c02181110432368410d82d3067102963b6817d0149086e51380f7150502963a5874927d6029210cc35b06d62a0a06aca7901aa2d7a10ac1f10a0a1e545c2819b046e0ffc57a4035856600d2109cb17029d07be35281ee83af1d040eb4211801e3d6200ec01d1acd08268508e7c83f3118c19d41d78e96075a0fbcae3000e0f5c10441a383e2009c1194143834e068c0a141f385ce0f4a0eac5fb08da06420d6c1ad000100b61ff802c803701c4185400d8d9e003400d81e503f222e2016c02d000d065e0cb831b03e5066e11a803b0471063633f8c0e83033abc647413b8d3e066c0fb80bd0bea07d4188405382a2005e00b81890636060a00bc01700a63cea00bc2a9000a111c69780170032182420c86670e8e1bac0c6818107120e3406083230112075406e81250262013c8429231081204ea00bc0171b6e088c1f04053800a34bc3b98647233a18243a386df0302014c77e858910c203ba029c773233a191c3a3818d042210648ce8053194908461098709063608443b98647233a45643a38447031a03043d642118422084e0078773063627d4164919c842334bc77e84f9077a003c27d8773063627a44f589e7233a1a541d28217073e4072106ce1124d61042105ce110822082c301860900a6191c48881de8417104426c8e110416190432289bc8417104426c8c9d0cdd08261c2840f21f9081e10b83d284030a4444d410b88c2117c07d409d80e20fe4003408d813a023201bc037021500be01b802e83ff02741a840a9806e02a2013c09d004d07de04e831683e700dc45041ef813a0cda030c03700c1043601b810c83d700dc1f941e9813a) (ReplayFast.packedGroup 6 0x3601381f118ea08cc02a83fe801700dc01c815b001a039c01f800a807300dc01c8178801700dc0ad804d0016039c0d3815d0dde0d9c0fc403f806e0134003800b1b9a00fc022c0b7170a065a006c037001a01140ae400d80c20032022c037001600340d988cd02b601341b086ef03f100de02682af006d00ce0768232801b00cc2938063269a01c4005800d03d900ce0268063028e0abc4fb800b0ece0114005806313ee01340a3934d00e208fc3639319031645ec0198043019e0d640b9400d801a0782038c0630e35011607a804515ed01861bb91c0809b01dc19180c901260252005c0ad006d001e23380db02ad000e0018589000e0184009877107560a3c0038771013601345b14007810601843b8800b001a13e40f080070481002e00580611ba9002e005807103c21dc404d8085033a2e9a042c00b00e207d4042408380c2031a038c071001a4502005c0710016003438f80a50ee206fc00690a104fa2b0a005cb6700e20824005407180c2000c3b880710252140c900800d27ce0e6c8c888630df602c40418d3b00cd02163b8809b03862e6c5d3407180e20c0c06987710e56075c0308b67245207c418180d3068e0902038c6c70da2140c030c0710006019c030800d02a21aac351817503c64502038c07100460184006898880e315643ec406189ea15648bc87710e32026c06f85590ee21cac37a86f70e32137c25780ee8017019c00140078e5609ac1a3400380061564208400380060184518400380e20184005809b073e001c088800301aa081c5cf40718a36018604d8071019a0444030801b08be06441584061819a044407e8061024501c604d8111001a2d9c27c84111c221634038820d0ce616cc57c407198d237ac003841519ad002e04d8193007610442ac80710016323c05c800f173e130417280da80e3026c3b884110ab2153c0b6819301da384415883f107ea219407e864901560c2a02bc2050ca202d47fe818f00ae22b2031c0230029016e2c980548057027c0b84011802a010c015831b002100ae03182af0249004602d807080173844002c02b0aa6003439187292206002c00885270d22021407180051af6077435c80a704ee00040d680c5139a025c0d485f902861b62071c7290e460044005802b0aa6440c042828f000b04cc002408587d6022c642833304ce0a2c00080e5139900ae97c8729051600340428fa50abe137497c800b00221ca407189cd00560004072c0070836342a071c72904b1021600580850d5607ea042c00b00221c7439181fb0d4602140d0400b80221ca400685590a9e026c97c8fa5112a0fd48a8800b01c6175c14590ae81c70a3447e86a8810b17ac0424035a5f2045a001c0030069036e001810a81ab000c0ea409d80060272054c0030151034600188e4819b000c12640c980062a7a062c00324d9030600180da817b000c97e40bb80060ad205cc00301d1024e0018092816f000c0e940b38006072a058c003033102be0018598808f000c02340ad8006084a053c003037902960018a6e812b000c510408f80060622046c00311d1021e001830e80ff000c0b4407b8006058203cc00301f501de0018a1480e3000c5cc4067800601c2031c003149d018623382b080bf00f400a405b855e056a02ac00300cd00fe0018182806f000c01b403d8006093a010c015003205ac00c8411084e384411b827f025600840728e2f011607a2010c003042e3b74023401995fa0064001893500420a2a00cc003126a175401e8217050638c2008c003002100560018c8f0fb2162401b4009867e0bdc79040058aea016c00987108007001400a8003017203bc0048aa70cce0c7c00b827f014e45fc33e85d5016a0a3c06092090705002600a80ef0172002400280030bee08a403c83d107ae383c21e9201148a02cc0664009802a00241ed40158172005401f842f0006006410590a10876085c32291b31dfa481c8ac805525f100fe00c80150bd21914001805f280600fc304800310cd017e0018015003247e421984710bd219148d98e7d011600fc3048f44807f077c6484019802a4fac001803f00320d5473e403f802a10bc336403386b2017a015c1b5020e119459040158056000c38d90b5051242d400180b90c8e00cc2ea85e90b0a00543bb8121192100ce3358777002900ae0018255006626fc3228255000600cc01580b9007e19b202ad1f903fa46c40f5403f80aa049a019c02b0cda002401582550006082c68e808b216a319c8a680b9007e0d3c19a88a3219d00ae0158d1d00661dcc12a80030172191c6228e6d1f2e046a02ac5e92222175400581de806700ac0018d1d024e002401580b90f9e1af4518402ba16a09548a692f90e0a11c498b929b0056000c1aa402b8e8e0652001c0090056015403081cf000610bc019405580560c7a019c653247202da015c8dd000605bc0048647234a02c4019806300ee021c03d808d039e015436b8c1101220b8433e843300fe30ec0158b1909b20f7408a408d9906003a03dc003001205bc058806300f5021e020807b92da003a03bc16f001200cc32380ef008203bc0018647234a03441f240638006191c8d293c5039e16d43e780ef087a4bbc26c83e480c305bc00a405f8026240202ac00300aa392402a8653016e0024058800317e60a843e781ce80ab000c00480550ca6)) (q (ReplayFast.packedGroup 6 0xe41a182df1271002e001800700120a0c000821703b600c401d8889005200e2004c003000e076c01d8001001208b400a8159001e0034051800b05c22f9a005c0010015003600480010006076c17a808d015e0034145802f00320d2402d837c801b000400181db045a002e05782830e0100260018007007600246478035001d00260018007007608e400a800f00161f3c00083e48007000c000937a800703b4012828f0512066c001800f0002002489b80ef0f9e008c12180070002000c63a928b0042021a004c19b00061f2411d800d195e07042bd8b970589000e0038b770476007c0e089188003000400b8014800300e40008003000e0a3c01d822d004e065c01b8011007e085c0c380be80070004306800300760a0c11681d9004e0b0c444845b032e025400d846d070600dc0a2850d002200fc10b802c8007001c000801d00662f340018011042e040a001c4f9059d00060018001000e0a3c01d800909f2480400940098002001c14781d903b600ec14580030346091c47b82011d2a05ec0c680ff00060024009c0111bb100260099201183a1294286801101a2061c0354001800200ec1418b851112065c04a8009007e0c2a004c46d005601541fe4001800e000c11d81c1021a0a240f88243012a0b1400480011b660086000865705a6008201bcffd1a661344037401f9b66007a001c19b000500060008284804b0004260402380024dc2010c0011dc5007e0008e4c803b000402a84c08003004400f8217003a073411d8069000100760088021003a001a010c10d004600940e680070096008401b80731d32195c05e403781da39ac0008037039a001c02580251d32195c04a4037800e00940079157055a08bc7394025800e0b441718e5c804707040109055009239ac5c280008043043400fc33f000d007616e80228007083c000c04502a200041ac80130039000604780c90002000c4f7846f00ea2dc2001c003003b023c00f8001035e27d406480bb00ea119c09f40198bca0d14012401180be00640218011006e08cc2f48021007a0a3c91384270dbe1b9c30680ef01160072021c011020900f60088288806f0044086828e8033014c00a401180860054003801900be004401b84fb09ea44fc0278027213500de00c84d9006d004600c84d9006e017c00c810909b2010c00a812b09f60044007841101de00f402685d522720234698403d80762cbc3e78c6119061c2c065403780aa104200cc015007a011c9538e55008600ec00a812b022206dc0bf9277121e015c0078037009a134400c85d52272454c0e2803f0a0500de003803b165e503401b404f801e001c01d9139077e00da023c047002a04ac08980e1254e49dc7fe804d22a622aa026c19b00a5011e597803b002a01340074043802a085c01d91ab0472003c10b803b008e013400180432269013602a807f03ed010e01d804304f9011e208896d0f9e03ba021c4f90085011618d8006808713ec3ba8003254e49ec1e186c300c900fe033803909f20efc04f82510ca21d8c0f3827d0c1a077a01cc00f002900de64182d5014100d60f98d8c805f0a94003402998760b4c050402385c63682004c007021a0704004932b0095003619280068017380c61d400180f6002c044802f01ba118c006813d01320154000400d8046049403d802f01ba1d9c006804f006e00e401a8441025e18f4215813106f200a201cc0f10632001a01bc055005f000c092802380f618c4017800d009e002c044837300ba48640608023025d00be006804f00160224297853901ba000c092400d807e003409280370262002c0448003034a037403d8543282a00bc4228165000e44241b1403782aa3052017c37b02f10036005808900f61c2400680dd005e18c42a5803702620c84121819f039204fc047809f060e2e140338ea314ca15340c84037821e002c044854b00f618c4017800d01ba1d6c2848141047a00dc27a854d01b20a7c04f812f00ce0bf201bc00b01120d9c2a5807b1652224440c875b0c620504087825502ca0e7c211841f00fa188c04087d30f0a0e54212809c805f002c044807b016618c42a580238ca202d403d875b0016022404f9209047a0504098400d80f6118c00580891b9a15f4006808e8017010c0928023001602a406e800706da0cc2011c00b011e008c09e800d801a065a005c0070016059427d831d0185002e0018125001613e40bc400b80f618c40058695000d002e06c8039008a04c4377803700f61d6c389888d111e20d442a810f001604bc31e811f0afe229c32e80d701e204f42fb802e808b018401fc063027900e603d845f021d00de1b680068017043c1cf8547096201ec22f875b0c62002c418882f102a223420f83b30a661cfc1ef8359009e50f4098400b81b2043c1cf854700f618c426384c9090a121c07a804f0016205444783b306b20dcc0bb80888017043c1cf854700f6117c3ad8631083e0f7c02c922b011204c40a0823d08ed001e003804d055e0052003c14b000e0c8c0a44007801600dc0a581ab00f2001c001815b0c6200e4073819f0a9604fc27d803e80730054005800302b600dc023806d00a200e4022406d8eea44540338aed032d011600580790006056c4678891032e1fb45768100807f002c00180b902220114036403986b20d84145824302b900de04883270295) (q (ReplayFast.packedGroup 1 0x40a880110012000c10b80070076000411c800b001a003c0098015082238440029134802b000456d87cf008203ba006c00b0012085c001803b000e) (ReplayFast.packedGroup 0 0xbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30581 : (runProg 6 (evenMask 217) (s30581,get4 s30581 0) p30581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s30581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7715,(R u1 Z3 1)⟩,⟨Z970,(R Z4946 u76 76),Z970,Z970⟩,⟨(R u38 Z1930 38),(R Z6031 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2671,(R (R Z6982 u70 70) u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R Z7852 u118 118),(R u1 Z213 1)⟩,⟨Z1102,(R Z5114 u90 90),Z1102,Z1102⟩,⟨(R Z2081 u100 100),(R Z6288 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2946 113),Z7127,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z482,(R (R Z4384 u90 90) u100 100),Z482,Z482⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5336 u90 90),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6724 u70 70),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3164 127),(R Z7256 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4787,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5568 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6856,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,(R (R Z7528 u88 88) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7742 u98 98),(R u65 Z34 65)⟩,⟨Z986,(R Z4988 u76 76),Z986,Z986⟩,⟨(R u38 Z1946 38),(R Z6068 u70 70),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2707 49),(R Z7003 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3988,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u32 Z1193 32),Z5200,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2119,(R Z6444 u118 118),Z2119,Z2119⟩,⟨Z2994,Z7155,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),Z4502,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u28 Z1410 28),(R Z5378 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2344,(R Z6754 u98 98),Z2344,Z2344⟩,⟨Z3213,(R Z7292 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z759 15),(R Z4822 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1736,(R Z5614 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2525 113),(R Z6890 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R Z7549 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7766 u98 98) u118 118),Z88⟩,⟨Z1048,(R Z5045 u76 76),Z1048,Z1048⟩,⟨Z2027,Z6128,Z2027,Z2027⟩,⟨(R u127 Z2834 127),(R (R Z7025 u70 70) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z372,(R Z4096 u76 76),Z372,Z372⟩,⟨Z1274,(R Z5234 u90 90),Z1274,Z1274⟩,⟨Z2154,(R (R Z6564 u98 98) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z7195,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4737 u76 76) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1480,Z5408,Z1480,Z1480⟩,⟨(R u38 Z2362 38),(R (R Z6796 u88 88) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3248 127),(R Z7413 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5783 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6913 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7588 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3810,Z7804,Z160⟩,⟨Z1082,Z5069,Z1082,Z1082⟩,⟨(R u38 Z2043 38),Z6212,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2883,(R (R Z7085 u88 88) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1301 28),Z5297,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,⟨Z3108,Z7218,Z3108,Z3108⟩⟩,⟨⟨Z694,Z4763,Z694,Z694⟩,⟨(R u32 Z1504 32),(R Z5529 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2395 u102 102),Z6835,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7492 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4924 u76 76),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1873 38),Z5870,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2610 49),(R (R Z6944 u70 70) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7632 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7728 u118 118),(R u65 Z19 65)⟩,⟨Z974,(R Z4950 u76 76),Z974,Z974⟩,⟨(R u38 Z1934 38),(R Z6039 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2684,(R Z6988 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z5150 u100 100),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2086,(R Z6312 u98 98),Z2086,Z2086⟩,⟨(R u113 Z2955 113),(R Z7131 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R Z4408 u90 90),Z492,Z492⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5342 u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2295,(R (R Z6729 u70 70) u118 118),Z2295,Z2295⟩,⟨Z3177,(R Z7263 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),Z4793,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5573 u90 90),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u108 Z2491 108),Z6866,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3352,(R Z7533 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R Z7747 u98 98),(R u1 Z38 1)⟩,⟨(R u28 Z990 28),(R Z5000 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1999,(R Z6079 u70 70),Z1999,Z1999⟩,⟨(R u113 Z2743 113),(R Z7008 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4018,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1199 32),Z5206,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2131,(R Z6536 u98 98),Z2131,Z2131⟩,⟨Z3005,Z7167,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u28 Z1414 28),Z5391,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2349,Z6761,Z2349,Z2349⟩,⟨Z3222,(R Z7317 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z763 15),(R Z4828 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1772,Z5635,Z1772,Z1772⟩,⟨(R u113 Z2529 113),(R Z6894 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R (R Z7555 u88 88) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7772,(R u1 Z104 1)⟩,⟨Z1057,(R Z5052 u76 76),Z1057,Z1057⟩,⟨(R u38 Z2031 38),Z6140,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2846 127),(R (R Z7034 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z378,(R Z4106 u76 76),Z378,Z378⟩,⟨(R Z1285 u90 90),Z5244,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2162 u44 44),Z6580,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7204 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4743 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5414,Z1491,Z1491⟩,⟨(R u38 Z2366 38),(R Z6800 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),(R Z7446 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4902,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,Z5823,Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R (R Z6918 u70 70) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z7593 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3827,(R Z7815 u118 118),Z165⟩,⟨Z1086,(R Z5078 u100 100),Z1086,Z1086⟩,⟨Z2047,Z6232,Z2047,Z2047⟩,⟨Z2902,(R Z7091 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z446 65),Z4282,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,Z5307,Z1306,Z1306⟩,⟨(R u108 Z2219 108),(R Z6704 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u92 92),(R Z7238 u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z707,Z4768,Z707,Z707⟩,⟨(R u32 Z1511 32),(R (R Z5544 u90 90) u100 100),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2399 u102 102),(R Z6840 u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7512 u88 88) u98 98),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z917,(R Z4930 u76 76),Z917,Z917⟩,⟨Z1911,Z5964,Z1911,Z1911⟩,⟨(R u113 Z2624 113),(R (R Z6950 u70 70) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R Z7691 u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7733 u98 98),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R (R Z4972 u76 76) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u38 Z1938 38),(R (R Z6048 u70 70) u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2694 u100 100),(R (R Z6993 u70 70) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u38 Z260 38),Z3878,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u87 Z1167 87),Z5173,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2105,(R Z6368 u88 88),Z2105,Z2105⟩,⟨Z2965,(R Z7136 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4414 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5349,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2329,(R Z6738 u98 98),Z2329,Z2329⟩,⟨Z3198,Z7275,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),Z4797,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2495,Z6878,Z2495,Z2495⟩,⟨Z3372,(R Z7538 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R (R Z7752 u98 98) u118 118),(R u1 Z42 1)⟩,⟨Z1012,(R (R Z5019 u76 76) u100 100),Z1012,Z1012⟩,⟨Z2006,(R Z6091 u70 70),Z2006,Z2006⟩,⟨(R u38 Z2767 38),(R Z7013 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1205 u23 23),(R (R Z5225 u90 90) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2136,(R Z6544 u98 98),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z7171,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u28 Z579 28),Z4672,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1464,Z5395,Z1464,Z1464⟩,⟨(R u38 Z2353 38),(R Z6769 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3227 u118 118),(R Z7355 u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4865 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R u113 Z2533 113),(R Z6901 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7563 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7781,(R u65 Z118 65)⟩,⟨(R u87 Z1065 87),(R Z5056 u76 76),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2035,(R Z6164 u118 118),Z2035,Z2035⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7043 u98 98),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4114 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u28 Z1290 28),(R Z5270 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2168,Z6600,Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z7208 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1495 u95 95),(R Z5514 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2378,(R Z6805 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3258 127),Z7454,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z886,(R (R Z4911 u76 76) u100 100),Z886,Z886⟩,⟨Z1828,Z5844,Z1828,Z1828⟩,⟨(R u49 Z2551 49),(R Z6929 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,Z7602,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R Z7830 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z1090,Z5087,Z1090,Z1090⟩,⟨Z2064,Z6252,Z2064,Z2064⟩,⟨(R Z2910 u88 88),Z7096,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4292,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1344 28),Z5311,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2235,(R Z6714 u70 70),Z2235,Z2235⟩,⟨(R u63 Z3137 63),Z7247,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z716,Z4776,Z716,Z716⟩,⟨(R u32 Z1515 32),(R (R Z5549 u90 90) u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6845 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7519 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u87 Z948 87),(R Z4934 u76 76),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1919 u102 102),(R Z5991 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z6955 u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7696 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7738 u98 98),(R u65 Z27 65)⟩,⟨Z982,(R (R Z4978 u76 76) u90 90),Z982,Z982⟩,⟨(R u38 Z1942 38),(R Z6060 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2698 u100 100),(R (R Z6998 u70 70) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3976 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5194 u90 90),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2110,Z6408,Z2110,Z2110⟩,⟨Z2987,(R Z7143 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5359,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2340,(R Z6746 u118 118),Z2340,Z2340⟩,⟨Z3202,(R Z7288 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4816 u90 90) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,(R Z7543 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7758 u98 98),(R u65 Z63 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5034 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2015,(R Z6099 u70 70),Z2015,Z2015⟩,⟨Z2775,(R Z7018 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z359,(R (R Z4068 u76 76) u90 90),Z359,Z359⟩,⟨Z1257,(R Z5230 u90 90),Z1257,Z1257⟩,⟨Z2144,(R Z6556 u98 98),Z2144,Z2144⟩,⟨Z3018,(R Z7186 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),Z5401,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2358,Z6786,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z7395 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4890,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,(R Z5771 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R Z6907 u70 70) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z7578 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7794 u118 118),(R u65 Z129 65)⟩,⟨Z1078,Z5065,Z1078,Z1078⟩,⟨Z2039,Z6192,Z2039,Z2039⟩,⟨Z2875,Z7050,Z2875,Z2875⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨Z1297,(R Z5276 u100 100),Z1297,Z1297⟩,⟨(R u108 Z2175 108),(R Z6647 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3092 u44 44),(R (R Z7213 u88 88) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z688,Z4751,Z688,Z688⟩,⟨Z1500,(R Z5518 u90 90),Z1500,Z1500⟩,⟨Z2386,(R Z6816 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3265 63),(R Z7472 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z902,(R Z4919 u76 76),Z902,Z902⟩,⟨Z1837,Z5859,Z1837,Z1837⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6936 u70 70) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3546,(R Z7616 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3848,Z7839,(R (R Z193 u76 76) u100 100)⟩,⟨Z1094,(R Z5108 u90 90),Z1094,Z1094⟩,⟨(R (R Z2077 u100 100) u102 102),Z6272,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),(R Z7105 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z4301,Z472,Z472⟩,⟨Z1381,(R Z5332 u90 90),Z1381,Z1381⟩,⟨(R u108 Z2274 108),(R Z6720 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),(R Z7251 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4782,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1535,(R Z5562 u90 90),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),(R (R Z7523 u88 88) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z952,(R Z4939 u76 76),Z952,Z952⟩,⟨(R u38 Z1925 38),Z6016,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2664,(R Z6960 u70 70),Z2664,Z2664⟩,⟨Z3619,(R Z7703 u118 118),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7716 u118 118),(R u1 Z5 1)⟩,⟨Z971,(R Z4947 u76 76),Z971,Z971⟩,⟨(R u38 Z1931 38),(R Z6032 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2678,(R Z6983 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5131,Z1107,Z1107⟩,⟨(R (R Z2082 u100 100) u102 102),Z6292,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R Z7128 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z483,(R Z4389 u90 90),Z483,Z483⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5337 u90 90),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6725 u70 70),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3165 127),Z7258,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4789 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5569 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6859,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7744 u98 98),Z35⟩,⟨(R u28 Z987 28),(R Z4989 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u38 Z1950 38),(R Z6071 u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2719 49),(R Z7005 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3994 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1196 32),Z5203,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2121,(R Z6495 u98 98),Z2121,Z2121⟩,⟨Z2997,(R Z7156 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),(R Z4560 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5379 u100 100),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2345,Z6755,Z2345,Z2345⟩,⟨Z3215,(R (R Z7310 u88 88) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z760 15),(R Z4823 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5615 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R (R Z6891 u70 70) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R (R Z7550 u88 88) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7767 u98 98),(R u1 Z89 1)⟩,⟨(R u87 Z1051 87),(R Z5047 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2028,(R Z6131 u98 98),Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R Z7026 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z375,(R Z4098 u76 76),Z375,Z375⟩,⟨Z1280,(R Z5237 u100 100),Z1280,Z1280⟩,⟨Z2155,(R Z6567 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3049 127),Z7199,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4738 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5410,Z1481,Z1481⟩,⟨(R u38 Z2363 38),(R Z6797 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3249 127),Z7437,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4898,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5785 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6914 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z7589 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3811,(R Z7806 u118 118),Z161⟩,⟨Z1083,Z5072,Z1083,Z1083⟩,⟨(R u38 Z2044 38),Z6220,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2884,(R Z7086 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),(R Z4260 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1302 28),Z5300,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2214 u44 44),(R Z6695 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),Z7224,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z695,Z4764,Z695,Z695⟩,⟨Z1506,(R Z5530 u90 90),Z1506,Z1506⟩,⟨(R Z2396 u102 102),Z6836,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7494 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z913,(R Z4925 u76 76),Z913,Z913⟩,⟨(R u38 Z1874 38),(R Z5955 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2621 113),(R (R Z6946 u70 70) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,(R Z7688 u98 98),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7729,(R u65 Z20 65)⟩,⟨(R u28 Z975 28),(R Z4951 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u38 Z1935 38),(R Z6040 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2686,(R Z6989 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5153 u100 100),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2089,(R Z6344 u118 118),Z2089,Z2089⟩,⟨(R u113 Z2956 113),(R Z7133 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,(R Z4410 u90 90),Z503,Z503⟩,⟨(R u28 Z1396 28),Z5344,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2316,(R Z6730 u70 70),Z2316,Z2316⟩,⟨Z3194,Z7264,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),Z4794,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5574 u90 90),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u108 Z2492 108),(R Z6867 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3355,(R Z7535 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R Z7748 u98 98),(R u1 Z39 1)⟩,⟨Z999,(R (R Z5014 u76 76) u100 100),Z999,Z999⟩,⟨Z2001,(R Z6080 u70 70),Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z7009 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4032,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u32 Z1200 32),Z5207,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2133,(R Z6539 u98 98),Z2133,Z2133⟩,⟨Z3008,(R Z7168 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R Z562 u76 76),Z4638,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u28 Z1418 28),Z5392,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u38 Z2350 38),(R Z6762 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3224 u118 118),(R Z7322 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4860 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,Z5647,Z1773,Z1773⟩,⟨(R u113 Z2530 113),(R Z6895 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z7556 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7778,(R u65 Z115 65)⟩,⟨Z1058,(R Z5053 u76 76),Z1058,Z1058⟩,⟨(R u38 Z2032 38),Z6144,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7036 u70 70) u118 118),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z379,(R Z4108 u76 76),Z379,Z379⟩,⟨(R Z1286 u90 90),Z5245,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2163 108),Z6588,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3057 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4744 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z5415,Z1492,Z1492⟩,⟨(R u38 Z2368 38),(R Z6802 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3254 127),(R Z7449 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u49 Z2548 49),(R Z6919 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3503,(R Z7594 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z173,Z3828,(R Z7817 u118 118),Z173⟩,⟨Z1087,Z5081,Z1087,Z1087⟩,⟨Z2048,Z6236,Z2048,Z2048⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7092 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1308,Z5308,Z1308,Z1308⟩,⟨(R u108 Z2223 108),(R Z6711 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,Z7241,Z3124,Z3124⟩⟩,⟨⟨Z709,(R Z4770 u90 90),Z709,Z709⟩,⟨(R u32 Z1512 32),(R (R Z5546 u90 90) u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2400 u102 102),(R Z6841 u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7513 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z939 u23 23),(R Z4931 u76 76),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨(R u113 Z2632 113),(R (R Z6951 u70 70) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,(R Z7693 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R Z7734 u98 98),(R u65 Z24 65)⟩,⟨(R u28 Z979 28),(R (R Z4975 u76 76) u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u38 Z1939 38),(R Z6051 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2695,(R (R Z6994 u70 70) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R u87 Z1168 87),Z5174,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2107,(R Z6380 u88 88),Z2107,Z2107⟩,⟨Z2981,Z7138,Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4415 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5350,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2330,Z6739,Z2330,Z2330⟩,⟨Z3199,(R Z7276 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),Z4798,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5582 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2497 108),(R Z6879 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3378,(R Z7539 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7753 u98 98),(R u1 Z43 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5029 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2007,(R Z6092 u70 70),Z2007,Z2007⟩,⟨Z2768,(R (R Z7014 u70 70) u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4056 u76 76),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1235,(R Z5227 u90 90),Z1235,Z1235⟩,⟨Z2141,(R Z6547 u98 98),Z2141,Z2141⟩,⟨(R Z3015 u90 90),(R Z7172 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u28 Z582 28),Z4708,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1465,Z5397,Z1465,Z1465⟩,⟨Z2354,(R Z6777 u118 118),Z2354,Z2354⟩,⟨(R Z3228 u118 118),(R Z7359 u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4867 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1788,(R Z5764 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2534 113),(R Z6902 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7564 u88 88) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7785 u118 118),(R u65 Z126 65)⟩,⟨Z1074,(R Z5059 u90 90),Z1074,Z1074⟩,⟨Z2036,Z6168,Z2036,Z2036⟩,⟨Z2859,Z7044,Z2859,Z2859⟩⟩,⟨⟨(R Z401 u70 70),(R Z4116 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u28 Z1291 28),(R Z5273 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2169,Z6616,Z2169,Z2169⟩,⟨Z3068,(R Z7209 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u95 95),(R Z5515 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2380,(R Z6808 u98 98),Z2380,Z2380⟩,⟨(R u127 Z3260 127),Z7458,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z887,(R Z4914 u76 76),Z887,Z887⟩,⟨Z1830,Z5849,Z1830,Z1830⟩,⟨(R u113 Z2569 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3524,(R Z7603 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3832,Z7831,(R Z190 u100 100)⟩,⟨Z1091,(R Z5102 u90 90),Z1091,Z1091⟩,⟨Z2065,(R Z6255 u98 98),Z2065,Z2065⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7097 u98 98),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z455,Z4296,Z455,Z455⟩,⟨Z1355,(R Z5327 u90 90),Z1355,Z1355⟩,⟨Z2241,(R Z6715 u70 70),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7248 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4777,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u32 Z1516 32),(R (R Z5550 u90 90) u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6846 u98 98) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u87 Z949 87),(R Z4935 u76 76),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1920 u102 102),(R Z5992 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6956 u70 70) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7698,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7739 u98 98) u118 118),(R u65 Z28 65)⟩,⟨Z983,(R (R Z4981 u76 76) u100 100),Z983,Z983⟩,⟨(R u38 Z1943 38),(R (R Z6063 u70 70) u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2699 u100 100),(R (R (R Z6999 u70 70) u98 98) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z268,Z3980,Z268,Z268⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5195,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2113,(R Z6411 u98 98),Z2113,Z2113⟩,⟨Z2989,Z7144,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z518 15),Z4458,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5362,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2341,Z6748,Z2341,Z2341⟩,⟨Z3203,Z7289,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),(R Z4818 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5586 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6883 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R (R Z7544 u88 88) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7763 u98 98),(R u65 Z64 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5038 u76 76),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2016,(R Z6100 u70 70),Z2016,Z2016⟩,⟨Z2806,(R Z7019 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z365,(R Z4072 u76 76),Z365,Z365⟩,⟨Z1259,(R Z5231 u90 90),Z1259,Z1259⟩,⟨Z2145,(R Z6559 u98 98),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z7188 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),Z5402,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u38 Z2359 38),Z6790,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3238 63),(R Z7400 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4891,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1809,(R Z5774 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R Z6908 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7795,(R u65 Z130 65)⟩,⟨Z1079,Z5066,Z1079,Z1079⟩,⟨Z2040,(R Z6195 u98 98),Z2040,Z2040⟩,⟨Z2878,(R Z7051 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,Z5289,Z1298,Z1298⟩,⟨(R u108 Z2178 108),(R Z6648 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3099,(R Z7214 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z689,(R Z4754 u90 90),Z689,Z689⟩,⟨(R u32 Z1501 32),(R Z5519 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2387,(R Z6829 u98 98),Z2387,Z2387⟩,⟨(R u63 Z3266 63),(R Z7486 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z903,(R Z4920 u76 76),Z903,Z903⟩,⟨(R Z1843 u44 44),Z5863,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2597 49),(R Z6937 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z7621 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3849,(R Z7849 u118 118),Z194⟩,⟨Z1095,(R Z5111 u90 90),Z1095,Z1095⟩,⟨(R (R Z2078 u100 100) u102 102),Z6280,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z7118 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z475,Z4306,Z475,Z475⟩,⟨Z1382,(R Z5333 u90 90),Z1382,Z1382⟩,⟨(R u108 Z2280 108),(R (R Z6721 u70 70) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3154 127),(R Z7253 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4783,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1536,(R Z5563 u90 90),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R (R Z7524 u88 88) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z960 87),(R (R Z4942 u76 76) u100 100),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1927 38),(R Z6023 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2666,(R Z6962 u70 70),Z2666,Z2666⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7722,(R u1 Z9 1)⟩,⟨(R u28 Z972 28),(R Z4948 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u38 Z1932 38),(R Z6035 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2680,(R Z6984 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5135,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2083,(R Z6296 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z7129 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z484,(R Z4392 u90 90),Z484,Z484⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5338 u90 90),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6727 u70 70),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3166 127),Z7259,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4791,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1550 u96 96),(R Z5570 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2478,(R Z6861 u118 118),Z2478,Z2478⟩,⟨Z3326,(R (R Z7530 u88 88) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7745 u98 98),(R u1 Z36 1)⟩,⟨(R u28 Z988 28),(R Z4990 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1977,(R Z6072 u70 70),Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R Z7006 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3996 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1197 32),Z5204,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2125,Z6532,Z2125,Z2125⟩,⟨Z3002,Z7159,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z4576 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5380 u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2347,Z6757,Z2347,Z2347⟩,⟨Z3216,(R Z7311 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4824 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1770,Z5625,Z1770,Z1770⟩,⟨(R u113 Z2527 113),(R Z6892 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7551 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R Z7768 u98 98) u118 118),(R u1 Z91 1)⟩,⟨(R u87 Z1052 87),(R Z5049 u76 76),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2029,(R Z6132 u98 98),Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z7031 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z376,(R Z4100 u76 76),Z376,Z376⟩,⟨(R Z1282 u90 90),Z5240,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,(R Z6568 u98 98),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z7200 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5412,Z1482,Z1482⟩,⟨Z2364,(R Z6798 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z7442 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4900,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z5786 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2545 49),(R (R Z6915 u70 70) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7590 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3813,(R Z7813 u118 118),Z162⟩,⟨Z1084,(R Z5074 u90 90),Z1084,Z1084⟩,⟨(R u38 Z2045 38),(R Z6227 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2885,(R Z7088 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),Z4264,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1303 28),Z5303,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u108 Z2217 108),(R Z6696 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),(R Z7225 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z703,Z4766,Z703,Z703⟩,⟨Z1507,(R Z5531 u90 90),Z1507,Z1507⟩,⟨Z2397,(R Z6837 u118 118),Z2397,Z2397⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7497 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4927 u76 76) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1891,(R Z5956 u70 70),Z1891,Z1891⟩,⟨(R u113 Z2622 113),(R (R Z6948 u70 70) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R Z7689 u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7730 u118 118),(R u65 Z21 65)⟩,⟨Z976,(R (R Z4966 u76 76) u90 90),Z976,Z976⟩,⟨(R u38 Z1936 38),(R Z6043 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2688,(R (R Z6990 u70 70) u118 118),Z2688,Z2688⟩⟩,⟨⟨(R Z244 u70 70),Z3876,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5154 u100 100),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2095,(R (R Z6363 u88 88) u98 98),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z7134 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4412 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u28 Z1397 28),Z5345,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2319,Z6731,Z2319,Z2319⟩,⟨Z3195,Z7268,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),Z4795,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u28 Z1624 28) 32),(R Z5578 u90 90),(R u32 (R u28 Z1624 28) 32),(R u32 (R u28 Z1624 28) 32)⟩,⟨(R u108 Z2493 108),Z6868,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3357,(R Z7536 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7750 u98 98),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z5017 u76 76) u100 100),Z1000,Z1000⟩,⟨Z2002,(R Z6087 u70 70),Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z7010 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,(R Z5222 u90 90),Z1201,Z1201⟩,⟨Z2134,(R Z6540 u98 98),Z2134,Z2134⟩,⟨Z3012,Z7169,Z3012,Z3012⟩⟩,⟨⟨(R u28 Z568 28),Z4640,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨Z2351,Z6763,Z2351,Z2351⟩,⟨(R Z3225 u118 118),(R Z7330 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4861 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1774,Z5648,Z1774,Z1774⟩,⟨(R u113 Z2531 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7561 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7779,(R u65 Z116 65)⟩,⟨(R u87 Z1063 87),(R Z5054 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z2033 38),Z6148,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2849 127),(R Z7039 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z386,(R Z4110 u76 76),Z386,Z386⟩,⟨Z1287,Z5246,Z1287,Z1287⟩,⟨(R u108 Z2165 108),(R Z6595 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),(R Z7206 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4745 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,Z5417,Z1493,Z1493⟩,⟨Z2375,(R Z6803 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3255 127),(R Z7450 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4905 u76 76),Z864,Z864⟩,⟨Z1824,Z5832,Z1824,Z1824⟩,⟨(R u49 Z2549 49),(R Z6921 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R (R Z7595 u98 98) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z179,Z3829,(R Z7821 u118 118),Z179⟩,⟨Z1088,Z5084,Z1088,Z1088⟩,⟨Z2049,(R Z6240 u88 88),Z2049,Z2049⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7093 u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4286,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨(R u108 Z2224 108),(R Z6712 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),Z7245,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4771,Z710,Z710⟩,⟨(R u32 Z1513 32),(R (R Z5547 u90 90) u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6842 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7515 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z940 u23 23),(R Z4932 u76 76),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1917,(R Z5976 u88 88),Z1917,Z1917⟩,⟨(R u113 Z2633 113),(R (R Z6952 u70 70) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7694 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7735 u98 98),(R u65 Z25 65)⟩,⟨Z980,(R (R Z4976 u76 76) u90 90),Z980,Z980⟩,⟨(R u38 Z1940 38),(R Z6052 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2696 u100 100),(R (R Z6995 u70 70) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3881,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u87 Z1171 87),Z5175,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2108,(R (R Z6395 u88 88) u118 118),Z2108,Z2108⟩,⟨Z2984,Z7141,Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),(R Z4416 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5356,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2331,Z6741,Z2331,Z2331⟩,⟨Z3200,Z7279,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),(R Z4813 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2498 108),Z6880,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3392,(R Z7540 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7755 u98 98),(R u1 Z44 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5032 u76 76),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2009,(R (R Z6095 u70 70) u118 118),Z2009,Z2009⟩,⟨(R u38 Z2769 38),(R Z7015 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4058 u76 76),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1247,(R Z5228 u90 90),Z1247,Z1247⟩,⟨Z2142,(R Z6548 u98 98),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R Z7174 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4710,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1468 u31 31),Z5398,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2356 38),(R Z6783 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3229 u118 118),Z7380,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z786 79),Z4879,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,(R Z5765 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2535 113),(R (R Z6903 u70 70) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7565 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7791,(R u65 Z127 65)⟩,⟨Z1076,Z5061,Z1076,Z1076⟩,⟨Z2037,Z6172,Z2037,Z2037⟩,⟨Z2871,Z7047,Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4120 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u28 Z1292 28),(R Z5274 u100 100),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2172,(R Z6623 u118 118),Z2172,Z2172⟩,⟨Z3071,(R Z7211 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u95 95),(R Z5516 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2381,Z6809,Z2381,Z2381⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7459 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z888,(R Z4917 u76 76),Z888,Z888⟩,⟨Z1831,Z5854,Z1831,Z1831⟩,⟨(R u113 Z2571 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3525,Z7604,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3842,(R Z7832 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1092,(R Z5103 u90 90),Z1092,Z1092⟩,⟨Z2066,(R Z6256 u98 98),Z2066,Z2066⟩,⟨Z2912,Z7098,Z2912,Z2912⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨Z1356,(R Z5328 u90 90),Z1356,Z1356⟩,⟨(R u108 Z2269 108),(R Z6716 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),(R Z7249 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4780,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1518,(R Z5560 u90 90),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6847 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7521 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u87 Z950 87),(R Z4936 u76 76),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1922 u102 102),Z5996,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2645,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2645,Z2645⟩,⟨Z3617,Z7701,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7740 u98 98),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R Z4984 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u38 Z1944 38),(R (R Z6064 u70 70) u98 98),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2700,(R (R Z7000 u70 70) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3985,Z300,Z300⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5196,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2115,(R Z6412 u98 98),Z2115,Z2115⟩,⟨Z2990,Z7148,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5374 u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2342,Z6749,Z2342,Z2342⟩,⟨Z3209,(R Z7290 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4819 u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6884 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7545 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R (R Z7764 u98 98) u118 118),(R u65 Z69 65)⟩,⟨Z1023,(R Z5039 u76 76),Z1023,Z1023⟩,⟨Z2024,Z6104,Z2024,Z2024⟩,⟨(R u63 Z2814 63),(R (R Z7020 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,(R (R Z4084 u76 76) u100 100),Z366,Z366⟩,⟨Z1260,(R Z5232 u90 90),Z1260,Z1260⟩,⟨Z2146,(R Z6560 u98 98),Z2146,Z2146⟩,⟨(R u63 Z3035 63),(R Z7192 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4734 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5403,Z1478,Z1478⟩,⟨Z2360,(R Z6791 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R Z7404 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4894,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5775 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,(R Z6909 u70 70),Z2541,Z2541⟩,⟨Z3489,(R Z7586 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3797,(R Z7796 u118 118),Z141⟩,⟨Z1080,Z5067,Z1080,Z1080⟩,⟨(R u38 Z2041 38),(R Z6196 u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2880,(R Z7082 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z415 1),(R Z4200 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1299 28),Z5294,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2181,(R Z6667 u118 118),Z2181,Z2181⟩,⟨(R u108 Z3100 108),Z7216,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z690,(R Z4758 u100 100),Z690,Z690⟩,⟨(R u32 Z1502 32),(R Z5520 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2390,Z6830,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R Z7490 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z906,(R Z4921 u76 76),Z906,Z906⟩,⟨(R Z1844 u44 44),Z5865,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2598 49),(R Z6939 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z7628 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,Z7850,(R u1 Z200 1)⟩,⟨Z1096,(R Z5112 u90 90),Z1096,Z1096⟩,⟨(R (R Z2079 u100 100) u102 102),Z6284,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z7124,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z478,Z4308,Z478,Z478⟩,⟨Z1387,(R Z5334 u90 90),Z1387,Z1387⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6722 u70 70),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3162 127),(R Z7254 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4785 u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1546,(R Z5564 u90 90),Z1546,Z1546⟩,⟨Z2454,(R Z6854 u118 118),Z2454,Z2454⟩,⟨Z3318,(R (R Z7525 u88 88) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u87 Z961 87),(R Z4944 u76 76),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1928 38),(R Z6024 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2669,(R Z6964 u70 70),Z2669,Z2669⟩,⟨Z3632,Z7708,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7727,(R u1 Z18 1)⟩,⟨Z973,(R Z4949 u76 76),Z973,Z973⟩,⟨(R u38 Z1933 38),(R Z6036 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2682,(R Z6985 u70 70),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5137,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2084,(R Z6311 u98 98),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z7130 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z485,(R Z4400 u90 90),Z485,Z485⟩,⟨(R Z1393 u95 95),(R Z5339 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6728 u70 70),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3175,Z7262,Z3175,Z3175⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4792,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5571 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),Z6865,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,(R Z7532 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R (R Z7746 u98 98) u118 118),(R u1 Z37 1)⟩,⟨Z989,(R Z4995 u76 76),Z989,Z989⟩,⟨Z1998,(R Z6075 u70 70),Z1998,Z1998⟩,⟨(R u113 Z2739 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3998,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1198,Z5205,Z1198,Z1198⟩,⟨Z2130,(R Z6535 u98 98),Z2130,Z2130⟩,⟨Z3003,Z7162,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5381 u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2348,Z6758,Z2348,Z2348⟩,⟨Z3219,(R Z7313 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z762 15),(R Z4825 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1771,Z5634,Z1771,Z1771⟩,⟨(R u113 Z2528 113),(R Z6893 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7553 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7769,(R u1 Z92 1)⟩,⟨(R u87 Z1053 87),(R Z5051 u76 76),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7032 u70 70) u118 118),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z377,(R Z4104 u76 76),Z377,Z377⟩,⟨(R Z1283 u90 90),Z5243,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2157 u44 44),Z6572,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7202 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4741 u76 76) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5413,Z1490,Z1490⟩,⟨(R u38 Z2365 38),(R Z6799 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3251 127),(R Z7444 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4901,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1819,(R Z5787 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2546 49),(R Z6916 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R Z7591 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3823,Z7814,Z164⟩,⟨Z1085,Z5076,Z1085,Z1085⟩,⟨(R u38 Z2046 38),(R Z6228 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2891,(R Z7089 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z441 65),Z4266,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1304 28),Z5304,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 Z2218 108),(R Z6703 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3114 108),Z7226,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z704,Z4767,Z704,Z704⟩,⟨Z1510,(R (R Z5543 u90 90) u100 100),Z1510,Z1510⟩,⟨(R Z2398 u102 102),(R Z6839 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),(R Z7500 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4929 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z5960,Z1897,Z1897⟩,⟨(R u113 Z2623 113),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,(R Z7690 u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R Z7732 u118 118),(R u65 Z22 65)⟩,⟨Z977,(R (R (R Z4969 u76 76) u90 90) u100 100),Z977,Z977⟩,⟨(R u38 Z1937 38),(R Z6044 u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2691,(R (R Z6992 u70 70) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R u38 Z256 38),Z3877,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5156 u100 100),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2104,(R (R Z6364 u88 88) u98 98),Z2104,Z2104⟩,⟨Z2961,(R (R Z7135 u98 98) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z507 u76 76),(R Z4413 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 Z1398 28),Z5348,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2326,(R Z6734 u88 88),Z2326,Z2326⟩,⟨Z3196,(R Z7270 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),Z4796,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5579 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2494,(R Z6872 u118 118),Z2494,Z2494⟩,⟨Z3359,(R (R Z7537 u88 88) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R Z7751 u98 98),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z5018 u76 76) u100 100),Z1006,Z1006⟩,⟨Z2004,(R Z6088 u70 70),Z2004,Z2004⟩,⟨(R u38 Z2756 38),(R Z7012 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4036,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u32 Z1202 32),(R Z5223 u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2135,(R Z6543 u98 98),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z7170 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u28 Z573 28),Z4648,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1452,Z5394,Z1452,Z1452⟩,⟨Z2352,(R Z6765 u88 88),Z2352,Z2352⟩,⟨Z3226,(R Z7351 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4864 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1786,Z5650,Z1786,Z1786⟩,⟨(R u113 Z2532 113),(R Z6900 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R (R Z7562 u88 88) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7780 u118 118),(R u65 Z117 65)⟩,⟨(R u87 Z1064 87),(R Z5055 u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z2034 38),(R Z6163 u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7040,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z397,(R Z4112 u76 76),Z397,Z397⟩,⟨(R u28 Z1289 28),(R Z5248 u100 100),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u108 Z2166 108),(R Z6596 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),(R Z7207 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4746 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1494 u95 95),(R (R Z5511 u90 90) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2377,(R (R Z6804 u88 88) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z885,(R (R Z4907 u76 76) u90 90),Z885,Z885⟩,⟨Z1825,Z5843,Z1825,Z1825⟩,⟨(R u49 Z2550 49),(R Z6925 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7596 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3830,(R Z7828 u118 118),(R Z188 u76 76)⟩,⟨Z1089,Z5086,Z1089,Z1089⟩,⟨Z2050,Z6244,Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7094 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1343 28),Z5310,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u108 Z2225 108),(R Z6713 u70 70),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),(R Z7246 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,(R Z4774 u100 100),Z713,Z713⟩,⟨(R u32 Z1514 32),(R (R Z5548 u90 90) u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6844 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7518 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z941,(R Z4933 u76 76),Z941,Z941⟩,⟨(R Z1918 u102 102),Z5988,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z6953 u70 70) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R (R Z7695 u98 98) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7737 u98 98),(R u65 Z26 65)⟩,⟨(R u28 Z981 28),(R (R Z4977 u76 76) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u38 Z1941 38),(R Z6059 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2697 u100 100),(R (R Z6997 u70 70) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u38 Z263 38),Z3885,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5179,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2109,(R Z6400 u88 88),Z2109,Z2109⟩,⟨Z2986,Z7142,Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4420 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u28 Z1402 28),Z5358,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2338,Z6745,Z2338,Z2338⟩,⟨Z3201,Z7280,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),(R Z4814 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,(R Z6881 u118 118),Z2504,Z2504⟩,⟨Z3393,(R Z7542 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7757 u98 98) u118 118),(R u1 Z45 1)⟩,⟨(R Z1019 u88 88),(R Z5033 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2010,(R (R Z6096 u70 70) u118 118),Z2010,Z2010⟩,⟨(R u38 Z2773 38),(R Z7016 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z353,(R Z4060 u76 76),Z353,Z353⟩,⟨Z1254,(R Z5229 u90 90),Z1254,Z1254⟩,⟨Z2143,(R Z6555 u98 98),Z2143,Z2143⟩,⟨(R Z3017 u90 90),Z7185,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨(R Z1469 u31 31),Z5399,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2357 38),Z6784,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3232 63),(R Z7381 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4886,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R Z5770 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z6906 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7566 u88 88) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7792 u118 118),(R u65 Z128 65)⟩,⟨Z1077,(R Z5063 u100 100),Z1077,Z1077⟩,⟨Z2038,Z6184,Z2038,Z2038⟩,⟨Z2872,Z7049,Z2872,Z2872⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4128,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1296,(R Z5275 u100 100),Z1296,Z1296⟩,⟨(R u108 Z2174 108),(R Z6624 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u28 Z3086 28),(R Z7212 u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z671,(R Z4750 u76 76),Z671,Z671⟩,⟨(R Z1499 u95 95),(R Z5517 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2384,Z6815,Z2384,Z2384⟩,⟨Z3264,Z7471,Z3264,Z3264⟩⟩,⟨⟨Z889,(R Z4918 u76 76),Z889,Z889⟩,⟨Z1834,Z5857,Z1834,Z1834⟩,⟨(R u113 Z2576 113),(R Z6935 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3528,(R Z7610 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3847,(R Z7838 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z1093,(R (R Z5105 u90 90) u100 100),Z1093,Z1093⟩,⟨Z2076,Z6264,Z2076,Z2076⟩,⟨(R u49 Z2920 49),Z7104,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,Z4300,Z471,Z471⟩,⟨(R Z1367 u31 31),(R (R Z5330 u90 90) u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u108 Z2271 108),(R (R Z6717 u70 70) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3152 127),(R Z7250 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4781,Z720,Z720⟩,⟨Z1534,(R Z5561 u90 90),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6849,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7522 u88 88) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z951,(R (R Z4938 u76 76) u90 90),Z951,Z951⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨Z2647,(R (R Z6958 u70 70) u88 88),Z2647,Z2647⟩,⟨Z3618,Z7702,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7741 u98 98),(R u65 Z32 65)⟩,⟨(R u28 Z985 28),(R Z4987 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u38 Z1945 38),(R Z6067 u70 70),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2706 49),(R Z7002 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3986,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5198 u100 100),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2116,(R Z6443 u118 118),Z2116,Z2116⟩,⟨Z2992,(R Z7150 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4498,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1408 28),(R Z5375 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2343,(R Z6750 u88 88),Z2343,Z2343⟩,⟨Z3210,Z7291,Z3210,Z3210⟩⟩,⟨⟨Z758,(R Z4821 u90 90),Z758,Z758⟩,⟨(R u38 Z1723 38),(R Z5613 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2524 49),(R (R Z6887 u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7548 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3741,(R Z7765 u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R Z1046 u23 23),(R Z5040 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2025,Z6108,Z2025,Z2025⟩,⟨(R u63 Z2820 63),(R Z7021 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z369,(R Z4092 u76 76),Z369,Z369⟩,⟨Z1273,(R Z5233 u90 90),Z1273,Z1273⟩,⟨Z2153,(R (R Z6563 u98 98) u118 118),Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7193,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4735 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1479,Z5406,Z1479,Z1479⟩,⟨Z2361,(R Z6795 u88 88),Z2361,Z2361⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7409 u88 88) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4895,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5779 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),(R Z6910 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,Z7587,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3799,(R Z7801 u118 118),Z159⟩,⟨Z1081,Z5068,Z1081,Z1081⟩,⟨(R u38 Z2042 38),Z6200,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2882,(R Z7084 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z426 1),Z4240,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1300 28),Z5295,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2187 u98 98),(R Z6668 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3105 108),(R Z7217 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z691,Z4761,Z691,Z691⟩,⟨(R u32 Z1503 32),(R Z5525 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2393,Z6832,Z2393,Z2393⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7491 u88 88) u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4923 u76 76) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R u49 Z2606 49),(R Z6943 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3559,Z7631,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,(R Z7851 u118 118),(R u1 Z201 1)⟩,⟨Z1100,(R Z5113 u90 90),Z1100,Z1100⟩,⟨(R Z2080 u102 102),(R Z6287 u118 118),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7126 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z481,(R Z4372 u90 90),Z481,Z481⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5335 u90 90),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6723 u70 70),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3163 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4786,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5567 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2475 u44 44),Z6855,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3320,(R (R Z7527 u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z967,(R Z4945 u76 76),Z967,Z967⟩,⟨(R u38 Z1929 38),Z6028,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2670,(R Z6970 u70 70),Z2670,Z2670⟩,⟨Z3633,(R Z7710 u118 118),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30581 ok30581)
