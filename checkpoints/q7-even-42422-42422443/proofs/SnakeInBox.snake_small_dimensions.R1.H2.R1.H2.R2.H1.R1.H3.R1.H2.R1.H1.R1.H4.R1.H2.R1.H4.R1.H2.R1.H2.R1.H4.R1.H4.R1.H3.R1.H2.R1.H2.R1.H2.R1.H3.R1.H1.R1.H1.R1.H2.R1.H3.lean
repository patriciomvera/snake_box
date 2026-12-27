import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38703 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 891794094777827348) (lf 90117)) (node (lf 303139) (lf 11678277678) (lf 7748542346939895201862) (lf 303139)) (node (lf 12175328519692063694914) (lf 123155772080156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 945832893937762316) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3424567) (lf 972867685371478052) (lf 2885804043)) (node (lf 26941189349415) (lf 981891933633462330) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953375891) (lf 105565330604086) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242064) (lf 909832139229970470) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161191059) (lf 3490139) (lf 972870983906361386) (lf 14161191059)) (node (lf 1499191) (lf 702640712344371216) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 8265069182209072152622) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 12818448440) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 13087408144) (lf 1099008059235991600) (lf 51131384569869)) (node (lf 139100906021021) (lf 1116985074618007576) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537232) (lf 1135020364117213262) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104127525053) (lf 972892974609006674) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3424537) (lf 1098959680723943444) (lf 1204363)) (node (lf 1368103) (lf 1597524) (lf 972892974139195472) (lf 1368103)) (node (lf 15906463885) (lf 8855301932278463594524) (lf 15906463885) (lf 15906463885)) (node (lf 7315742795) (lf 882810540257738772) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206973497100812292) (lf 3473729) (lf 7748515306650433257508) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 1008919577168183374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 12885590080) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 882798991828877354) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 3195235) (lf 9003001993354556440618) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 138548129792016) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 8855364996966898057270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114393) (lf 945860937725395004) (lf 16712114393) (lf 16712114393))) (node (node (lf 121506572181645) (lf 1597464) (lf 108857020432440) (lf 121506572181645)) (node (lf 35738222010417) (lf 1135002771930857496) (lf 35738222010417) (lf 35738222010417)) (node (lf 827459) (lf 1008923970718318676) (lf 827459) (lf 827459)) (node (lf 909375) (lf 1098999263142862940) (lf 909375) (lf 909375)))) (node (node (node (lf 1613957) (lf 3195173) (lf 9002893894868871446548) (lf 1613957)) (node (lf 100617059360903) (lf 16913031292) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 9298167905236374257692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 860278799299035172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3457353) (lf 9002983975657512042532) (lf 5301739535)) (node (lf 63225878470707) (lf 1080981569252753494) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 16107044948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681444) (lf 108864469516336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 963870385950048390) (lf 3539313) (lf 134148203675696) (lf 963870385950048390)) (node (lf 67624059232283) (lf 9298023783451228373008) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725718605909) (lf 1008908577555513402) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 990899682979577924) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 138551552344088) (lf 1098997064119550008) (lf 188431)) (node (lf 1614019) (lf 1080969471201902616) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9150593986731289870426) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 945832893065068556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 9002983966861419020308) (lf 11208417415)) (node (lf 1400875) (lf 878307492667850806) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 8043645199630836695080) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 972882533879054372) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 3277139) (lf 882796790993584166) (lf 10035389081661512728588)) (node (lf 12685041829) (lf 1117024659922944112) (lf 12685041829) (lf 12685041829)) (node (lf 66526426882133) (lf 138554572243056) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 105015306289202) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 3391869) (lf 111056043720752) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 8265123208911926280208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 1135012667535818816) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 1098987168514957382) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830105) (lf 981874339434151964) (lf 9002902928456405270596) (lf 2214830105)) (node (lf 127008023109831) (lf 1008926169741606936) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 666609717040283660) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 7231862348601457147924) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 990873288056373268) (lf 155655)) (node (lf 1351843) (lf 13087719478) (lf 1098987168514834502) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 6862972507520915324956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999657) (lf 1062954524816015372) (lf 16711999657) (lf 16711999657))) (node (node (lf 10403029131) (lf 3277113) (lf 846766893926121508) (lf 10403029131)) (node (lf 25841409253391) (lf 1080971125435793466) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 119858981978166) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323012656) (lf 972882534013272102) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161240211) (lf 3244381) (lf 891806189405798442) (lf 14161240211)) (node (lf 30239992635415) (lf 92368640737296) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007638) (lf 9150666020136072118318) (lf 136354476007638) (lf 136354476007638)) (node (lf 70926621122617) (lf 118753161895992) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663780156267462668) (lf 927848735286345744) (lf 9002893911361545863218) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 12885426200) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471083827036192) (lf 9150548944137946316878) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513899808129212) (lf 1062964968028889170) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3375389) (lf 846758099175309332) (lf 1597587)) (node (lf 56628540203047) (lf 14631329882) (lf 1098997064119550032) (lf 56628540203047)) (node (lf 15906611341) (lf 8265069172313467502620) (lf 15906611341) (lf 15906611341)) (node (lf 16846266603) (lf 909832138022010900) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720907) (lf 3178821) (lf 9002893903664964468772) (lf 86321394720907)) (node (lf 62125695688745) (lf 1135020368882270286) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 131954281152576) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 972870984376451114) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 3178861) (lf 97861903990832) (lf 85771907383428)) (node (lf 66524279136297) (lf 9297942718657935556624) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 1116992771199762486) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615731) (lf 990895278490615868) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117288054694580748428) (lf 107215269134360) (lf 1098987168514752568) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 981884780365135896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1117012562409111636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 6936642381429482881036) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 8117459186528457113620) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 107214061338670) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 102265856147496) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868452) (lf 105014366765092) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731956875) (lf 3293515) (lf 6936741474914936373286) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1135024766928781398) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 123159664394326) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250566740) (lf 5369225264) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 48932092846101) (lf 3309941) (lf 891820483057057840) (lf 48932092846101)) (node (lf 94905178124558541550665770) (lf 8265069165716397735952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 8855446063959214129210) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 1098986074036666436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 10940022812) (lf 9002893916859104002108) (lf 1319067)) (node (lf 1613893) (lf 963883575726948376) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 9150666047623862812768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 891789696731381772) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11342585989) (lf 3506479) (lf 6936723459416915230756) (lf 11342585989)) (node (lf 10994736874783047434250) (lf 981884785264377910) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 100067235512366) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 1062954526426628132) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 3490133) (lf 972868784883171366) (lf 10805715085)) (node (lf 16443138213) (lf 819734300642705424) (lf 16443138213) (lf 16443138213)) (node (lf 53332287348761) (lf 7600878309163263246382) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 97862910869554) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 3539325) (lf 120952453726256) (lf 12550627475)) (node (lf 1548349) (lf 9298167898639304491024) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 9150566950839874437184) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 990902981514461258) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214797329) (lf 1080953531236483100) (lf 9002920942854914785348) (lf 2214797329)) (node (lf 1035941177349128326) (lf 1080987063388209176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 860280996711710732) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 8707601874500905631764) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 9002812830075578630164) (lf 1138821)) (node (lf 1351717) (lf 12886237248) (lf 8707836089169320017990) (lf 1351717)) (node (lf 15772377291) (lf 9150404801462079504412) (lf 15772377291) (lf 15772377291)) (node (lf 16712081577) (lf 738671709124853780) (lf 16712081577) (lf 16712081577))) (node (node (lf 13624270987) (lf 3506491) (lf 972867685371543588) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 981890282822516800) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610195) (lf 138550679928886) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541484) (lf 1098983323579875366) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496403) (lf 3375457) (lf 7969840210036866383914) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 105562780467216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354476007638) (lf 864791189650931766) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 120952655151160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230805) (lf 1008895936393117712) (lf 9003001997752602951730) (lf 121506572230805)) (node (lf 516155) (lf 14630469656) (lf 516155) (lf 516155)) (node (lf 1153045214564942040) (lf 9150566958536455831630) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1056887) (lf 990910671653404760) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 8707709960891962720276) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 15033983072) (lf 9003002015344788996178) (lf 88859811120685952419553314)) (node (lf 129757137682572) (lf 1008892084881096732) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3293509) (lf 909817290051633188) (lf 9731940485)) (node (lf 35737416572945) (lf 123156241842260) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045589) (lf 119860592590926) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1098971775352168490) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 3342701) (lf 107756703383600) (lf 3691192343)) (node (lf 66524816023577) (lf 7084387473004291375120) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 9150593966940080570422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 909834883244310596) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414157133615890572) (lf 117658683621400) (lf 118753162035256) (lf 8117414157133615890572)) (node (lf 140750441922748) (lf 1135007169977434136) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 8265123247394833252438) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 747674507178983436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 9002920916466635718676) (lf 2617368583)) (node (lf 31338833174565) (lf 1008901984982138926) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 117659019165736) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091621) (lf 891817740586237988) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 3440975) (lf 882796790993518630) (lf 11745222795)) (node (lf 12550824083) (lf 1080983770423492698) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 123159932829786) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 118760074313776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028833030774806) (lf 3375481) (lf 990899676335603760) (lf 10330573028833030774806)) (node (lf 103916399648939) (lf 981863889644453904) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 7896134310629814681664) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558125) (lf 122608834707526) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 878301993364799516) (lf 9002956967253887303740) (lf 1269911)) (node (lf 1630279) (lf 1117005965339246616) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 105015306608690) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 7969876222341210996748) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11275387012) (lf 3309873) (lf 765702099828031524) (lf 11275387012)) (node (lf 129205167055019) (lf 1080963977066709046) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227623530515) (lf 11677630510) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040943791) (lf 860280998456541222) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3473751) (lf 972868784883367974) (lf 1812111379)) (node (lf 16443220117) (lf 981863889643962384) (lf 16443220117) (lf 16443220117)) (node (lf 6510288981) (lf 9297978763947629002798) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 990896933328093234) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 3441023) (lf 990907372917112880) (lf 14698373275)) (node (lf 68723839311901) (lf 819740897712504856) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 9298167925027583557696) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 118760074313808) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 11275624488) (lf 7969939303522319876164) (lf 6509830161)) (node (lf 5973352519) (lf 95667980976156) (lf 5973352519) (lf 5973352519)) (node (lf 6912794663) (lf 860290892316508172) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 747678907372978196) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 81369229623316) (lf 1138823)) (node (lf 10773348921001831055364) (lf 13826023502) (lf 7969939306820854759498) (lf 10773348921001831055364)) (node (lf 15906463941) (lf 8855274910680699322396) (lf 15906463941) (lf 15906463941)) (node (lf 136354878750888) (lf 105013292957716) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7969840206738331500580) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 113260637093966) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 131953878499386) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 105014769418282) (lf 7852679251) (lf 7852679251))) (node (node (lf 46730922074117) (lf 3490145) (lf 972870983906623530) (lf 46730922074117)) (node (lf 1107989974220161190) (lf 119856431841296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626072694859) (lf 9150449851752004452406) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 882810542942093372) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914654638229) (lf 107212852920344) (lf 945863679390810168) (lf 103914654638229)) (node (lf 1564859) (lf 16912449560) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 9298167932724164952142) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 1098997069152944216) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 882786896194338836) (lf 4630814725)) (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 8265123215508996046876) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 990873288258060308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3227975) (lf 1062939679261327396) (lf 1171471)) (node (lf 11215908654132681310224) (lf 138551552344148) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 138552290541646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 105015977410608) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 3441009) (lf 115454224302128) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 864770298930003984) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810525) (lf 8265006138411358617658) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 945863680263340100) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 123158389325848) (lf 1062964968028782648) (lf 778273)) (node (lf 565315) (lf 105558753935384) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8855446079352376918102) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 76969572433932) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1237127) (lf 3506473) (lf 7969939277134040809492) (lf 1237127)) (node (lf 11342766245) (lf 1080971124630487086) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 136350717116456) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416036) (lf 105014366961700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 3293521) (lf 972868784883105830) (lf 13892968591)) (node (lf 133603213631667) (lf 1080987068958376032) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 131956428636256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863588) (lf 129755190755376) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378251) (lf 3539321) (lf 108857020432432) (lf 1946378251)) (node (lf 138001394393259) (lf 1134986279256752144) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 9150512907644345892928) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 1004421477447696454) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 927848736091652124) (lf 7748524331441874059332) (lf 1564823)) (node (lf 6912925767) (lf 136347495596056) (lf 6912925767) (lf 6912925767)) (node (lf 1941733) (lf 118760074371160) (lf 1941733) (lf 1941733)) (node (lf 17249050849) (lf 1062926485121794060) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006739467) (lf 3277107) (lf 90163711967268) (lf 1006739467)) (node (lf 1053937981793255562) (lf 864793393975787578) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 131953073193006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 860290894061338662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3277145) (lf 846770192460939306) (lf 5570453523)) (node (lf 134153036513428) (lf 85771570872336) (lf 134153036513428) (lf 134153036513428)) (node (lf 5973385241) (lf 864786791604420654) (lf 5973385241) (lf 5973385241)) (node (lf 16577880279) (lf 107764957872184) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537051025429) (lf 878287698908119056) (lf 1062968266563715120) (lf 33537051025429)) (node (lf 12953559227) (lf 1134992876326060056) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 981897974504915022) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 129749620613200) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813469) (lf 864783498371137576) (lf 8707836088069808390212) (lf 15100813469)) (node (lf 180325813190726) (lf 113260167282716) (lf 180325813190726) (lf 180325813190726)) (node (lf 1892519) (lf 891789698409218060) (lf 1892519) (lf 1892519)) (node (lf 3293443) (lf 9002776801278559600660) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 81369229557780) (lf 155653)) (node (lf 319523) (lf 11677491246) (lf 9002920943954426413126) (lf 319523)) (node (lf 12175256455500754599946) (lf 131951865233436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 972882532268441612) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3506487) (lf 990882084149395492) (lf 5033385995)) (node (lf 61026184060971) (lf 1008908582051905594) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605092909203) (lf 113261912113206) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242032) (lf 105014501179430) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12013723795) (lf 3539291) (lf 990885382684278826) (lf 12013723795)) (node (lf 31339772796967) (lf 8264843985735028801552) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 9298140893534214635566) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 6375997496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127537679366701088780) (lf 878297594512916496) (lf 972875381952938034) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 11677319192) (lf 12953559197) (lf 12953559197)) (node (lf 106389051217826615441096736) (lf 8043744299713359953998) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513900345131228) (lf 990907379560972370) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3473689) (lf 7231970434992514236436) (lf 1335435)) (node (lf 30239724216359) (lf 14362632278) (lf 1098993765584617552) (lf 30239724216359)) (node (lf 15906611397) (lf 9298023790048298139676) (lf 15906611397) (lf 15906611397)) (node (lf 7315742763) (lf 882786897200971796) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930122) (lf 3506497) (lf 7969876235535350530084) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 1008919579315667022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672078421) (lf 117660629778496) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846332147) (lf 93464864358442) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 3228003) (lf 97860293378096) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 6715398548333900709904) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 9150512902146787754038) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018073) (lf 945859282216828988) (lf 17249018073) (lf 17249018073))) (node (node (lf 121508719730837) (lf 107214597963800) (lf 945864778902454328) (lf 121508719730837)) (node (lf 35737953509409) (lf 864791188308672536) (lf 35737953509409) (lf 35737953509409)) (node (lf 876647) (lf 1117010363385823316) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 1099008064269221996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 891794095449096212) (lf 10000375941)) (node (lf 127005875364007) (lf 819750800632234030) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 9298239962830412316700) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639371844329750628) (lf 860280998322323492) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3154239499) (lf 3162443) (lf 8707854084876131860516) (lf 3154239499)) (node (lf 11289668611578869858322) (lf 1080981571400237142) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215052822) (lf 16643981396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681428) (lf 108858027065392) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 31337759301653) (lf 3178869) (lf 882808885621522480) (lf 31337759301653)) (node (lf 32439015923739) (lf 927820693713305616) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294557) (lf 1116994970223018042) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 990899676537126980) (lf 16846250203) (lf 16846250203))) (node (node (lf 516119) (lf 756694358065217564) (lf 1099008059235991608) (lf 516119)) (node (lf 1630403) (lf 1116998268757737496) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 9298167939321234718810) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 972854491231944716) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 32438747488267) (lf 927848737836482614) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510223377) (lf 9150449844055423057960) (lf 6510223377) (lf 6510223377)) (node (lf 7449927727) (lf 972867685841567780) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389090458612408334) (lf 3342675) (lf 891803990382542886) (lf 10035389090458612408334)) (node (lf 12685041813) (lf 1135039060579942512) (lf 12685041813) (lf 12685041813)) (node (lf 48934106603545) (lf 138555109113976) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 860290894866645042) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 3416479) (lf 972888576092618800) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9150566924451595370512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 8043744292016778559552) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245805) (lf 111057050402890) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 981891931620196380) (lf 7748542345840383574084) (lf 2214830097)) (node (lf 118211393151111) (lf 1080983764853276696) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 860277698176778252) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 738671708118220820) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 1062930883168043028) (lf 155659)) (node (lf 1368227) (lf 12483584058) (lf 7969939304621831503942) (lf 1368227)) (node (lf 14698537163) (lf 9297942725255005323292) (lf 14698537163) (lf 14698537163)) (node (lf 16712081637) (lf 1098983321835044876) (lf 16712081637) (lf 16712081637))) (node (node (lf 11476770955) (lf 3326265) (lf 882795691481956388) (lf 11476770955)) (node (lf 61026049810471) (lf 1135009371618508858) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 123157516910646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132188794928) (lf 972868785353195558) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14161436819) (lf 3277149) (lf 93463857528874) (lf 14161436819)) (node (lf 65424633258023) (lf 95667175669776) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034163414) (lf 7084387493895012302902) (lf 15034163414) (lf 15034163414)) (node (lf 66528305946681) (lf 118760074313784) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736230924) (lf 107212048072720) (lf 9002902918560800620594) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 13825064984) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345474265) (lf 9298122896727891165262) (lf 141302345474265) (lf 141302345474265)) (node (lf 9335178535360133824700) (lf 1098993770618060882) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7748479269057321205780) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 15033172003) (lf 1098999263142838352) (lf 56628003266567)) (node (lf 129757137682628) (lf 8855364982673246896156) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726091) (lf 105013293219860) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940491) (lf 3195205) (lf 891802891542118436) (lf 9731940491)) (node (lf 35737416622097) (lf 117660831105108) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 136352327729216) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 990896932791222314) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 3244397) (lf 945853783786012720) (lf 1237015)) (node (lf 66524279136281) (lf 7084369458605781860368) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 8265123229802647207990) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 1062954528037240892) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414157133615939732) (lf 113260637044760) (lf 111056043720760) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 1008906378532012056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892581) (lf 1135026961187029076) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 7969660049559096819724) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 9002902902068126203924) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 963877534318641198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 105564391079976) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 860290893927120932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3342667) (lf 765703201487142950) (lf 9731956871)) (node (lf 12550856883) (lf 1008926174237950042) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 131955757547606) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028083) (lf 12818448432) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573015638421454868) (lf 3342709) (lf 107757508788272) (lf 10330573015638421454868)) (node (lf 94905178124558541550665754) (lf 8855364976076177129488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 9298167921729048674362) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1098986069003329604) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 10469531676) (lf 891816085681651772) (lf 1319063)) (node (lf 5704818693) (lf 981897974504865816) (lf 5704818693) (lf 5704818693)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 76971183112204) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 92368641507460) (lf 3178801) (lf 747687703466000420) (lf 92368641507460)) (node (lf 10994736881380117200906) (lf 981891933365026870) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 102266258800686) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1062939679261450276) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3359063) (lf 1062940778772758566) (lf 87970662170764)) (node (lf 16443138197) (lf 864770297587499024) (lf 16443138197) (lf 16443138197)) (node (lf 8120901719) (lf 819750795330633774) (lf 8120901719) (lf 8120901719)) (node (lf 7986798647) (lf 945860937054306354) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 3359103) (lf 129749620490288) (lf 14698111123)) (node (lf 35738222026781) (lf 9150666003643397701648) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 9298140903429819285568) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 1098989367538212938) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346521) (lf 1134996726765027356) (lf 945863679390908484) (lf 4362346521)) (node (lf 1035945575395639430) (lf 1117015860944044056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 105012756086796) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 9002749779680795328532) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 846758097833099284) (lf 1204357)) (node (lf 1315073083908046852) (lf 12885450816) (lf 9003002008747719229510) (lf 1315073083908046852)) (node (lf 14698504331) (lf 9297978754052024352796) (lf 14698504331) (lf 14698504331)) (node (lf 136355549855972) (lf 860278798225293332) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11476885643) (lf 3522875) (lf 1062939679261130788) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1008911880586788928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 105565599039546) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 1098969576328912934) (lf 1990771) (lf 1990771))) (node (node (lf 46730922074131) (lf 3408225) (lf 7969876238833885413418) (lf 46730922074131)) (node (lf 93696104730988573316399126) (lf 113259361976336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16644833497) (lf 8043645207327418089526) (lf 16644833497) (lf 16644833497)) (node (lf 13872496543863466033208) (lf 129755190755384) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103914386186381) (lf 1008913528579162128) (lf 972880879511109688) (lf 103914386186381)) (node (lf 516151) (lf 15033171992) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 9298140911126400680014) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056879) (lf 1062968272133914712) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 9002857866071852417044) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 16107044899) (lf 9003002018643323879512) (lf 88859811084653856798556166)) (node (lf 1062970471896088716) (lf 1116978477548601372) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250187) (lf 972882532805312532) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3342661) (lf 7969903257133114802212) (lf 10537279629)) (node (lf 62126769446953) (lf 123158389325908) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 123159127523406) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 105015306240048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 3285391) (lf 108856349229104) (lf 5838675991)) (node (lf 66524279021593) (lf 8264979093723850162192) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 9150666024534118629430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 107764957970500) (lf 8255266875) (lf 8255266875))) (node (node (lf 270363) (lf 117660831105048) (lf 129749620490296) (lf 270363)) (node (lf 1153027620231151776) (lf 864793387331960856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 8855419057754612645974) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 747674509326467084) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 945837291111841812) (lf 2617434119)) (node (lf 31339370061863) (lf 1008913530592428078) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 119858042454056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 891802892548751396) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3457359) (lf 909818389160394790) (lf 13892706443)) (node (lf 16308986035) (lf 1117012565295038554) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 131956025983066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 118753631862832) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573028833030774804) (lf 3424633) (lf 1062957271447273520) (lf 10330573028833030774804)) (node (lf 103916399648923) (lf 1008885487811330064) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 8043708263219759530048) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 945864779774967878) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 837759151358033948) (lf 9002983988851651575868) (lf 1269903)) (node (lf 5839118407) (lf 1135020364117164056) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 12818571320) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 891789697402585100) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11275468934) (lf 3162419) (lf 765702101975515172) (lf 11275468934)) (node (lf 129205167022219) (lf 1080971125167358006) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618214931) (lf 117659421818926) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911055) (lf 105014500917286) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3490135) (lf 1062940778772955174) (lf 3422724115)) (node (lf 16443023509) (lf 1008885487810838544) (lf 16443023509) (lf 16443023509)) (node (lf 66526963769429) (lf 8855274920576303972398) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 1098983324385181746) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 3506559) (lf 1062964968028782640) (lf 8043618171440365453450)) (node (lf 1423205656265465914) (lf 837755296490422296) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 9150666030031676768320) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 118753631862864) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092321) (lf 11274838056) (lf 8117513256112264724548) (lf 6510092321)) (node (lf 5973352517) (lf 100066027552796) (lf 5973352517) (lf 5973352517)) (node (lf 1958119) (lf 882810539720867852) (lf 1958119) (lf 1958119)) (node (lf 3252619) (lf 9002758786880050085908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 945837291111645204) (lf 1204359)) (node (lf 1315106069256880132) (lf 688163) (lf 8117513259410799607882) (lf 1315106069256880132)) (node (lf 13624713357) (lf 7600923335263932383260) (lf 13624713357) (lf 13624713357)) (node (lf 136355549855912) (lf 860285395295158292) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1155085) (lf 3375425) (lf 8707709969688055742500) (lf 1155085)) (node (lf 855780147877691534) (lf 113262784577614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 136351925076026) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 860290894329774122) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 3514795) (lf 1062942977796210730) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 123154966773776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 9298023804341949300790) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130777) (lf 882808887433527356) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506840682645) (lf 286744) (lf 972885277557686328) (lf 121506840682645)) (node (lf 1564855) (lf 819750793317302296) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 9150666037728258162766) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 1098997064119607384) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1155205) (lf 3490079) (lf 7748515297854340235284) (lf 1155205)) (node (lf 127005338443943) (lf 16644333688) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806795) (lf 9150566931048665137180) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 1062954525352886292) (lf 1941613) (lf 1941613))) (node (node (lf 1140973579) (lf 3342663) (lf 1098968476817162276) (lf 1140973579)) (node (lf 11216124835161333678120) (lf 981902379597906006) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 14362001492) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 103360468844592) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159239) (lf 3457393) (lf 118753161838640) (lf 12282159239)) (node (lf 1531963) (lf 8265006115321614434320) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 8855301948771138011194) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 972885284470063172) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 131952334995480) (lf 1098993765584617528) (lf 221207)) (node (lf 581699) (lf 963875879145439256) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9150593984532266614870) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 891789696731316236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1368199) (lf 3162411) (lf 8117513229723985657876) (lf 1368199)) (node (lf 11342766245) (lf 1135014320159031342) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 138549740404776) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 90166329475108) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3162451) (lf 1062940778772693030) (lf 1187857)) (node (lf 133602945163411) (lf 1117015863829921888) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 136354475212896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 129749620613168) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 3187075) (lf 945864778902454320) (lf 3959660571)) (node (lf 138001394393243) (lf 8043744265628499492880) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 9298086860234290741312) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 990900776048754758) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 89620667334684) (lf 7969885260326791331908) (lf 1564815)) (node (lf 5839052807) (lf 981902372551442456) (lf 5839052807) (lf 5839052807)) (node (lf 2007269) (lf 120959097626716) (lf 2007269) (lf 2007269)) (node (lf 17249050817) (lf 738671705970737172) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1812045835) (lf 3309875) (lf 882795691481890852) (lf 1812045835)) (node (lf 1053944578863022218) (lf 927848738104918074) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 136351119769646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 882810541465698342) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3359067) (lf 891806189405732906) (lf 10134659219)) (node (lf 134152365310100) (lf 6862891436130552741904) (lf 134152365310100) (lf 134152365310100)) (node (lf 66526426865689) (lf 8265006131814288850990) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 107758515421240) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 9663963152) (lf 1098997064119550000) (lf 33537050976269)) (node (lf 139101174472891) (lf 11274616856) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 1008919572671791182) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 134153237332048) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329809) (lf 927848736896958504) (lf 9002983993249698086980) (lf 12953329809)) (node (lf 180325813190724) (lf 10469670940) (lf 180325813190724) (lf 180325813190724)) (node (lf 16040911047) (lf 909832137485139980) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 81367618945044) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 945837291111579668) (lf 286725)) (node (lf 352291) (lf 13087653934) (lf 945864778902536262) (lf 352291)) (node (lf 12175328513094792527882) (lf 136349911810076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712081639) (lf 972854491702034444) (lf 16712081639) (lf 16712081639))) (node (node (lf 5033517067) (lf 3178809) (lf 1062939679261065252) (lf 5033517067)) (node (lf 26941189316623) (lf 1008913531397734458) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089990970954113218) (lf 12214501430) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577312605488510795824) (lf 91265841102886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 3178845) (lf 6936777505910978658346) (lf 14161207443)) (node (lf 65424767508531) (lf 8855139796094808195088) (lf 65424767508531) (lf 65424767508531)) (node (lf 103972048137830297584173080) (lf 8855446057362144362542) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2039929) (lf 115461539381304) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 878301992559493136) (lf 882803388868755506) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 12214255640) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095537184) (lf 8265105228598277226574) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131196) (lf 990907373118521426) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3490073) (lf 7305757411287486660628) (lf 1597579)) (node (lf 25841275035655) (lf 14362894422) (lf 990910671452045392) (lf 25841275035655)) (node (lf 14832672909) (lf 7896134290838605381660) (lf 14832672909) (lf 14832672909)) (node (lf 7181262891) (lf 891817739512496148) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094170578948) (lf 3522881) (lf 8117450188125295378468) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 1080977173353726030) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 119859653066816) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662547) (lf 945860936517435434) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 3309923) (lf 846774590507466800) (lf 10537312403)) (node (lf 66524816023607) (lf 8264925050528321617936) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 981884780365381686) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284696) (lf 972882535489667132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121508719730829) (lf 102265520603160) (lf 972886377069330488) (lf 121508719730829)) (node (lf 96716463925156082222497824) (lf 927841584031383576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942183) (lf 1008926169741606996) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 1099008059235991647) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 7748524305053594992660) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 878301994572759086) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 95668786282536) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868458) (lf 105014366699556) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 3154239495) (lf 3244363) (lf 9003074047650059616292) (lf 3154239495)) (node (lf 11289920815357227327522) (lf 1117010366271782998) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 16912449620) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724918087124272316500) (lf 111063492804656) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 48929945346069) (lf 3228021) (lf 891816085010481200) (lf 48929945346069)) (node (lf 67623924949035) (lf 7896134284241535614992) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1135009369000935482) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 878294296783290396) (lf 882808886426894396) (lf 778263)) (node (lf 1663171) (lf 1135012667535654936) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 9150666044325327929434) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 1062926485121531916) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 9003074038853966594068) (lf 13356032135)) (node (lf 58827831894059) (lf 107214598209590) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965201) (lf 8265123222106065813544) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 990896932388569124) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389090458612408332) (lf 3391829) (lf 909818389160460326) (lf 10035389090458612408332)) (node (lf 16443220147) (lf 702640708586242064) (lf 16443220147) (lf 16443220147)) (node (lf 6510288983) (lf 6863008546213539004462) (lf 6510288983) (lf 6510288983)) (node (lf 7986896983) (lf 882810542271004722) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550643867) (lf 3441021) (lf 115454224498736) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 9298140877041540218896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 8265105220901695832128) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 972888583004946506) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 1008895937198424092) (lf 7969903274725300846660) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1117012562409111576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676901) (lf 738667311078342668) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 7748371182666264117268) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 13087752250) (lf 9002956972751445442630) (lf 1400995)) (node (lf 15772278987) (lf 6863008536317934354460) (lf 15772278987) (lf 15772278987)) (node (lf 16175112361) (lf 1098955282677751820) (lf 16175112361) (lf 16175112361))) (node (node (lf 13624254603) (lf 3359035) (lf 891802890870915108) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1135014320964337722) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076883) (lf 131953610063926) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194349) (lf 990896932522786854) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 972870983906426922) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 100065222246416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136354476007638) (lf 9150422830154240180278) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872528070710259515480) (lf 122610042732600) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86322065875085) (lf 963877532305375248) (lf 1098976173398556722) (lf 86322065875085)) (node (lf 1564735) (lf 688152) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 8265123242996786741326) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872510601273245884) (lf 1098993765584724050) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1089541) (lf 3473693) (lf 7969840197942238478356) (lf 1089541)) (node (lf 56628540137479) (lf 15033720928) (lf 8117540285406610391122) (lf 56628540137479)) (node (lf 120959836651660) (lf 9150512887853136592924) (lf 120959836651660) (lf 120959836651660)) (node (lf 15906726059) (lf 81370236452884) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246859) (lf 3227973) (lf 7969885242734605287460) (lf 10537246859)) (node (lf 62126769446959) (lf 119857706909780) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 138551351017536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1062954526829281322) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 3260781) (lf 972875381952888880) (lf 1677910035)) (node (lf 35737953443865) (lf 8855256889685120040976) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 9150566945342316298294) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 1098983325056270396) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939724) (lf 113262784528408) (lf 972888576092618808) (lf 8117414157133615939724)) (node (lf 96718788228421268019740704) (lf 1080963973643681816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925349) (lf 1080987063388209236) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 9002677717688710758412) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 7748542319452104507412) (lf 13221798021)) (node (lf 1384489) (lf 981880387217866798) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 113260972589096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 882810541331480612) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 3359055) (lf 91263223595046) (lf 11745239183)) (node (lf 12282388627) (lf 1008926176385433690) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 136353804124246) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114419) (lf 115461539381296) (lf 16712114419) (lf 16712114419))) (node (node (lf 84628054252200188107210772) (lf 3211639) (lf 945863679390810160) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 9150512881256066826256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 9298239979323086733370) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 909835982755938374) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319055) (lf 13087506460) (lf 7969903270327254335548) (lf 1319055)) (node (lf 11953940565910645915652) (lf 1008919572671741976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 105013293342740) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 972854491232010252) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9664774276) (lf 3211569) (lf 7969741127546529169444) (lf 9664774276)) (node (lf 90068884532267569981440010) (lf 1008906383028650038) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618231379) (lf 105564793733166) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 1098983323445657636) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3408215) (lf 882796791798988838) (lf 1204243)) (node (lf 12684927125) (lf 927820693310210064) (lf 12684927125) (lf 12684927125)) (node (lf 5973401625) (lf 8264961095818015064110) (lf 5973401625) (lf 5973401625)) (node (lf 7986667575) (lf 972882534818578482) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 3383707) (lf 134148203872304) (lf 12550627467)) (node (lf 68723839311931) (lf 9298239956233342550032) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 8855446067257749012544) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 115461539381328) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830169) (lf 1135014318951071772) (lf 972885277557784644) (lf 6509830169)) (node (lf 5436399685) (lf 1117024657037197336) (lf 5436399685) (lf 5436399685)) (node (lf 7449927719) (lf 860285394758287372) (lf 7449927719) (lf 7449927719)) (node (lf 3195139) (lf 747678905225494548) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 882786895388934164) (lf 1335429)) (node (lf 1315106069458231330) (lf 13087801408) (lf 9003074066341757288518) (lf 1315106069458231330)) (node (lf 8634058124478159274122) (lf 837755298235498524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664420122792) (lf 747678908379611156) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 13624369291) (lf 3178813) (lf 1098968476816965668) (lf 13624369291)) (node (lf 131403384971431) (lf 1080969474624847936) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 12482936890) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986913395) (lf 105014769352746) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496389) (lf 3440993) (lf 9002893906963499352106) (lf 15944596496389)) (node (lf 100617327796375) (lf 9664364560) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8265006136212335362102) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259286072) (lf 134153237332024) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121508719730843) (lf 1080971122617221136) (lf 891820483057057848) (lf 121508719730843)) (node (lf 516143) (lf 16107044888) (lf 516143) (lf 516143)) (node (lf 9445746397716005191840) (lf 8855446074954330406990) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056863) (lf 1062968266563772504) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 16107462768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137633420) (lf 1134992876326518812) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846250155) (lf 972858889748545556) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3162439) (lf 945846087204864036) (lf 10537246853)) (node (lf 62125695639569) (lf 131954482479188) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632900) (lf 131955220676686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 12818251824) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 3375473) (lf 111055640920112) (lf 5838921751)) (node (lf 11511308769138242404392) (lf 9297996761853464100880) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956933029609626) (lf 9298276005921082507318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 107758515519556) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 119857706909720) (lf 134148203872312) (lf 270359)) (node (lf 140750441922720) (lf 1135009369000722456) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925351) (lf 9150566962934502342742) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 8707610877302113878028) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 972858889278717972) (lf 4765048839)) (node (lf 31339370061861) (lf 1080959575597105187) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223439) (lf 123156577386536) (lf 6510223439) (lf 6510223439)) (node (lf 16980517101) (lf 909832139095752740) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222791) (lf 3490127) (lf 91264834207782) (lf 11745222791)) (node (lf 16308920467) (lf 1135026965952036954) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 136354072559706) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 120959097602096) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 3449251) (lf 1098986069003108400) (lf 1269787)) (node (lf 138001394393267) (lf 1080943082922999824) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 8265069192104676802624) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 972886383981690950) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 864780749122306076) (lf 9003002003250161090620) (lf 1564827)) (node (lf 6912860231) (lf 117653516222488) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 107764958093380) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 7969885229540465754124) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11275468932) (lf 3195187) (lf 7969759141945038684196) (lf 11275468932)) (node (lf 837765199679471754) (lf 1135007172595253302) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 119858445107246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 860285396503117862) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3539287) (lf 1098969576328790054) (lf 5570207763)) (node (lf 103366039732372) (lf 1080943082922508304) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332287332377) (lf 9297996778346138517550) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 1098976173398679602) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 3539327) (lf 1098993765584617520) (lf 1286173)) (node (lf 1423205656064114716) (lf 864776894657298456) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843423) (lf 9298239982621621616704) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 122610042732624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813393) (lf 13087604776) (lf 9002956971651933814852) (lf 10805813393)) (node (lf 1477229061658427460) (lf 102265050841116) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2023655) (lf 882782499154460684) (lf 2023655) (lf 2023655)) (node (lf 3260675) (lf 6936741465019331723284) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 972858889278521364) (lf 1335431)) (node (lf 15369314469) (lf 1335380) (lf 9002983996548232970314) (lf 15369314469)) (node (lf 15906611403) (lf 864776895999770652) (lf 15906611403) (lf 15906611403)) (node (lf 136355549839528) (lf 105013293023252) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 15944059559947) (lf 3408193) (lf 7305793448880598712356) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 963883583041880142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 138550948364346) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 1004406082405629994) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981046451145187346) (lf 3539297) (lf 1098971775352045610) (lf 10182981046451145187346)) (node (lf 1107989974220062870) (lf 131951059927056) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961290) (lf 7896134305132256542774) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018101) (lf 105015977574460) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914654638221) (lf 1335320) (lf 1062957271447273528) (lf 103914654638221)) (node (lf 1564847) (lf 864786790262095896) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 9298276019115222040654) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1062970471157170268) (lf 974959) (lf 974959)))) (node (node (node (lf 1220741) (lf 3522847) (lf 7969876226739257507860) (lf 1220741)) (node (lf 100616656707719) (lf 16644595832) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 9298140883638609985564) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 1098983322371915796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3375433) (lf 9002956954059747770404) (lf 1140973575)) (node (lf 11216124835161333628944) (lf 1008923975214694486) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 48934106587207) (lf 14630469716) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 107764957872176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 3482023) (lf 120952453529648) (lf 14429642887)) (node (lf 33539064487979) (lf 8855301925681393827856) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 8265069188806141919290) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 972885278027612228) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 136350381572120) (lf 990910671452045368) (lf 221199)) (node (lf 614467) (lf 981890277923356696) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 909804095509233676) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1630343) (lf 3244331) (lf 9002956945263654748180) (lf 1630343)) (node (lf 1384615) (lf 837769597188259894) (lf 1384615) (lf 1384615)) (node (lf 53331750412305) (lf 7084369471799921393704) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 945860936114782244) (lf 7584211047) (lf 7584211047))) (node (node (lf 26939175854093) (lf 3195219) (lf 6936777503711955402790) (lf 26939175854093)) (node (lf 133603213598867) (lf 1135030262339436640) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 134153237332016) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 3219847) (lf 972886377069330480) (lf 6107144219)) (node (lf 138001260109995) (lf 8265105194513416765456) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 981890277923520576) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 1062958370959122502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627507527822) (lf 107212853379100) (lf 8117459212916736180292) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 1008923970718318616) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876165) (lf 134153237332063) (lf 1876165) (lf 1876165)) (node (lf 17249018097) (lf 738671706507608084) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885787659) (lf 3326259) (lf 891802890870849572) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 963877535123947578) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 138550143057966) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084186161) (lf 882796792805621798) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 3391835) (lf 93463857463338) (lf 10403094675)) (node (lf 1098981675118133396) (lf 7084252365015470014480) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120967257) (lf 8855301942174068244526) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 108864469516344) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 10939924496) (lf 1062970465587003440) (lf 51129237020685)) (node (lf 12685107357) (lf 819747494782369816) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1080977167783460942) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 134148203995216) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15100813457) (lf 1134999476013858856) (lf 9003002007648207601732) (lf 15100813457)) (node (lf 1663051) (lf 117658213859356) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 76972189941772) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 846758097833033748) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 972858889278455828) (lf 90119)) (node (lf 417827) (lf 12215148598) (lf 972886377069412422) (lf 417827)) (node (lf 12175328519691862294538) (lf 138548935098396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175128745) (lf 990896930777956364) (lf 16175128745) (lf 16175128745))) (node (node (lf 9597722763) (lf 3211577) (lf 1098968476816900132) (lf 9597722763)) (node (lf 61026184060967) (lf 1080966176089964602) (lf 61026184060967) (lf 61026184060967)) (node (lf 981902380672499858) (lf 117659958689846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111225898279995991998988336) (lf 945860936248999974) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 3195229) (lf 846770192461004842) (lf 12013756563)) (node (lf 65424767508519) (lf 9297861653864642740240) (lf 65424767508519) (lf 65424767508519)) (node (lf 136904298930391) (lf 9298167915131978907694) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393785) (lf 115455096930360) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280076) (lf 878304191582781456) (lf 7969876243231931924530) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 12482723864) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 8855401038958056620110) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345000124) (lf 1062964973599031378) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3522841) (lf 7453331363877431509012) (lf 1335443)) (node (lf 30239724199943) (lf 14631067738) (lf 1062968266563715152) (lf 30239724199943)) (node (lf 15906414733) (lf 8043708243428550230044) (lf 15906414733) (lf 15906414733)) (node (lf 16040960235) (lf 891794096455729172) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094371930116) (lf 3547567) (lf 8707745998485074772004) (lf 1206980094371930116)) (node (lf 26941189333009) (lf 1117005968225271886) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327403610181) (lf 123158187999296) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 972882534281707562) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 3342691) (lf 882803388063301680) (lf 10537312389)) (node (lf 31339772715033) (lf 9150368766067990708240) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439131) (lf 1080963973643927606) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 990896933999181884) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 105564055535640) (lf 1062958370958917688) (lf 6936696433977169445004)) (node (lf 96718788228421268288241712) (lf 100061195714584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942187) (lf 1080983764853276756) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 666609713886167052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 7969885233938512265236) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 927848737299611694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717199) (lf 100066832859176) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639378441399517284) (lf 860285396368900132) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301985295) (lf 3260747) (lf 765703199876530214) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 1117010368419266646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 119861129461846) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781798484) (lf 111057050353712) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31338296188949) (lf 3277173) (lf 103359462211632) (lf 31338296188949)) (node (lf 94902964506261946789871642) (lf 8043708236831480463376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057749) (lf 8855419042361449857082) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 1062957271447494724) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 10469269532) (lf 7969876248729490063420) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 113255335444504) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 9298239996915272777818) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 882782497342423052) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11342585991) (lf 3457327) (lf 747687701318516772) (lf 11342585991)) (node (lf 10994736881380318601250) (lf 963877534855512118) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192721) (lf 9150566937645734903848) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1062939679261188132) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956877) (lf 3424597) (lf 91264834273318) (lf 9731956877)) (node (lf 12013838485) (lf 9663873040) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769431) (lf 7084369475098456277038) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896951) (lf 105015306485810) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698127515) (lf 3506557) (lf 118753162035248) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 8855446040869469945872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 8265123235300205346880) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 972888576562495562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830173) (lf 1008913529384468508) (lf 8117477227315245695044) (lf 6509830173)) (node (lf 963883583311200390) (lf 1135026961187029016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 860278797688422412) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 7969732111551181389844) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 7748434233061047418900) (lf 1106053)) (node (lf 1466531) (lf 12885426211) (lf 8117540278809540624454) (lf 1466531)) (node (lf 13893197963) (lf 819740899725983772) (lf 13893197963) (lf 13893197963)) (node (lf 16711983273) (lf 860277698713649172) (lf 16711983273) (lf 16711983273))) (node (node (lf 11476787339) (lf 3391803) (lf 90165322645540) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 105558753960000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369477) (lf 136351656640566) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952557) (lf 1062954526560845862) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 3318163) (lf 1062942977796014122) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 102264245534736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776150) (lf 9297996782744185028662) (lf 16644776150) (lf 16644776150)) (node (lf 13872528070710259515448) (lf 120959097602104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 981891930814890000) (lf 9002956961756329164850) (lf 103914386186389)) (node (lf 532543) (lf 14362001432) (lf 532543) (lf 532543)) (node (lf 141302345474209) (lf 8855419053356566134862) (lf 141302345474209) (lf 141302345474209)) (node (lf 1056891) (lf 990910678095855704) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 8117414150532183326740) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 15033172035) (lf 9002984000946279481426) (lf 88858040197222780681601030)) (node (lf 129755929673868) (lf 981870486714220572) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943819) (lf 945860935041040404) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3260741) (lf 8707755005684329529380) (lf 86321394720901)) (node (lf 62125695688721) (lf 119859854393428) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995510293) (lf 13825114190) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 1098983323848310826) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 3309933) (lf 103358120001584) (lf 1677910023)) (node (lf 66524816023593) (lf 9150404794865009737744) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 8855446061760190873654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 891820484734795844) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414155484147122316) (lf 13086916632) (lf 115454224498744) (lf 8117414155484147122316)) (node (lf 106115624304800) (lf 1116992771199516696) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990885) (lf 1135030259721961556) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 738667307924226060) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3227943) (lf 7969903248337021779988) (lf 1105927)) (node (lf 26940786663461) (lf 981891932828155950) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 11274977320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484331) (lf 882795693293994020) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3408207) (lf 846767993437683750) (lf 13892722831)) (node (lf 16308953267) (lf 1080983768276009050) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 138552827412566) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 115455096930352) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988180) (lf 3252619) (lf 972885277557686320) (lf 10330573028832560988180)) (node (lf 94905178124557991190806554) (lf 963849490866536464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492374438441861204) (lf 927847081992372288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019261) (lf 108858027147334) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1564833) (lf 819744752848519196) (lf 972880879511273532) (lf 1564833)) (node (lf 125357547602052) (lf 1080977167783411736) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 105014501302310) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 7305793435686459179020) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 92368641507460) (lf 3244337) (lf 8707610890496253411364) (lf 92368641507460)) (node (lf 102816082649227) (lf 1008913531129298998) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 113261375242286) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040943823) (lf 1098968476817285156) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3424599) (lf 7969876236634862157862) (lf 1543675923)) (node (lf 16443220133) (lf 79170474541072) (lf 16443220133) (lf 16443220133)) (node (lf 66526426882073) (lf 8855256906177794457646) (lf 66526426882073) (lf 66526426882073)) (node (lf 113038991888536552793096246) (lf 972875382422962226) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14698111115) (lf 3408255) (lf 972892974139195440) (lf 14698111115)) (node (lf 68723570860061) (lf 10469212184) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 9150593972437638709312) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 115455096930384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 11274616867) (lf 1098986069003206724) (lf 4362346513)) (node (lf 5973270597) (lf 92369446043676) (lf 5973270597) (lf 5973270597)) (node (lf 7986798631) (lf 105012756152332) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 6936723450620822208532) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 891794094777892884) (lf 1597573)) (node (lf 10773348921001831055364) (lf 13825761358) (lf 1098989367538090058) (lf 10773348921001831055364)) (node (lf 14832722117) (lf 8264979100320919928860) (lf 14832722117) (lf 14832722117)) (node (lf 131956832239784) (lf 860280997248581652) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 13624500363) (lf 3277117) (lf 846766895268331556) (lf 13624500363)) (node (lf 131403384971407) (lf 1135012670153392192) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 123157785346106) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 860285396771553322) (lf 8255348851) (lf 8255348851))) (node (node (lf 46731190542357) (lf 3473761) (lf 891806190077001770) (lf 46731190542357)) (node (lf 855784546461073558) (lf 117657408552976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 8855301946572114755638) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125068344) (lf 134148203995192) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 88521223348365) (lf 1135014318145765392) (lf 107757508788280) (lf 88521223348365)) (node (lf 1581247) (lf 16643981336) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 9150593980134220103758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 1098997064119550015) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 100617059377319) (lf 16107044931) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 8043744272225569259548) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 990896931314827284) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3211591) (lf 972867685371740196) (lf 702640716170477700)) (node (lf 62126769446929) (lf 136352529055828) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 136353267253326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867123) (lf 6375800880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 3408241) (lf 5369167920) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 7600923328666862616592) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 864793388674187322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 945863686705791044) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 123156241842200) (lf 972892974139195448) (lf 270351)) (node (lf 1597507) (lf 927847081589604376) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 8707628891700623392780) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1171591) (lf 3457321) (lf 1098959680724140052) (lf 1171591)) (node (lf 1333096279248805926) (lf 1080959575597277230) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 7583965263) (lf 131952670539816) (lf 7583965263) (lf 7583965263)) (node (lf 16980484325) (lf 909817291058266148) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 3211601) (lf 945847186716229670) (lf 13892706439)) (node (lf 102816619585683) (lf 1080987066810892384) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 138553095848026) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 120952655151152) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378259) (lf 3506553) (lf 909835981346619440) (lf 1946378259)) (node (lf 103916399583387) (lf 1116971880478834704) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 8855365002464456196160) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 972886377539240006) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 927831143905607708) (lf 891820483728162884) (lf 1237135)) (node (lf 5302181895) (lf 119852807913496) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 115461539487826) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 972854491232206860) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3227955) (lf 8707628904894762926116) (lf 1138699)) (node (lf 1053944579064422562) (lf 1135014320695902262) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 123156980039726) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 105014500982822) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 3211609) (lf 93462246850602) (lf 3422773267)) (node (lf 134153036513444) (lf 1116971880478343184) (lf 134153036513444) (lf 134153036513444)) (node (lf 8120901717) (lf 7600923345159537033262) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 105015977410616) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 123158389325859) (lf 990910671452045360) (lf 15944730714125)) (node (lf 1423205656265465884) (lf 1008892084880637976) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827035) (lf 963883575726997582) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 120952655151184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953329821) (lf 878297596123529256) (lf 8117540277710028996676) (lf 12953329821)) (node (lf 180325813108804) (lf 105563585773596) (lf 180325813108804) (lf 180325813108804)) (node (lf 1892551) (lf 891817738975625228) (lf 1892551) (lf 1892551)) (node (lf 3285391) (lf 765693305882492948) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1062930883168108564) (lf 1597575)) (node (lf 1026913085091496068) (lf 688195) (lf 9003002010946742485066) (lf 1026913085091496068)) (node (lf 14832722061) (lf 8265006121918684200988) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 860290892853379092) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559941) (lf 3440961) (lf 882795692287361060) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 981897981551394894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 113262583201856) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 882810541734133802) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981044251920580612) (lf 3162467) (lf 9002956957358282653738) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 136349106503696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 8265069186607118663734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 103360469008444) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914386137229) (lf 548888) (lf 1098986069003108408) (lf 103914386137229)) (node (lf 1581121) (lf 1080959575597105176) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 981902372551442516) (lf 942181) (lf 942181)) (node (lf 974943) (lf 1098999268176199772) (lf 974943) (lf 974943)))) (node (node (node (lf 1351813) (lf 3178789) (lf 8117450179329202356244) (lf 1351813)) (node (lf 127005875314855) (lf 16912769148) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 8855446047466539712540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 1098959680724262932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3424585) (lf 8707836070477622345764) (lf 3154255887)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 15033172052) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300565) (lf 107758515421232) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429905047) (lf 3506545) (lf 129749620293680) (lf 14429905047)) (node (lf 33539064422427) (lf 9150449830861283524624) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555816989) (lf 981886979388637242) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 1004421477313478724) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 136352529055768) (lf 1062968266563715128) (lf 778267)) (node (lf 680003) (lf 1008911876090232856) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 8855446081551400173658) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 76971183046668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 8117540251321749930004) (lf 13355835527)) (node (lf 1384613) (lf 864791194952532022) (lf 1384613) (lf 1384613)) (node (lf 62127843434513) (lf 9150404808059149271080) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 945846088077295652) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398541) (lf 3227987) (lf 846767993437749286) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 1135030264486920288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401685) (lf 136355548954736) (lf 5973401685) (lf 5973401685)) (node (lf 8121147495) (lf 134148203995184) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 3375485) (lf 1062958370958917680) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8855401004873196158992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 1116998268757901376) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 1098987168514752575) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 963877533110681628) (lf 8707755023276515573828) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1117010363385823256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 860268902083624972) (lf 1876133) (lf 1876133)) (node (lf 17249018081) (lf 6936714443421567451156) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033271307) (lf 3359031) (lf 90165322580004) (lf 5033271307)) (node (lf 1433647) (lf 981886984287633466) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 102266795671606) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722499121) (lf 891817740720455718) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3473755) (lf 945849385739485226) (lf 12013707411)) (node (lf 134153036398740) (lf 7600761199080276983824) (lf 134153036398740) (lf 134153036398740)) (node (lf 6510288921) (lf 9150449847353957941294) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 108858027065400) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 9664225296) (lf 1098999263142838320) (lf 51131384569877)) (node (lf 16980091067) (lf 864783491727163416) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 1117005965339295822) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 972892981051457618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 11677319203) (lf 9003074065242245660740) (lf 15101075617)) (node (lf 58829979607051) (lf 119857237147676) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781959) (lf 945860934504169484) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 882786895388868628) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d4260533d8bb2186299dc7cb09e615245bf933983ce4cde48e81851063229c418532f83e64cba99ac15f0e6a11b428f53338e7a0d822c4c56d0b110f3e02083cea5fb17e430c4c5d8cd2199c2e44ba3922a254e4aa895296ff15b40f385490b092df65d18c5d16fe0c945be4c5d86620cac62e4ba386660ca41978ba28bd317a497e51d1a08247ec24991f4a393418c8fe849d24612ebe3d387af0f051226358848897032ebc5c05033a066474424e91c8a6634554806849d22e912260858488a65f15b43e98585257a0eaa631c3c50c6e172262fc5b9003e09221b1c39906c501ae01f805b00d52f0e311807d0b5209a449388639132218a5d7cbaf065a0c8c62f4baf98c60c9c68c4b81975e2e041908bc2a65b0404245532b802e007c03553298c024c92993c7a90c4e1e22992c05b0491180630085fd0f790b1e10382c699ff0abc67f4d439866350c1b58d5ea6470f1c0808488a6431cf41b1492b8fae24aa98fc3c709114c762e486270f094c6e01e8070a6330c7409d8070a62f0f0c2fb83e8a3c347848f4843923dd499610585f9048921969328864a62b02fc148531183ea0e042b3931086cb0e641b2531387321cf41b2531182ca06b2987c637012e09ea150c39d05414c361cb81f7075d4c2e14e93098cea19c42e45307840a01f413543b58fce0ed2982c7c30ebd4c0e01988e0a6030814042826a91c3173c1e648b1921e22c240cc90f103108662ea820111c2236c499895b108a250c10c92ff86661b1240dc89910354bf6026821ea5f716d42db8748a487180c92152f989e61612227c575019e113a97bc7e70b2d4bd63ed8788901f245c49e880f01c54bce3f381ff07654bc63308395055e02fc147493792c2258c49b52ef819a03aa1c3c38725db1f6c1d952eb8f8e0ea2974c56d0f9e119c2c352e783f60eca92fc5cd24bd4b962e88623040a01f4949826925c7498441f52e18d3612ac079811f058e21cc40a52dfa5921f543de45998fce166296ec08504d121ce4ad88728b3315d40ff8598a3ff4b742ea85d123fd4b7685385cd21510c3e1c9830ea5b7177c10f52bb871e4aea16dc02b24920b6c18d52d98bbe4b5e022821ea5ab12046bc52d38af2492c015816103b94b464b68864a59f244c415c96310554b36280926ca597499446652c98e721cdc2e452c78c5e19e210fc209043d091e1058246a487082c92152c5872e1f841da52c3872e0ed2960c15d0a414afe33082a90d11499e2bd80d924cd4af645189199236246295dc1f307594ab602192a981f600aa94cc73502be0d2a94bc3990e8a24ae33387bc918715dc1cc87470f7906c60ff83b4835f06bc0e481b08ff716a495686468fe712cc07981208fd719b4348421b8b96177c2ee90912336080401c821b0bb6470442387fb11621fcc8c992bb23061a6c41f87eb118621cc2ee919b0bbe17648df83b9212200e410085cb0b6616c42d785ad079a4aa494b849b253246dc8d6848b0c421454203800b010a0b24886833b04f51fce42387fb1162210c3f9892b0bba466c1dc85df212200e42ed91c10bb246fc2e58755079a191c94c862123594aee2ee919b0bb60ee48e0928f05c6407295cc73d0f794ade3eb8782a56b4a8c42152b391d625b440e5299896612b424d901d237a46dc08085b10b5e126c94c52b18f020e2a957c5a9255b24a44ad891e842b080410a529384024a4a955c6210c854aa61dc928f079a407424d8101236d4a9e3118642a54b02dc0c6819703b94a8e4a7892a833b067407480b6a5431d54363529f82ea04a23fbc7f7128e1b1a94ec701027e0c6a94bd29f0b964a5c45887fb108e4a7294fc0390bbe424294bd2970772172c1e6928f095a126c80e91bd236e4a7c8d283ed23614a7e01285af0042122c0b784890b5600640088f0b1e1a0fa426880d303ba066c094529d8bbe424494dc20104354a668db852309154a5e2ed91c0a52b230c4ad88a8a52700c410d529180320044036528f8ba600dc25983cca51b1a3c34687bca517127c07a8120a513175410d52878e0204fc26b528583ce071c2c2883312da2442941c1212503211440bc933102d49fe0e388fd12c620d293ec7190e3a1ef293dc1330dc249e60a892778e2a49d6412891b12ad49ce3358690a4e307340e582a10f6a0c72937c66d054149b61c981310dc60c4438a887f12da254203ac73b0a6501ce03a800f00e549ae2ba85988c931c6c39187bc8c8b19242ce8644a4d3188432340fb81fa03ec0ee52678cee113a92bc39d0cee0a8214fc39d053d1e362bd867708a51e2e3c587a50f1921562bd844e8fff1ffc42a485ba4ae216a932c96d1269498e4ad88c2916b1fac45a526192b6216a002c0050002188c134525f8eaa191a445c7ff111522de3fb88e090f31fdc43c47ef8fde22da92ec8c5129e237a426c84d12ba21d292dc64724b3230c92bc95b125149564ae884c85370e7414d48c98ff62322425c95b1095494e1e083cea4a321dc42ec94f10b9493e48b924d927a203a925c139027a00aa924c13b026e00aa1d9c3970765491e05f82ab01c549162ec8690a487019412452418aee102c22743ab871e0eaa91fc06700d200aa91ed23d091a12848cc523da33612548db523b839607440d65239839a074c0d642178402085a593c2ad056e2c9a91bc48f0942416a91ac1f30751) (ReplayFast.packedGroup 6 0x4ed606793b3816603aa9d8c1710e8e14d29d7c11703091a2e0a5882712051a1634587930d094eb60f293ab8fa20eaa9d4c0cf01d54e9e40888a2a74b033414f53a38fa60eaa9d0d2e9273f4b3c0c3539d8caa49ca9cdc15d030d4e660669378a72f1f4c1d592bd0b0d4c3e067930ea72b176c30c539392761a229c8c65f07a611024a0c8a512814e3e29c938d83fa165a9c5c82b103d4e269bf8588a70f2094451538587a60fe29c1c15d0e5a4e06236851ea6ff246449f537d9026038a9bdc8cd10154de6336829ea6ef19dc14f53758cca0a429b9c0e310261a229b8c8b7115d4dbe396851ea6db1d849b5c94712254da61cb83b4a67f02cc0d453358ac6165a431c86310794ca64918910a63302fc071531583ee4b0a985c05700b2077297cc7f9107518562ec8614a5ef071c493481390262502975c66b08a14b86396893ca5bb030407152cda0f6174c84352c18f8a4a962a58584a513126c7ff5285869a224e449891ca4f71d7c2e6876085330e7414c527180864a925e1c20517850b6e1cd82daa4db15b494252478dc24cd291ac39b263147461ce930a9703082c9944b7d840e4b824bac4ef24f525ce82c91d092e31f2c97c496f865649b24b6c32b259925ae2bb933e92571ce44954963872a4c524b0cb7d170125762ba92f692b70e3c97548e1877223824aac62525b9253e3f28690927b15bc960491b839e49c20d8c7e30361243e01a92889203175494d419d807606723f9c0370fe50b0e10382c28427080410943ad871e0eb2147c395051d099e102826684d70814135426d840a09b2134c20504d110261de8408914f07bc92345878ada161a188c393062108d610182348463080c1184233840608ca117c203045d0a461ca8290880b0ef4202431387260c4a186c39306190d261c8834885270e54149428d872a0a32164c20705910b1610382c488f30e3c91a43a9871e0ea21d3c38f074d0e961c783a4879b0ee41e643bf877e11e21efc3bb07bd11d61df847488fb0efc23e4477877e11da290c56f0a4110fe2b9843e8a3b15bc28e4837914e20da452c8a71149224e4538892904f229c4134813914e204a0e3c91b038d23a648d88e8905f246c41748d59236235244cc91b1201204648d8810904b246c412400d91320032424c8991091202644c880890fb226443e47f9921e1fe246cc90f11b1201e4878806927724f449d48d3927a234a460c93d1181219e49e886690af24f442b48e792aa239a477c95511dd22fe4aa88be928f258c4b048fd92c623f2472c96311c9223e4b1888e924725b449147fd92da1ff247dc96d11f523ae4b688ea919b25b4466488d92da223243fc96d10fd24ce4998946921724cc48548f9926623e244bc933112d222649988889213253c48448c5929e2312437c94f10dd200e4a788028ddf257437748f792ba23da46bc95d11ad221e4ae888690db2574436491f92b6247a3f4c95b0fd1236e4ad88da8f4725d43d1494d92de1e8a493c9730f4524964b887a2924725ac3d146ef929a1bba2d4c9230b51248649085a8923f247c2d4483d924e16a241dc9250b51071e41d81c6907320e40e34837907a071a419c837038d1ff641981c6801b1ff400647f98ff200323fac7f500191fc63f8800c8fdb1fb400647e98fd200321a7c391069d0d1e1c8834686970e441a5434d87220d3228fc56f0a3d13062b884c0897f15c425f44c38ae2130a220c5730881100e1de8402880f0ef42034401877a100223dc3bf08f516162b685848b0315b42c045838ada160a91bc4a9246d4d3e0f9934ea68f096c9a3533387324cca1e7c3c1079d01d62bb807480d7096403543b583fe0ed2993c7b1264d4c96105932498c70834631532187324c82988c0b326214cb61e3932ca5d307c497452bb8fa64aea980c62526014d9e0fd92eea51f0ee494753658ba24a4a94cc391253149be1ce926ea6c71774929429d873a0a72151c39d0545114e2bd845284eb083413a4279841a09e213bc20d04ed14be2bb852e882b0f1420a444d8af61132225c57b089511462bd845086330e6c18c431d87360c7218fc39b063d12161e3848486cf0e641b3436187320d821afc39906bd09261058248848b082c122424b8416092a13dc20d04f5121e1e3848687d70f0c1f544db8af2136a26cc57909b1135e2bc84d6862f0e6c18b431b87360c6a16fc20f05bd09f6106827c87d30f0c1f443e587860f921f3c3c307cd122e1e3848a89a715e426944d58af213521d8c39707610ebe1cb83ae8b2b15d42ca530f8cd6490229bc5770a6d14ce2bb85328a6315dc29845358aee14d22c9c5750b2516462ba85908b2f15d42cb52d78bca4b5a62fc20d261d171e2e38c5e870f07dc1c352878af24a1a94ec39b25394d860a6935f922a20864aa8820906b20d40e348f3923623ca440c95511014d76362935b916225229acc1f707654d5e40c8948a6ab192c32885c885331ef414c81dca6a70354068802aa6a316e400f8246a69f15b43e98584a69b1f4c27a8549022e2dfc9679344a0b3416424884ab094e40ea82cd059093e126c81e5059a0b212cc8f8534b8e76157c3c34489878e12229a4c39d019a49ba9a3c2090bf24b6c0078248a68b07941b5934382b606129a0c49f23e54cfe0b780c903b94cd63e58571266a11b447d88fd12da258c48888ed25f2)) (q (ReplayFast.packedGroup 6 0x546e01a8212aa331f8c9c655178cc211941578688aa2b07f4a89c7e324d554465d18716aa1f074429b5431818e50c2a51c1f10182528c2c4550d816607d40d6550b818223c447588d3122211043c994ecaa1305c43a38532a9331f14a4c55078fbe1c92a82c1ed08c650f2a81c0c9019600aa9e4c7d927914e9e9d383acaa03056ca7fc72f069553f60ff895ca9f71f1429e8586a9f307e42ca54f78fa653b20bbc1e31222245c3fe924d02ee0382a76c1f108c61622a75c6ed026a0c42a69c1fb258952d61b78c9885a307ec06682d129a54ab62a58186a50b04cc6a3c6e1098125a6424883c8b8f0dbc4b442d183f603349b3808b0b8e0a5410682d1296a4b0c1d787a706f209ec2df80b1105b492401582cd0635171e15087a907660ed61bc93f485a30ed49b3808b041a03340fd882d07661e943d482a10b8e00ec02d9325005616d413d816905a20d8a416c3b526ce022c066837927ea09ec2da93248f5724ec416461d8116083495643b5a6ce022c0fd83af06f209ec2df80cd25861ea4150823904420e0c1b487e50fc21eac3d287bf072e0ed4a418261041a026ca6a803b247e5384a75861d29da336a30ec61d09fa351c5b78bf318061184a714d479a8e53d494294e31911187664d8c050c3a3352a60c4612981504623084551855351e0f394f529ee152c2c28911111a50442308d46a9ef11846e354f583ce057429f939fa73e161230ec1e70c39538e19594e2a9db53bca765285970e2dbc5cc815b03ce50543979284a9e73234a78c32b02621b8c18854ef99b6140c5c954ed972625bc64554eb98be083429b809302d609ec2df802aa9d304fc26d53f983da4fe2a73c1ed02a153963708710a9c704c4a6d54e1821204140ee54df807a04a2a6ec011003201c2a6dc7cb03da14049fc54d983f6535e3f292c2a9ab0e1497654d3853e1ea496154d1870a0ec2982c72d0a824c12a67c39902ca0772a66c5590b2d366e0b28364969b2d3422c84651b352d365b584571699532e3f29272a993059c2088534a98f151c27a932ea98b08dc151545984f219bca2c54c388ae365aa60c4551b3552fe33b80d908a152f60b193b781a64edaa47c135291d223e447889ca977022ca5cc62d04f152de13c808f011603aaa1fc381287d4e8e0f993a2a903159c3c4461d82b61cd429f834d2902061a30dc61b0b561872a5ac0d504820a820a2c1f10ada038c405924d0ffa245c0a28588a96700ec05b54918cee5242a58c63504f552be0a88825110552b6a408184a95700f403654a9826e0c5aa53c29b04de4922a52d30b00d90b5e16b9352a94710fca50c8d3122d527e09981c6a937151c0f6949aa93b04fc26c549b89ea52662c2936b0ebd525e11c93f4a7a31f149e85495a6a60a82a49c3c7078a14c2a48c0d90541523e376830ea91b499c62f9376a917104c0b78534a90f102ca4353ffa7fe23429edd3db11a152264178184a6f74dec07154878f4a1ea429a948583a62152a41d2c30f4e1ea4a395481905e22424b4c15b0e5e25a40c3547f904220caa3ec8310ebd51ee02180b6a8f30e4444687fd069604ac15f831aa8ef057428f547583a614d2a38c237053a0a6c3da9470a8e708dc150947183ae0c72a37c60300ca0faa9bbc0d926ed51b640488b2a8d71fe44305469883a1a42a33c03d281151963d98788a81b07e4a065463812e09e2a30c03d261600aaa2fd36b0b095176205842ca8b7208444f83aca8b318dc42a54578bfe0faa9dfc73b277d50ee0f384f5022e50ec5bf545582ce15640d6545382e20d8a0c1c1170305514647e8912a89f0eac0c3944d905e228a9e5c7d92795512e47589110b114b9e3f292e6a89305840b1923e8feb04bc09682c710f21fd2a22c15b2889511e0b08163005551161b7940ea88704c40a852ed83f64bb2a20c1670359233e47e88cea87f0594989543d8b1250ee9af8152a8731e9c3d78788a86f191ca1ac809126150ce37c87bca863199421f46ab8d561ef2a17c1f7285b1f941d9542b914650a648c8588a84f00cc052542580ba01b2a11c74506c9508639d85570f11507e3f4941d907e4a6aa0dc15b06d6061aa0cc3710f8e0eaaa0bc36f27bd50562a587c50b0d504e48b924d056a4c62a08c15b281f1cbc1a6540d8fc6165aa05c62d04ed50262f39252a80f1f8c99a540587561d84a01c94711395006460891691ab235449353ff91de130a9fec167277d4fee0f884ff27f316249af8150a6db1f3c9b692e8a7bb1f449ee53f78fb215849c653f585360a84338827aa7e7212445940e589fe03949f8d24f0b114fbe1d493eda70e05429f5d24906394fa60638440a7cf1d1c29b53e5822e05329f1c4e507a61bb49f0c13509854f7e397815b0722152c3e281e70ada2444489888d1056251c1a6834b030a061c3b0875f24f601f4311869b01e6190c494926110e6247c13482c70dd6198c491539788ce0adc9cb42dd8e8205a416e8366a7bb4eb44a08686a7b720840a653d9882a10ba4b4c761106320c44b453d780b6091a9eac27906cd4f4e33580cf24e603ac2108854a7a34db42c353cf8bf2091a9e6c13302a14f2e0fc85650b2d4f262b08596a66b07e499a53c7a716052a9e2c1670a694f0e31d8434a7831cb429053bf881614d29ded36527774ad432353a183ce4e829dcc0b303ea4ea29dbc40f0131) (q (ReplayFast.packedGroup 6 0x71a062cae9064a2baa026ce751bce3a341948e13018a01342568d28809b01347208e7f8072175c73dc3cd1166212494d4de79d0601347208e7f1cf6108c20b84251d1e3a046f385d12a6a00c49b2807f1d0f20fc423884324c6201c95184050142117c3214e7f9d060ca470987bb03b6073c1f68e7f0bee00f402e83e900da215420f80ea9cef51340c24d299d220bc4aa98e76984701fc54743298652308c74884b31ce9308e1948d291d1a12bc6114d298bb634a2739c4c51ce301741f54d298652043c02683cf1cf612747438bb905ea1dfc7444c23aa6239ea331c07f01490ca6738804d1c8200d4062839b06523a349b18847108a2064499811f1846198c7488e7706460cc469486d51ce5198e06286630d8a0cc473b4e7398460134720803506523a349b1884711620f3c7394c23809a39041948c231d194d8e0268e41006a308c94d4e79834a0e2a194c04d1c82080473c8e91121e39e47488663009a39042ea8e71006a211c422881912660ca273cc04d1c8200d4a988e7b0bae39e4423929a9cf3013472085d7006a373e45883cc86530484363874b0651357e0d28399072e2e763bf838a951f211c40380a486ef0e6c1ce839719ce0cac5ce40c5818a550a194c17507320e5c0bf838b1cf103160628377009a39042e88e8f0bae39ec1948a8f08463a32547c04d1c82174474785d71cf605f42138de686ef013472080c50ba23a3c2eb8e7b0652043c0e781d506ee2a3c6af84270351357e0268e41018a308e2eb8e7b0ba2108c7474a8f809a39042e88e8f0bae39ec1cb8c2308461eb40e783971d1a151c2cb8c1e86ef013472080c50ba23a3c2ea8e910652043c0e781d5072e1dec3be81ab17ed03160268e41065200d41cb929b108e211444b93631d22556c0629547151e0ddc73c8cf987122fda547c04d1c8200d494d8843254633e473c817f1d1a1dec5474cf98efa2a3e74795350c8d031640c8e71009a390401a82011b9e0e641c6839b073a0e5c08f812103c2358469b8cf91a222a3c369815b0262357ca788883038e031406187f8aab71d2caa19547a6c6551c7484e898bb612a424e8e891d0e556639095558d4a1b62aa3c3292a8e3a242548e74aa8f0ca42ed87210db21a94743849d079e39eaaa1c39719414d8e0268e41065200d494d884711624a3c73ad52d1cf5198e34d86631ce939c607a80f31d0e39d45dcc399073621ee08586b105bd198e1cc839b0d261a6416f810b1d0d0ca6709887b1d1e01347208bb905e23a442ea86630652550c6f343299c26010c194466385e23a441cc83970e961d4c1c581a31d190ca6709887b1d1e54d45dc82e31cea0bc4748869b009a39042ea8e7706d2373c3d983990f5a0e341cd839d072e026c0cf9551071639c43a587830a7231b45098c9319022fdc1a28343060a062441483290d82252c4249363253600e473d43298baa0804384832912460854331896890f7556c5dc82e31cea0bc4748869b009a39042ea929b108a24cc43d86c50d821d2c5dc82f11d220e641cb838b024e068c9b195471d1921ee73b839b072e21eaaa3c4ad1cf539ce1e68e7a977301347208399073639cc73a82eb01fe39dc74882df0baa1a4caa395552ab64a6c42289332ab22ee4362555b809a390401880391bce109c73d555587320e6c07f82df0d623a1c17595551d212ee61cd83970d7a34441958bb8aab30e641cd80ff05be1ac47438693009a39041758e910baa1b1caaac49b1cf6012e0259362aa8f39cc73a8399073603fc16f8693009a39041758e910baa39dc73c87b30f5a0e5c74787850eaa346caa3884512661b041958bc4aa8f01347208e910baa551c10a5543aa6a01349de8e40aa6b188caa18e709ce739cc0268e412a6a3a3c2e88e791cee095410a883f24c2555473995351d1e39e40268e4107320e741cb8de7006255046368c931ce2556caa182af2ab154d6a9a8e78aabf084caaed53f01414946000800304d64944164553587320e5c649954d2a69556e0268e410ba24d94aa188471086201c95180a706de191aaacc04d1c824d9442192a30ba2190aaabcd730656345aaaac399072e324caa89534809b013402292daaaa7554c73c555187320e74a9e52ff995621ee640832b171101366f3955105da384c01782e11cea0bbc7488e77072e0134aaa887b25fe097c625555585de3a442e98e7b0bd3097c2f4404d85de177c74882ed1c2612cc73d804d24a555466f38e791cee073c0ea83972aa2384c0d3817b17ee554e1d08e72aaa3012496dc25f25b5553e6558323191d55361cc839d2815250e19e8c9c90f71a6c079954b058e21ec43988191286047c19886c4aa970c941919548a5ff1a6c079954b058e21ec439881912864bfc08f554b864e0ca4aa4c11f26ae1b12aa3ce791cee3a443d987ad07360e5c74787850eaa346c1938bc4aa8b01f4052554387320e7430f862104fa025c7405541867a4c1e3119306aa7f200c421553d811609d2940c035023e4a0410b553b8bee0faaa9cd29b0d8a54de4998844aa6b0cf473855338096494aa98c5e7079d54be34d86c4aa5b17741e7552b8d4a4cb2a94c39b073a4992942c4ef2509549e1c8872f1245549643f889a8f4722943d155238b6e0fa43575521841a082c14e46af8906136a355c6af0d55547e3978760aa3b0b5408686a505f5) (ReplayFast.packedGroup 6 0x39b41728e491c96554472188151c890dde2e38e091c9a16846f18377289a383c01b839907360b7c0768bb91cba126c34c8ead0d8a4a3c459881b023e564472443779772397424d86990b7a3a047218e511cd20ddc21484211cca395404286250a2e11ec92e840686ef16f47408e431772397424d86990006554c70782e31c92392c73c88af12660dda73cd5951cb90dde36283771c8939462de8e811c86188c5dc8e5d09361a647288e0f05c6392c3aa86c7128a4a8c92f4e519772397424d86992b1e2524363874b07320e5c3aa87531c96387e73c8e649c13382417385a117720b847288e1f1df238747828f131ded387e72882e11c120ba417385a11772387c6f98f192aa255fc74f4e1f9d4a377c70f95511c2e205470c4ea58f5a18ec3d987851d4a3cb47898df09e5b0e5caa88f2d1d363a543aa83a119593cb607a8699096600dc026839d072e3c4c75c82811e42552c6364f2187360e746344f13a5423ab6ac789489d4b37fc79095511d9a20547524e5185c20ba47058f2d1e2a554475788151db938267288e091e260b8479595511d5a205476c4e519ca23ccc6f74f37909608ca799c2e11be255346f488151bd5394612f92d6902b01341ce83972ac916862e3804d073a0e5c2d085d30b9a39347a282e12a9a3af478c8ef92aca3a7a2d0c5c717720e641cd8f330b9e205435382df05d20bac0768e5d0b42383a40ac04d073a0e5c7368fa305c255347968f151dba559475745a1893a00dc2e785cb0b3e1684026820307320e6c35382df00360b941748e4b1bc639a472495771c863cdc40a88db077e12ec2108e55010a1fa402a953b1ca13cde08f8121029205fc73095871cc93cce72682e91e91171e5dc804d0b8e167c2e585d70baa174479b8f491e8a0bac3538ef91c42094401a95612a3620fc42388db10323ccc24c84931e82561c79d4f33877e047c25d81491e762406390850e8b8f0e641cd89010b8e560c7c38f332b12382a799c5c71202560c7c38ddf177237fc24e80f500721a64ac982171e66211c42288191266047cac886c4ab2701341278dea9f0f564c7c3870500722ee4026959709664a3c45988af109224cc10b86c5049e1a64766559780722ee4acb83cd116621246e7c0391b9e085aacbc4a9093a3dfc3908f8a9f0f00e45dc804d2b2e127425784b31f163e0c2ed86a70db23c143a5877b04a2085c7c388432546191c30f86231d023a92acbcdcf2b0300e4ac04dcf9b9e0132ac9ce1d177238bc01c804d04a2085c42388b12b2638f4acac49b0799564e1cc839b2b131a9c16f95858026006c03655838b8e00e44808bb9009a560c12895851c5e562471e849b2b0156265dc8e2f009a094401c86a705ca085c70f8847108622c443783cd0bb6123c24a8e331c6e1c8436c877b1c76013412880db1c3256247155585809a560c12880db0b8e00e45dc8217108e210c458886f251e5614254849d095e3e2c7bf8f830bb61a9c3908ecd1eda1b64172877b1e423e1cac4c3a12b11561602680392b0955860769560ab230e6c1cb832b06623442ac6c1db039e03aaac1c5c71202560cac6558f91624a3aac6ce1d00722ee4782849d2b01561e3bd87210db13cce7998216ab0701341278eb48b8f24045dc804d1be63cdc71080352b06561c2e38f33042e562e1278ebc9e671a6424f80f5107e211c42288db103224cc1df928b023e1b1436381e10f8225d22e3c699093e036c01a80f5009a0e641cd839704a2085c41f8847108a210c46d8819126621bc23d928b023e1b143638545028e0cac38483311a163af479995890b8d561e06d8035009a3d241728ef91e32094410b884310de3af479983a12b123d14ac395771d3d562633f82bcab07560c75e52a1893e1a649505583809a093c1cd839d072e554474f8281161631146368c69056e31e43088c7b064a3be2480d44d0b7a0b8c4808df32b063be2ac3c28107420ae2ac1ce811d3e3c64abfc04d073a0e5c75e956585020e846364901809a00e4480894b1092085c6e7c24f04a23ad2480c03905d62ee402689011bfe382c6f7849b2b092406171944d0b5e16f42db80ff05d62ee415f95832afe1c1474089012ac92e6e19283311735240601c8dcf12010dde02683a105020ddaab2c039009a55947968eaf04a2085c421886f0c2619ec76e83a105020aea740c399073a3a02abfcbb905d603fcac18039009a55fcac2c2512b01560e02195830086126c2568e911f05560e7c584951d223e7aac0cdcf042d55fea268693057e55943628bb9057e5594abec49b1e0955ee24e83cc9b9f373c423557985023af2abbc399073a18b4740557580420b7aab9c2152ae34ad4321556baad620faab7c149023d55b6400956ba4c61012026c04d07360e7412e9264aad303d408f556786462c32ab2cf1505d63b82ab1c7210c25558607a839907362ee416f86a71f15556e17a82fb2ab3176c3bf9558aaa703cc07a8e4717723972431c62510c64c02aa3c32b06623202aa1cc450556312aa9ac2ff05ee51361cc839b01fe0b7aa14c13329ca4d8e93a814c9d2306840944e8f893a12cc2578e5d1cda39943528e8d8bc21dec36c4e8992661b12741c52309093a06045827c9ceb01f40504e4187320e74709c637012e09f2479c8f3124d379e41f82149a5318942024ae9a852220a194c573018e)))) (q (q (ReplayFast.packedGroup 6 0x574acd559d83ce0612acdc1e7030d506e0f2941aab330adc58d4beb864a0c8c5f555978f965392ac9c91d114a4aeaac8c69b058d512e3e581ed28964a12ac7c2b501c54a0e01a9283042d2d566be8dad08ba2d52ac5c05b04b2562601f8070aadf03d4249956eab0f127c36255838c3e09eaa9bd537042d55fe0458278aaf305349c383a8aaef06040525565a8da0292162c8730589556e2368cd2aaa71a7c18182c6aa9718b413d553b83e61f4c1d692bd269d235646a844088e711cc1ee87e8a8ff51fc0a553f188ba03040f893f101c553e602e931aa9d3178c929544f8c5a1962a26c75924d14a2e38689531249496e34c925b251550163e5858527db2e8c38a535d8ba64d741e653bb8c42237c45b88c5115e101c00088e0a72716b413d47f78fee22ba9bfc0970c6e105295cc77f0ad1381e01b8e07251d4ac600c80b6a54315d42bc850aa4bb15e42bd83e68ebb500c3ae525ba6ae1b1a928c31b063a0b3c7d1c23f0b913e1e1c487869c0f381c4594f839e8a0eb27a4d37f0d111fc640187f09e8b4e4c4504f41a8061d7a5eec4eb09fa140c5ee4f3b80b601c2799c28104653cb6080848687cf01741f345658fb21594a7c4f1982661f3419893ed07593c4e3a3817106c92ece1b8836f17653c163e3872d28093ab62b685470d7a25c45d187109d4b0dfc9904e918fae4ae2747c7df27193a1e02a82329d034d9473dc07f0c423a1a72ec2011092243a71ec84926c938ee39d852e9c6f1d5c61a4e2f82f64a0c94d4e298e961912712c07f014138862898e1b0fba1ef270ec1670a6d386e28986f50a15383e03f86210809382e950817b129220649454ddf9bbe085a3f6d2550fd9381e40d811e9bff1b5c3c24df78e0253a26f9c07f0c42496c20245c781f20b242e3929a974f37cc2cf8215107e49844398ba69be70b149288879108a084a6f7c59f253537a612782169bbf49544204dcf8a464cb25d3c2c50586169c005826a973b00e42eb83cc8b4b175c6e7459b85023b42118c7cd0752256438841a58b420ddc02681a51dca37cc7109551006a03cc74f85a50b3655e4118484d8baa1a6c10b82c70b8f21cc41f459bab160132118c5c7107e085c2cf859b058e213411845c7909621cc2e345a586ee3b9402683031df1069670785a106ee01341cd80390bae06946f68ddf01e62e746f48def0606094410b883f109621cc16385a50d261a7c11a8dff009e01546fb8e071c0612a40a48ba69c0f0e641ce84c507d64c7c2da802104f92e765ce8e5d1bdd37eea0c8d5f8ffa226a5cec0f30bae00e424e84af095212cc6ff8e071c06382c3528def009a0c0c1288217107e212c4399263058e0b0c2d385a5046208d4131804f00aa37dc26283e7090a10dc28a8523081237ea0d2c399072e39fc5ce8e1b095e12cc77881a51de52e7673f85d7007201345ce8d5f095e12b424a84a11c7a38bc71985db0d4a1c8436c874b0efa387471d82510c464eec10b4d5f9cfe2e741b4804d07320e6c1ce83971c4a127425484b31abe3e7c7c18f8f0bb61a9439086d907123c3c1818c7f19022fcc6478c69068607943e68281289d357e6af82fa9c4b013471b8d5f1c7a38941278e189c4b129c719849b1c5e175c01c804d042e39ec41f85a30bd617c49318e25098a0f941f584370036121c28a85231c5202142044e7b8bae00e41dc804d04061a6c10b883f123e189420f8e289c2f0794a274b9daaa20e641cb8e17095e12cc7558eaf034b06945ce4e5d809a39661cd83031909390e07c8e429ca3175c01c929a9c9b00e473d4e438d3e11ea70fc329124d383e1bb82f49bc70c0c19b4d2780160b2268cc7cd0e220eb44acc8a512b124b6499892c9a1b0b2443e883c850f01341c68285050e4bda685c7cd075916861bb8e4d0b423922608c74b0c8d21de0908817115e0f32040c2030102014400645a19bc6168443b8c111cba127424d8e0f05e239b2608c87718220e641cb8d0b1c1e12bc70f4d0b8086067c704487790ee391c026830307320e6c1cb8e4b05ea0bdc6858e5d02021a942458d0d1a4e390a686c0430f6607547208e910a69342e02683030d3e03e41638875110e391412983a10669304643b8e47009a0c0c1cc839b072e342c72582f505ee39443698e5d1a1a346424a836b1cca06846084e519c96391c1cc839b05ea0bdc3698d0d1cb20cf4abb8e429a17342c72e83891d020bc47284e8185f639e60218e09820204a2685c49b092a39b43bf8e6490ef1c1472880431c12391c026830310ee39b424d84ad1cba39940808e9090ef39a472c8e5d0d3e03e424a82c71cca21dc0d092a31cf20bc47258c0d067a390c74085ad0b7a1b62606c39907360e5c6858d0f06e2303273cc5cf0e9655447218e738c46191a72cce690f661eb40ea81010d4a122c72c8e650a6a39047218e7305e21e22739c39907360bc47258759067a343a72cc6a50202122c2ad8e558bb61b62728ce0f093a12bc2548e5d1cca556c7304e098e0a38247478e0e9c13391c1cc83971c1239b42568e6503424ac417b4e09aaee390c026830307320e6c1cb82f11c96349e722833d0742342a2d0c5a11bc533ae2fb8e728b8f08c42d282c68b43391472c8e47009a0c0c3dd87ad0736168473486910cfe349a2d0ce47009a0c0c1cd839d2aee390c1408cea86ef171c7048de306ee) (q (ReplayFast.packedGroup 6 0xa0483548bd87a64e1426188eb11790d1e32d87b52c6e32ac8529663064619dcb0b83f9191e32dc13088bd0632223446682bf0596110464d81bd068d1cce28190b68d2f183c2ee85db049a172c2d590a71cce39ac862825d20de1a5c857965d217d1a5e10183b90cb61ed41f685f100aa598c3e4833106561c1c3408235190224d492a83190596248c64987330d2e2482b31c7b5195642941918677191e32dc18e83d3027e3332b2ec7b500ba0fac2669317063a19dcaa390a5a14a32aaa92d4f12a4a0ea2b13c325170942961568c7a832b177c14c861b032a596a7f4d65d18990656b25819505c63fa4b2b9661212b424c33f908e9fd31ed418c82412635065636a85dd05f64254b2b8fe90cfe06541598fe3059a177436a85af2176328408b84b30962127c5fb90a52b8242820cac5dd1fd219fc7f187b50f52592c2ee87252c3a03343dd87b92c4e313c08b84b30962127c5f790a5214207d40ca848909920772a00d4010b113fa685390c52cc63fa284ad661211642547ee96638966313c1598ca0acc30c8c1938c4aacbf07f493550bfa17e0fcc85c565d87a63142b22c1eb2c89596e5bd82b31711596619883331895595e64082b3188d5956045829aaca704cc0988c870a0e322ab28d3610b11593e1e984c2ac9b2e2415b8ae6ac97592c15682b31889592e62582a918d959260a8812b02620c7464654f3844208dca7956478ac21e0ab22c5012c79590e58a82b7194159060678678ac7f4d3c95e8478ac7b1f4ca158478ac7707ec961563999560acc62c5637995658d615b8b1eac672c7cb18c2af18f5588e63e82af1641584601080b6abf357e415782ad162157e663682b71615425e6569089856e2c8214cc7a905320ec43d885df212e32a484483a10bb61e14afc9094a1131ea41d88ca92112588c62b860f2c21588e84487a9076232a41968b94a12f1ea41d887b10cfe425c2ed87852c4632b41d0908ea7db13f49f68588ac5f1b843718ccf192258b609f962b846e0c72b11c5db0cfe588ab14c2b515f1029e37187148147029c00080a2ac4f19fc85d562581ea1fa2b11c7552175588602e9316ac3f117465a50978cfe425ab0ed61d16220acc584561d856a0adc625561b82ca0d8a84dc07701410c5662d82b516410a663d887a92136176c3c283b10bbe424c1d082990c1e0c52861c03b0f761ee417f82f701fe48fc015805924e10c568628cad19561af46504299a136176c2ef9093218a0e843d483b10f621e143dc87b5195232b4625875705fe0bdc1548253218631b48378b8105960c54649836f17ee066c0c88298ac330ccc5c45617819a0a6ab0acb2106da2c3ab09c91712761a0284dc5df2135584666f960f86622e52b06c2ab18f1582e6258c5b06da3122b04cbf1055a2fda9accc5b26b231240e48165076657fa9acc36d06de312c9ac8beeac0f01741f456058cee56faafbc5ad0b5657dab01c12100160292b00c0f32b2157fe62d8bef06e2312aafec2b1195157ee4a88710a96b338464c94b506da4d6465455f98eaa3382afbc295048e006413c55f58f620d841b18295012609e2af9caf9161e0dbc5904dff8f621ea46ff54b5980652d467055b588ca56d292dc49f24b555ce2e895728b8f1a7c2e34863877a218aa14c4ef285150f60f6943c81cb07a407242db8b860b6aae5c4ff2b9551362e7944cabe301f4abb557b806e55ea78cc4eb1e3138be0188e2e9d5b1f047564e0b8b9a382aa85c4592a15541627f9504a9471174a5152ad83ce4ab2a4dc7c5293554a60f49442a7f7118c9fd524789ce491a5c0d5291701570e2f995c2ab3f14fcacf544b89ce512aaf7c031042d57b601a82169d230e6474855dd80660f32934c5cf24d133e61c28cf886530e54194539188ae4e429cbc1f1272d4e0e2a1938292e315b44b8496d8f9625b2addc25d2bb9540609d95ba8d5f1be435754cd86de5402a64c1f9299951562ae94c8a8330794a0c541583f251529fec1e728294efe2ad93bea60715749fe52eb87724c0a4aec1fb12b92556102895483630e5c0d8490f8402243a23cc7d308f14b6e01f92da9517033c97549eb8392074c07549d3abda274c545836b13d5274e1b6837113a557b653c8a9706de2752af5ca1708aa28b2af4c2a713e1579e50882a513e1579600a801718b939362eb84af1c99578e03e862304d157869fa8274abbf103c069844ca93b1c04a4e55dd8bb61c8497e55db8be617d43de4de384a2378a756c4f31d595766371830eabaf1564a0655d58116021c14f55d38b0e528422055d18faa1cec39287bd0bb64c22ae7c1670a6557360fc8592ab970c9ca7355c98f6a1ec43598c5cab8f16e42d88612aa471cfc0b3847f0aba14ca5a5c01b0272548a5a4cb4b169211642328d9496932d2c5a4845716cd57163178414ab87189c2ec85c89697118c2308455169557062ae848aab7f17ec1f455bd80be0772addc23d063956e62bd80cf03b926ce0f5814c936326c44d985c895cb07940f781eb15c9565e273959695b7242446f4ac5958a13a456d4dbb8ada15c46dd55b789ea152482f55b58182228c40880e2ab6719bc2e455b18aaa102cad7d4870b2e07240e685350f622152ad6c0c108be197c22055ab83fe1f9c2ca55a98d4e1b62ad3c08b04f556963d487b10f05568e0fe80eaab4332fc35e8cdaab3f) (ReplayFast.packedGroup 6 0x2454488837d0712210445f8c4918b64e141fc83fb2a4e1cbc1ea8e7f0dde1ae4a4d4de79896598cb2d4241836a01845c080cd18ae19dc62695a318aa116c3e78c4b1bce0e8485f824118960e84ad18c550f9e596c3dd87b90f5213fc857943d0256043c0ee81af0ace4d6285fc1f516f62fbca1d8c4e9bcf06d40308b81019a065462b8677189a568c62a82110f6a42fc6258b7b1bce598cb30800f246a595a85fcc57170219dc626821100b6379e6258b7b00e2598c01e96592c721b5417f4b81ac96315a1eec23306af212c6f342419bfe57fa0d9c0311cea062ea9f821683131ea4b1d40618f520184b1d81b482b3107c2264061832a056412a81b500c2062c65480b3180606240c9d3f719c106260f2809b0311062e0da819502b20954159964b0cee327c22b824f06ad01860ca815904aa026c0da85b10b5e1eec3dc87b5032632a466c82a503e61f4c63c818b05520da403084791806228c16b8919105e4d3cacf84dd19a6574466f84f31981062e65482a518f219dc65a824f04aa33840c5836908f2228c48c80b30365064e15983dd194d018606685b10b561eec3dc81f5015202bc0c9838103ba090403043dd8566592c33b8c9f08b6093c12a83578b6202ac0588b8121cd06261b8895b114620bc3d4938d0a720624660811717290b5e2a48cc085531ec43d487850f121ad436885391982337c279951112e106ce601845527f9062e1528c790fa607cc670809b0b621ec40598c0306e2152c1d4889f11462204417941b255a32640dd815506c60d9405882bf2bee0c3464680e905ad05660da81950f52315cb1d815927ee06d40ca8c570f5258ec0ac964b0422316c0598bef2bfe062c1c587a92c76312c0f281fd019a315c04d85b10f761ee405580b1271a0aa42aa882f189e2e041ab8c5312ce4c14b0b861d0d6a0d420c5cc572c9619dc62684570f52312c0f2938f01364e341548425238a1554414882f189e314c47d8967260a1cb40ae849b0a3d0566b258677189a312c3e8809b18aa07cc0ac818b17de4db49cd89131056506c624837f1bfd062eb2580cd0b6216ac3dd87b903ea02a405782411bfe064c1c081dd00c301849fa4159ac9619dc6268c5508b6312c0f987d113e6026c10085b10b961ec432d8c5b01662fbcaff854b27fa5a0c4888913006a233441582172b3e4ab441f8c53037a05540ab81592ba610fc3f483fd009e0f7429b8c51090202ac85f4189831206cc0c5539b88b6161c9b6c549189d0aa69c685550a724e6c62942418f761ee492494cf03ba4fd40b08241005506d60ca81b5055219dcafe82010f522c7465a83b126d24b0c66c81f708ba300c1b48a3706f20e1464c8ce125cb4f7c9fe4315a5e633620dad36d055219dc13f95fd0f520ad458993a12c3a0ec49b492c31636077c22d836906f20e14587831502b61cbc2a593fd27a22444489888d1056511497292ac82a71c5c4ab8825029f054c0da814ead0306ec0c253a1abfa1ea498a536d855219dcafe87a907624da496181f706d20aa413f95fd06f20e1462b961d16125a0462a8c49062a152c9fe815b0e5e24449d0936d111a4b94a2256838a964ff4967818aad032c2422f8c4cac5312cc73f561dac522fba154c2a918ae2c741538c78abfb587462b95fd163959fe1f480d505355816b3780652c0959f69488b490cee09e2b20c5ad0b564bbcb20567b812e10bab3cc08d08990d461a882fa97031ec43dc87a90f6a2e0402d882cacef1f349f7406180c20922b3ac12905f52f5627584f717a94d9e2d685ab26ce5906b2080eaa7df07ac9f750938112424aa52d2910076424c94887bb0f7200ec0ce94a4ace7016426d567182e20d9ab37c065048d59ae6ab84551ad959a637192772a5159560689654aa4b1f340f59524ac8f0ea44ac8714a94f018c26683ea85af0b5c0eb94a685af1eec3dc87b503ba0b5c18f42998f621ea4b2341958532177c0ca96690f521ed4b358ca926d24b0cb1d8cd903962c745ca966d88c6183c66f94e3191a097418e566bacd20da43da860f19be09745ca96498f9a07ac19885030752227c4109648acd31ea4b34963b00e559a662b8ca9054a31e433b861b19520da43d487b50bb61c9465a9621172a0cb4b31908d19b20f4c2838ccaaccf1f04371813125ed59963d4965eacc707ac27f84552c79597602d8059063d4ac63e581ed0a021622862c00f256142fe058802aa1732e5c66d84e91999424e0c980b68553424c15482b5161542be27f93f8a14f2b9c58d81ed27d90d5e3dd87b900324c2c1ab9616a1272c241578c44a0ef0fbc855469783e658f21abc35727e906562ef82990b5a1ea43da819506f24da4961963b03960734039860f04ba0c7434b867f211e4a449fa963312420cac837cae7055e2e0a490cc69055e2c3234bd09320de248433b82770d2e41dc84ac281170524865a490b88d2f58cc13b832b20ee0a0463441958bbe0a643da81950c1e1a5c84a825d172e1ccc33b89210cfe2e24733c32517162e1418e812b027e2e3c37084eb117924862ee90a70cee42e41f69621215d1cce5c482ad17051a5e30783690b5a425434b867f04ba2484399893584ba58dc65590a5068e019c191867709da323c98b949d199924863da84dd068e0cc41958c8106320c74165812b027e328c37088bd193e19dc636827720e6))) (q (ReplayFast.packedGroup 6 0x3a92ae9c2cb1d4a57460e8831eab3f0afc1658c472b2b04c4aec556ba70e26caa79c3d3294b1b8426153ed913611e29b6c1ed15d14d9e3e78588a38704c40a651b986ce324a8d9c5570a692ba6a78850115d146aeafc8b1d233b58346544b819702592c65482a518f1446e5c48b83055a2e5288bc4550d2d430e01c83cc9f6b115c6aa4883816249221a3c6e306561c52125c7cf2c261622119c4f50a02330a0cac7d3215d01862d9806104660d1c5ca8195042216c43d887a90f6a58ec65481eb2236337c198911703fa5904073824b2c92176c1b4878519c20dc460180a92185092e5ca85030436092c11b94f3191a220c0988fb48497039c03480670b6616c42d685ab0f761ee43da824b0cf1445e5ca8cdf0662140c88b511b8b66183c030424b849621ac91f92490636443e08381dc90d7033c43550bf88ae11846594fd38dc604c493c4e67a4ea054249ac7cf08c242ba1a3c5b300c2183c1a3486b81120234adc94a708990d1e2ee85db0f5216cc119963b00c201a4033824d032a172c2d5911b03fa21ac1a389350cfe49ac8ce91c300720fb410b91a7108e0fac26288b12b2a46e249ac5b300c208cc3d4963b10d60d1c0ca806922360ab42d9806104ba177412681950b9616ac49a86772c0e4d9a49ac5b3046607f42ee87a900c209340ca85ad0b9616ac33c84372c8246cc2cb91972afe107c7e94347855a0d1c22b8935066231ec33b8cb6926b1ccc33b8b8a868f0e8412e8e67172e24d426e834690d716cc119819500c201a43d4963b223607f412e85ad235621ac33f84572c8243ac64f867718da55fc140910e90d716cc030825d0466036c12685ab26da09fc33b82b92c0e21ac42590bea6db16cc11981fd0f5258ec2d68c6d2c82439cabf92158502442a8d5c7a90b6608ccb1d8cab00c22e240fe806900ce036c12681950b6216b42e585ab0f6a0cac6408215063a210c41681d7027e21bc1f582b904fe19e4b3c9640a23709742ed824d0f621ea432d87b522360ab43e891ab19b653bc5c98c7703d60cc433b8cb308ae4854b3b815106d2208c41287851276255c66e86810eaa1c5a90ac12b02620c7464551ab8fa20ab412e87b508c246ac90a8b97215e04ac098831d191d48560f984610fa21ec43d4865b0f6a13f49f685892c7a245448b836912a624ec3c287170d021d54b178c7ca35709741d08e67172e4e6c1a34e6784ba1ed419887330cee399a88dc2010b6616c42e58a131712329c655939b03da1f3c23094e30b12320448a831d104222fc095813f2492052c1fc8ca300ee00d4af683db2896589441f51178a26086a879cca7214f0ab463b4fd3a356442c31080851fa542562f883de9fb305c40b4848a9bbf377c7434fd3807255ac10b4de782a219f693a8710846706540308de70cfa19dc11987a90f6a2c7463c82ab19522e549b492c319b2072cb364fb7a6d2144a7dac82502a13ece09f831c8cfb06540308de70466183c66f8b1d196a11642d685ab0cf209fc12685cb04ba581c33e95ef107e210c425886f217e583c15d467d849a3f4c7d983571d0d08ce3d482330f6a183c7da867f0cfa09749b492c303960c747db86772c66248437194a5055e2b9c19590a69f6f1ea496181cd07624a447db4fb58c1e08cc12e87b50f524b0c0e5831d26d24a442d68fb51fb219dcb1982791242425406f90cb88c22c6a84ad1b321e6446c19590949fb31ea496181cd07623ede2d685ab076a19e27dacfb51fb20aa4b3e86771f6e0a042328b0a87bb00e410b4233abf219dca88827f049a172c2d59607242a176c2ee860f04ba58dc1ee80312bde20fc4239261109622c4af19117046657e433b82a92bf219dc217843521ea43b49b690caa22f57e433b82a92bf219dc217843523ae445c904936d812e5714470855b26d90f76afc86770552544413f959f07ae0f541ee8fb2ab3f57e433b82a91fa548562d595f90cee581c154824d0b96196c2ed860f04ba58dc3e48681127222fc90a83572bf219dca88827f0466567a90ad1a7242a1c2c1fc559fabf219dc15490f29e6f3cdc41f423387ae0f54119553f89ee1af438b5511993e0adc589541b856e327ca0d8ca2a99f118c3e59304a94b2e0ca718c76a8370f4cad653a189fe53b29cdc4ff29dd4e3e3118643125224c49308849000a085a9b6c6bd212d379e0ca82111bcd4d9e8cb90bf0072377a982c1f109fa1624938d24f01c142fe87391a11d0f17c47434de780761eec3dc94a500da4a4402b805924e21bbe2ed82fe8553119422b8b128483140c4b741b599020adc5864061836a018412081fb26cd09060ca824104aa01840da86ef19520a9463c8677019a568c66c8cb5172a11543e981f30b5a1ea43da90af2cc604ac0988369191a0aa4a5a82cb2bea0c7a377c2550566592c33b8c9f019a568c653845b0f9e16bcb2d87bb0f72196c3da81ed09fe42bc2c481c1025604cc48a8911194622fc46686ef07f20fec21f8bf707a20f241fe81f509b610cca7095c08ddf13fca1d8e7f07f5090603081b5032a2e0433b80cd18ae313412083692b4631543778bef1bce596c22d8c4b03e61f3c27f96610b12595c48a88bf270a0fec6288e7f253a4d341658c489bcf116c625869709e2313a377d5a318aa0da42e5865b1bce596c1b4845b189607cc3e7856d09fe5964b308589042a) (q (ReplayFast.packedGroup 6 0x58340f987b50cea5b0c03086712a9e520ca7681b52a221f3c19181312cc659441b4810f0d9a0be48da8153235e127cb2154ed846e5b4aa0dc0a70cee54443e7856d04fe5834b61865b0f6a283c5098b1103e20304a7694a3122a244448b8821119a4934a0d95ad07ae5934070807f2c5a06d41c981310ffa052c0788177005e1fc2b6dc04302515b6635a86b2adaf2e342a38b98adab1e1464856d3859e0c62b68cca3056e2c5ab67c5371949553eb5582b729eb284450a85c8827b135c269813d07d151fe1e383c309a50ed6aa3954e82a7083c1e386b10b91029eb6186710cea19dc03087a90cb61ed448d8153172632cc64596c90ae6115c1c98131014e534c9628b1b03be072c0e681f7076203041da8c0128fe332427693fea8ff136c26c847f09ba32fc668811702ba51fa053cb93191653bc66d96570f92029c4ab88252a520b4458d4153ad86246c3d4866d0ce219d433b80610cb61184a4194d3258a077c0e581cd03ee0ec41da836902a62e2c5c296cb15ce2dbc06094f5171e13949ff54f58f9e118432d87b509b6136423f84dd17221624a5194f5122a0ff404d824b117e18ec1fd83c9085d054e96281df0f520ec41b481f729a6196c1c283790cb25b3c09896d116262be458a8153161d5b4623084ff0f9e162448a88bf1042052c1fd83c92da22fe408b8caeada31f3c2c48917249a0304a5180e107fa026c21756cf99062fcc6428c7f02a7045c0a954838cda19d403086129237520c11b891a876b0fa400c823907695b3638b823317195b2e4ce89a10b91285e50b8a190b915b265168a310b91287650e8a210b915b1e167831aad8b0c9405356c38cda018433a8616ad8315542cb56bf807601c2b5bd6b700e1523e37681350f621ed44778881291d5af627a81ed022e4d845bf56bb8f521ed43668724ad7313d4099944b29ca127cb2850b98e6a057c28f4bdd97ba42e2b5bc03b2b455ad62e88216ad6713e4b58c4ff197d5abe22c80c127fd5ab6106820b2c2d523e260948f08d60afc359471789f613cc5c947138e2e1e4438956ab930225f42e456a986f20ec2b51c2a518e157feaff8c54ad3f2c7c1558c7aad175a2c58d569586da1cbc35e875ead2715f4b518455054a327ab44c3d70fd15a0e4318292acb35a2462a539bad062fba99bc455162527be58a82a7189d054e0ad933680c34e6c03089ef02a62e6433694d5171218349ac533788aa13c40f38549266d4e6e030860d2735234e26c88d309a559160478278a7375a544f793f700c219b4b4f96932d2a194433587b10f52176c30587850f064e6cb2283690a725964b558ca7193e1154b4980610cda5a7c305939b2d2a19443d887a90bb61e141b487830a725914b2c96a92d570a94b1f8c54ad53329c65081ed0b062454410814f022e33e2b49c0612d3e27bcb4a86510cd619b46228c6d065a4fdc6378c772d26598ab4ad69f02a60184336860d2d4d12deb4a84b6ad4f31f462d82a519595a9629b81d109b55a8e637845518ed572e09895caad4320acace53ff826a4ffa418c75f10620612a2fd45f2a3d4ffe1e986ed27fd054e030860d00c2054c336969f0c165912b4ac46b1bed591662c8cab054a31eaaffcc77054a329aacfc4ff29131f149fc4c4986e230020a9d69513de0184336969f18925464a8a84dd29121f04a03959f171232845fb965902a5567e3e09359054a0cb45f88c7102a7045c35e8152a9132decb2c85390e96501c2aa95ff29113126b4f80610cd619b4b5093592b3e0a946378c4918ed567e335866d189a3154624c455189152263e08b7b17de313c62981e1022e54fc0ae948912ad4d665bd82a5170531260f9874b0f621ea4b2c96852c8a24541b4836d11025a5c1528c4926b2567c1b156a180c219ac3e0969f18962e246538c9f066614040f684550b1224544a9953f19415a7e0c489eead3b1154626486d90da2102b4dc89f07515a660f68ead0d7a1e5ca4d569798da0cc4b22836906da0dc46358bf102ca0d8c15f82cb2b2a31a24f7c9ef2d2b1834030569386d237fab48cc9f055631bab47cc7d055632b2b46cb8305562e22b45cca7055631da3f8c7f101494d8e9b18710ad0b14043e58588aa87330c64d854902b64cde99b858293df018433689ef1613550c5848b11054a2c2a584cb092a87550c15882a718d959f6165929ca87704fc18f49f383fe4f224f7c0610cda182cb42942f0ca65a2c4f796872d0659f419989f32d1a1f04a1d8b1493e70ccc030866d0ca65a2cb3e942f2d060a9c4f9968da6d25a224f9c7c1287631c24f7cb0918b64da43358c4d08b250bc5f789f313de19ec3d48c5527fa0ec41b4837927be3122b45c3851bfd50be1c1942ead132c6c1538c76ad0f2b9c1538b82ad0b316458f82a718f55a0e57c82a717e159f659082a718f959e63c094fcacdb59549fa565b991a587ca718cdeacaf336c1958c8aa6734ce42c3561fac3e2c72b25c8210295592658d82af18ed23c623088f0a76707d49d956418f8a151c2c256398aaa16429ffd3ff088158de23684c09a670cc41918d32832b04c40ca562fa5660542b12c54b06e258fa030c5d900c1584e22d88f183da092a469c139091506de09883d30dda130c47888f511a6209c9c881b702a158362308c770cee57f622b8cb2abef04c49fc54f38a0604cca7955f58596) (ReplayFast.packedGroup 6 0x53b46468323087f1bb4b178134836b19b4a698ca9198219dc3da962d172a32340988323036a141cb3241b5a9a632a45ca8cb519b203de27a87d308aa4fe204fc66d014e2c7466081b5014e19b407b87b5013e018451a8a392b324c2207bc66d014e03dc5ca41b785a60d8a07bc66d014e337c04f8677196a03042b98061146a28e498496c30f521ed427d81e901c206dc665813301ee53b46708c8d0aca4da41c98c0319521f344ba883302ba16442aa8cd2836f19b405380e1013e19dc0308a3514724c24b6186750f6a06da1a0cc0306e233820dbc1b7191a04c41c981e909f632d406085730cfa54a409e8ce1103a11fc2b287fd19a6057460142bb8f821af4388409f8cee19b40538cb50182018451a8a3926125b0c32d87b509ba2e5404f8507199611649ff8924813f19b4053809f19bd03de09981e90f821af473394e481c30cc49b48ca8813f07a426e86770cda029c65a80c10ae6018451a8a39261228dc51996c3049a09fc32d87b508b219f44388c8d07260cac37181312a522074411887f119a1ff49268311061e110421f808301c23a1c02a80f710a6214442787f9112e21bc04f82bb0f9a59dc491834106e921c63368a3514725b7c984467d8f821af4a768c8d06561b8c33e9528836b19b40538b95234e029c336867719b2587c6608cb50cea13d40da8ccb07a60f9490341b5814e19b466c8cc109ea0184b6181b5163a19dcb0f8870a34f029c3368b950a16137403096c3014e06d43368b1d19b219dcb0f8cc110e31ed4b168c8d014e19b40f88131212e300c0308a3514724c2433b8cb52d86093413f87b10f52196c4388ce10d963e1e2b38f86a12f152408b8583190f4d7c0a5487182620e4c0f880c10ae61f14acf94a30b120c8c48a8911122e0aec41087fd249a21c40a5808301c2201c08b8119014906d63368cd9198228d451c93090a262e5433b866d2c3e2c7466f84f303e21f2c2c4891512a61ed40da8ccb2d720cac492d4ed191906d60db965a814f029c3d481b509ba597c4924b91971a137c5c74925814e520ca77964d014e520ca7781b509f2590a0dad483014e5b0c3d481b503fa249493586750cee141c5c58b8d07ca2e3c22b867717160f4c4d081fd2d5a03343dd87b90f524e34ad1855501562e4491f846d29c24812492c0a7036a07f43d4926b014e06d49fb80612d86029ca4181b50f5224e44924a178646324249cc5632719249633886750cee141c1f296ad29de15f43da89250d9a53b4b298939142e327c65c8bf919061f440f5967a942f115c1e98a1703fa03348d08323190a2fcc0348b17022e410a58bc7bb0f7203ec0944a1799021bb445e49399976328c5fe8ccf190e1f440f5811706e20c8cabc4925942e28742e48457002e00a44e68a250252045c340c3d3208506d6053948329de593433b82a9014e520ca7780610cea19c4aa787b10f521a040fc85630b2a141c1f281b50d963e1a0dad6c3014e520ca7786772a22141cb6883d3026615cc03086750ce2553c336865b0f6a196484b87c30e4253b40da8393235e1bb4588964f064623bc8d491a70e9a2492340c0a7290653bc03086750ce2553c3da9599014e5834a4180610cea19c4b6194ef2a9e1b2c14c863b0cee0aa4a88865b0f6a141ca7681b5235e2c4458b87d10646523c49c8680ac1b018433a8671014e520ca77954f0d9a1ed4b6180a72906018433a867129de553c84b960d0f8619dc15495110cb653b40da91af16222be458b8ae52cf70c8c1b8948f2d35583628395998d9a541aa77c1ff2589506ea0d8b9709f2330aa0dc50309ee2e328d7c2b701824ffc6514135826a593a644c1651d492d2e44f878706d20ea24bac953291e1ad4a7241b7846e04fc94386b1063d029eb61827f00c2029cb068c89194e56645c981b709f232fa0dbc9750cea19c4b64867719661ed45a58cc929da322c19181b6a15f043c17c4b4b83d61f445188a2d0cee1ec43d4865b0f6a58b45a58c8b02620c8c91f93ef02a20da4411893b0d9a097434096170c7609bc3c28c9706da33724bad4ef1726336c33a87d10cee19c43da81eb066242bca0d8975199142be19881eb0fa2322c0988e672d89322664484ff09e22e32644d1af2d5a09fc053960d2d8619c433a867700c2196c3da8c89171207cc9b3891511de42bc4d08b8b2d964f8c5c78b4b079e48fc12e824b2c2e595431d967aa70b1ec43d4836906e21e145cc50af8cea1ed433896cb29da2e12644d1af0f9e09fc053960d2d8601846448131215e1ed403086770cea19c4053827f2c1a1f3c8d796ad03da4d9c48a88ef2d8632249c285c3193e4f8c6518b4b2daa2fdc0fa923f01524bbab6ac1ed26ce245409888211942045c0a553858262172450a90af864642ba644c1ed26ce245445f96ad019a19dc3da96d526125b74b6f8c8319124e146434c8983da4d9cb5693092dbe244444686770cb61ed45a5923f04ba092cb0b9655190a0f3c31d826104de025c63f8433269a2fcca9185671912324439a815f06da0d32b6fc7b529d95b7648888cd111a24544778c9f190208dcb169617063a0c64651826102560afc16c93912c9e324c0de8797069d5b560128a09046e4fd41658318ada71d54b6a56639bee2822a0dc237027e581c18f81531bed46be05391af09fe59328d7c0a72c9a19dca0d827f014e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c08c8113021e04b42a38913128e244446692d1014e07d42b6865b0796567c1c9832318da283c5098c9f018e4fa4a1887fd07ae0f540418155001a588c943872f2a4e1b9c1838293067e099493d883c8797027c49290f303da19ec5c0945308c21f3c2c48871235e4fe41a781190226151c2af8911119a245445f824d0e0a029c3d887b52a025394943872f00d20f2c1b6949909660fea1e5c7b5295a0c0432d8c6d142a283c5098335193e20b444293e900ee5a221a7c12d013e249487981ed08c21f3c643858884c71eec3d887b90f521ed4a56831d105a1804097c5bf0cf104b69fc809f124a43cc43891af0a8e19ec5c0855f03da514c23087cf0b122444446891511ce15b4126870500c21eec3d887b90f521ed40e0812b037604c4099812d025e050cacf8e672a0252b4a72831b063a4a1c15f82cf0c021cbc1a79479040a0e846368a1514260cd413185c9110a19bc3f495bf079612da9fcc09f124a43cc23087cf27f257dcacf56238f620df46cd948f034d4fe604f8925235e588c879887103da11843e7858927f2027c49290f30ada24443d8945329ca4a1c39787b50cf62e04a5695010232044c2a388fb119a223423081ed00c21eec3dc87a9038204ac0dd8133025e0c6c18e94791cce0afc167860106da0d3c6368a15141e284c13282630b92003433788cb193e0fa4a188df708d6147c2035623813e249487984610f9e50f2a40c7b10f525202a29c09f124a582487987cf10e213d408b854916fe244c4159453013e24942af87b10f52196c36988f10c761e141b4837f2b3a056c9435453813e24948799609235e027c492887109ea1f3c5bf89151042045c0f6962309ea1f3c5bf8911111a2454410811703da249404f87b528a604ac0a55623ab3e587e098814aa8a7514c18d560d83a20d9a2afc67b00c2157cad9c5b70c2542960f68eac95d3322c64296991921157e053809f0f52157c49290a5076a567c57490f31272027c49290a50abe0ed4acf8ae921e6029cb0495b327ee46baad9c09f0dc604c40f087c90a0621c435e811726c52ba637187c9013e1ec43d481ed0a022ba48d795b32c121184b42891512a60e2438886b50ace1e1aad9c09f0f9204c4b5e887095d314040f6856d0dc604c41c987c9013e1ec432d84612d0a594457489151222080c44089532a4e248caec96970e221ca439580f3055a08a435d8a131a19567e63482ad190155e63138658aa9f1cbca4d5511855a31baa72c16506fa0b2c1b154ad8416083c18c548f8c6255faa29c2bf059653349434ba397461c4a993d6810299157e2af8925264e027c05387a928a624e487954838f621ea41c48784a8a7027c7338871214a13ec3e487b103da11842c4944b122a11ac23689532d720cc4652855d2b9d239627d9285097223944765327813e24944389609022e0784852855f1cce1b843e480a700c24c9c879948328520cc4636839528a6523c50a8a110f761ec43dc87a90cb61ed43a5894d07163294165817106320d9c30086310b91514ea4785710f62196c2a6894d194a52b464982cb28a552b6a93872f06de257c3af494d8ae24e0c39688fd1299520e04f9609014e1af4a418331291f4fdc6565483822e078409986e109f61f2493bd27702994c9e04f892510e2582408b81e1214a157c733813309f61f246438b7e9ccf31cc1568ca28abf027c2af892521e6399c3d48939014d46be65682ad18f9399e04f8925253a0b2c15f87b51f6621c42af90f3014e018473393f70db1399e04f92872c12078408b931d235e399a98ec54d240d4a1e64982ad18d5481ea66836f02b652b28d7c0a727ee0e2a8d4c8a3105e4d128d3c5f30c2524960c480a68abf029c04f80610f761ec43dc87a90cb61ed43e7823303da58ec8528871124a58242308589122223347d9929d0416180416582cd0abe0cc46368a150b9219bc64f93e907a237dca2a848a8abf027cb048461057e1ea43dd87b90f62180410581ed0f9e1624488888d122a254c030855f06d241bc73386b50e2541be35e87129ccf1ea43dd87b90f621804105809f00c2399c1568a15263a32b2733c7a90f761ee43d886010416281498e8c7c8abf1a5cb4c8a15192632b42e4929919f24c9c2af8ca492eb0ab45f84925813e1ea4053963b10e207b411987cf00c21eec3d887b90cb61ed42a4811716fe2454488891311ce2234466882b1f664a741058601057e0b2c49282ad142a324c2e494cd0cde189c6568c9f02b6116c9f4818507a20da46fb878508d61ad425c492598d64d34636487198e20ab465045658ce656ca053c09f0f5257e483780a70aca4b14a7781df03ee0ec4b2483690f9e13d443885491243045c5bf891512262084415959d0376052a438cbf1055e2be23fcc15b106d159604f95f926d2159233ec513250d159604f87a92bf241bcb2481ed014e58cc2b2850d0cfa027c05387a92bf241bcb1984fb0f6a4b0c1d881cb03ee0da418d838506f20b9417196230d7a526c830872f022e2fd22b2c09f2c66029c3d495f92c9207b42b2867d92420cac3718ead29a2588a2b2c09f2c66029c3d495f90f6a04fc18d83b106d20e1416596230d7a526c3978c6b036b0abc58740a798e20abc58a409fad86029c04f80610cda28d451c93090cee32d43da9483036a332c5ca8cc109be534c654813303d6) (ReplayFast.packedGroup 6 0x1f2c041834f18050c1e3e5830717ed0ca6041809f00c21ed4a5683291336157a10fc03f043d266e3d887a90d760da48d789ef0cd2199c50e8c5d139a4d3450646bb866214043e584792c7e228c29c89190d761b3c395c6552b491aee3348667143a31745bf89cc8abf0cc43da87cb0106300c660934d2d7a3264095855e865314043e587b10f6a32a450a8bf718ba1b3c16786b308d632845bf8915253a23bc9428ca282af0da44cd40a78f46020c04f80610cb61ed40538cd9194e28b45188cdd0cd61f3419881eb18ba32cc2b981571286325c1b683a91136549c37186e119163324114c13f2d8d055e2b98693194e07ac19887cd071e337463b8a2b145e196c60083710752227c451889b1102254c9688ae9191604c437195252bb20ca4a9389230452055c3958d0d0d7608cc3884ae9818e1ec432d87b5059e5b1c18c812b03a20884194829302b609841b38c96867f0c6c18c813b048d029e28087cb0f46020c04f80610cb6399c333866b014e0ed419f894304ee2ba46488c7d1972144c22a911905024db2574c1ed15d21c5c75686e319020db463f4ae98f9615b457496990dc6328464a952727d9250e0b2837d0e650cfe28087cb03da0cfc9438ead0dc6320416cd62517e5029e04187a31cce1f2c0f6856d00c21ec432d87b51f0e539416c8331295a28546568ca1192631742a382cf12e24a7448880a719450b6604f80830f46399c33387b11f0e539413b86690a02018432d82d91e1212dc167929d0a1a44344a191829e1314040f68ba30e2f32841b68c9485b314043e5856d25ca0b3c94e850d1e1244348c18717195a32746678479068a0b6238bc7cb0ada5a646508c950e2e32ea8dcd6a319413e1e04187a31cce19ac28087cb03da15b404f80610f62196c3da8f87066252b46368a151942327c5fb839518ba031c5bf82cf2d8e244418c812b03a24b4411087fd0526056c13091b89f0f020c3d18e670a0207b40bc809f00c23e1c1b491af263a32b46038c9d269a331298ed28717471af42a38ba312e13e1e33486670a021ec43da92e5059e5b1c94e81d1039614348c98f8707154b9650e9699096d4a1e650962517f546be33387b1059643ce3998361203f05b413c4f87a96e0d9a733c50103da1ec43d48ca919c2330419896252d323ab46018369296a1b8ca728c8c9b3759bc6fb433f867e301a589ca09140e31723d1c7a92c7605e228dc1d701d512de51f8a410b9105e6041809f00c212dcb458a0f1426146c58e8b110cd605e4586933729c505e6335933702f11c5e397847905b31b843d14179961619ac58980c7066225f44c08c5d072a14043d487b50d2e0da40bc8af905b25854b6382cf0d9e4d2c09f8137090e57220bcc33102f204acb63451b813e12dc5078a132d16020c8ce866b2d22117428d83b50e2e538c1558c808a37027c509968b03da020c8ce866b2d221174b4289110f96196c28094a307fa03042b680610f621ed4a568d9b066231b450a839518ba5b1c09581d1027e1ff4651944b08d6146cb674d9b8f6a52b404f8a132d1607b4041919d0cd65a4422e9685122a220428087cb00c21ec46cd82ab0d2e2814b4b8c7d06d23174b6382cf0d9e04ac17c810f2ca1366e3da94ad03da5a1448a89530f62285462e96c7059e04fc651944b2b2e11acb6c4a13ad1a2b9a507d69f195505e628087cb03da15b4b4286972ca224440bc87fc93df1b3c4cd471783da5a1448a88210a0254a4634430799420c1c64042d98cce1ec40b28d9b06c6083413c82d90e2d267e5fb82ab17e1266e32a8784924b07241d94885940a0a9c4fa4831abd22802399c6670f620d8c1b2820f05a609e438bc02518b91a0632a8782896f1ea498a823301061ea496183b103be0da425b8cdf163e2e5c6618cdb180a19ac08b8cb708ba0de4aa144b78f520ec41b492c303be12dc5c98cbf1802045c1bc8385192e33740ad872f0f8256842a68830896f1ea41d883690466020c3e584b71336267c5c68b6f16fe0de41c28b8727be2e6225bc7a907620da41cf84b717f633e41bc8c0717ea1af4aa744b78f961ea41d883692586077c04184b7022e2dfc99d89150376592a2afc2cb063512de1b48cc1162a286c50f866b06f20e146578c95198a1174972423387962e5c1198cda87971c5cb668cbe869f33041838c8c867f3244662830782625af2132c9ef18e10466b438b7a8107027c04189250e65029e37095268107029c04193f70f52029c04189390106157c1838507013e2494053867b1702056419f8457023105660fe87a90ce6033c2cb80eb00ce0fac0ac4119813e249404188710abe13e48d78119060e141c733865b067e0994acf832327fe031c63643078f52029cb2f808284cb027c492833f10e2582408b81e1014e020c33d8b810f6a540418395bf03ae04fc13286811ccd046604f892510e2582408b80610cf655e408c90190cfe407a08cc0a7010607f404f867b124a2e0408c80cf00d22c5a08cc09f124a21c4b04811703c2029c2af808309f21ed413280b903ae032cadf833f0232399c28384d8867f544464f430786360afc165931d250d09960fe8b170086568a096c5072939046609993db2721020e04f892521e613fca29855f0f621ea404186d31f0d020ea2980a703ea4ed404f892521e607b4a2984610f9e162443891af27f2)) (q (ReplayFast.packedGroup 6 0xf4c4cd858890c328e451a87bb0f621ee43d487b5027e3ecc30088610cde5b1c2e448618f521eec3dc87b10f6a3ecc3008221253a04fc3e99501198213e40f58a39146a31e432d8cb52b7e19e406384551bee187c2de85890216244424592d1119a0a4ca18886112d648fa430c0850a2a07d4601934d260221844648406945717cc30b4a1d810633045ca80a7013e1ea458e919d258a53bc0fb8cd90762300c1b4899f8a92045c27a81e908c6160c84b891303765a824cdd4a127d1256e2319336929b5a4cb4e4943994631441528c7291cb031c22a93fe854f31a462382a7161903863d887a901c121fe63482a5188d1c5e38b85c92bce280238bca05054a27d20abc47f0d65038629c8680814f03840418b95014e027c030815714261c5ca038b6e8e2f506c5cb8b892a2a2e344d0899d18ba1ed438b8b850dc60c943fc93f717311fe60f2837112b6256415d40e1813e038463d808319be19ac65b80c700c228f451d8c5d072a029c3da8157141e5464a8a941b0ff2501c60247f9995607ac6618573022e1c5c1da8c8f110a04c4671814d0aae207466a815d0ff9038605380e1280e020c04f87a90e56467449c8b1c8f4716dc2de86788e570e0c97942298266140c3e6837127dd03860ab80a7013e01843d887b501c219ac114872b0662551ca568c6d142a2fdc64f8c5d072a031c0f085730d9e0b3cb63929d0d6604ac0e88ca308d63a949428c930ff223d2395c229014e055c9fb80e10cd6027c03089ef09f6250c08b87a310fe1f3447286cf0e5614e4418836906d6064c58782ab18d520c60f08831075123963348667013e0184b5588e50556280243fc1e118da327c6408395018e15cc098814d103a21fc3fe95d902aa056c15f8ea51925250e4cf8af88f47027c3da94ad13de13ec03087b10f52078408b87a30f9a239436796c7059e04ac09f81370d6626cc24388210aae2d2a472c6690cce027c03096ab18ba0aac50247a38f621ed450a8c5d0d9e5b1c167812b027e1acc0a68ca308d6266a25bd3f715f108a6053815701c2027c03087b10cb61ed411483312a8e31b45088a1517ee3284656839518ba045c2a686bd0f825b1c0e8813f19461b844a688e5194a11ac2aa853284531ec4030809f02ae029c07086670cd6196c3da8229133e2fdc5f88bf9139a27246038bfb15f20e3c3e681eb018e15cc62e84fb03fa5454a5b871717e604c43718a31057508a63d88061013e055c05380e10cce19a433581e1045212dc0fe85032a3214e4a5b87a306d20e2c50e8cad198a32443e683a9022e250a50ec1e11456045c6508c71195e2874642838f12b6031c2b982d30262228c1b38155038d28ae0f08a2b194232144ad8943826255aa25bc94313de13ec08b8a2a845319a433380a7013e01843da94ad15d207f428195192a2a14e4a5b8229096e1c5eb63813f0a1d08a633486670f6a08a408b8ca1143a0dc4b63812b2ced08a60f086690cce1ec43da8229143a1c5cb6382cf2c1908a63e081e10f6a08a238bcca10e2e32548d4895a95d31ed404f94ad03c201844a189ef0f8213ec08b82298d7a2214a148a15194608a462e4a3192ae25440e3887f2a4e0554aec8bf5057e0d9a3d1c6690cd6199c3d18117194228746628371032628c23d1c6690cce1e8c65684b71922064c0988c9d13664e2c9a247a383c219ac3d1819314561c5c5184a2b8f8207845154a3183c232846388caf190a32541c7895b018e15cc098815b1abd28be8dc8c4e94571af4442855f190127be6508c7105562c524a1d68f1641064e33387b105a643ca070c083013e32a48ce8c0301c2330458e84fb0326221608b81eb06e215344ad8831913e228c410882f264d05e603086670cd25aac04f888502f11e8e3348667143a1af43348667096e2c4c3e0855f82621b8c9b141798cd2199c04f80612d5620c462e4157a6d2029e041809f00c205e43d180a7172a2e4c5cb8b8304662e340ab89430abe2e624a1cb8903e61f2c2a389711226251cb4a8943170d055e5c6866b1716031c5c987cb133a268462e8b890f6a2dbc5bf8549122a23bc0ab8b990d9e27bcb1f8325170a0b3cb63929d2b9204ac5c7846b1a8d27be3678b6f0caa4e120abc7cb16fe244c4a3891125a215245c487b10cb61ed4b129695064a2e1c1698b8506320c6c11081d1052609841b340a78f4605e4041809f00c2029c66f8157180a336c1198cc30abe19ac65b8cab0fa607b451d8a3d18ba1ed467185470b0a2454477894319361cbc1b6949b2c7e1ad41da96c7059e04ac09f95c9199a11ac399c3d3097d055e655815719c628ec51e8c5d0cce336c661934d19360dfc1698733266655fc4f549218396135a0abccdb0a9632ac1b887d303da08cc4908cc2814f1e8c0bc8083013e0184053815719b2329c63b89ef0abe30024f7c66b1966031c0f58331071e28b45188c5d0d9e19ac6598573046632fc08b89ef191604c40a6881d10fe1ff4aec815502b60afc7528c9693df28b45188c5d0f6a0b3cb6395c9253a04ac2358cc9029a266e959928482af05e43d180a702ae157c1c48083013e28d451c8b810d77159ca24950c8abf02cc2b38655065354b421a43078ace1caa0abc0a70f46018419483b5060e157c3e587b10f52266c2e286cf02ae1aea4cdc6690cce287458981312d7a27344e48c5c8abf) (q (ReplayFast.packedGroup 6 0x4c441bf89e90f0d04d632a89430da604bc12e961725b601a403380cd2d5a195c984813502b20d3c4f587a30042025c4f4952d08593e1eb3584611f6927a63c0812905fd056603480cd2d5a1eec3d887b90f6a02ac074923f02b2538435947a38f621ed4984802b02b21acc080951c825f1e8c32a81f50712159ca8693b502c605840978bdf247d1e8e96d8655178227a43d18bdf2b8527a67c389eb069e19545e086270cae4fdc3d4963b0c761eec32d87b524a24efcadc81df12861b4c39284dd25ca083c17b836913d2269c54a88f1152527a632d808324da460c4f4932ea5cb1ea436987b50e4a19cc1a780690cae4fdc31385c90a164b943c082f705fe0b5409452e5879e10b420784430d5e48fa567c5c9090648fa4f4c9e90a7e2b3a7c3d2db0caa2f0405880ab0842189c3dd87a90f6a03a407385f3128619e43698725089a529cadc8c1f1f0d357e3e883ac814f357c19880a68d0f1f443435289a5124012952c1eb029534be697832317d14a1ea1592baa4e303fc094526d93ca2a0c56b836b230549461bf8c4124a2083c2b2424b88c2092a928c37f05a631028dcc1172b6d46be0f987d30b124af49d151a98fa21a0a8cec6d30e49460e3e88683221f25049d5510986d6326280fce090d65220e05588829f4752b49284d4ba95a04fc7d996c71f453106999901f26412dde53081eb03ca2dda60bcc4106da0dc460b4c419a960dac62051078d9e4c22449d3fd11265112698cbeb1a613726a6094c31b912d0657d8b40a1e706ec1a550df8d7a13cc2a39498a12f256438950958a0654a27c3cb1705f53c2602a8234966315349d74afd8f82140495248bd88ca1b8409988bc95f72bec57e836f166133be01e80fd02512bde6778af694a3264454982ab14a1351e3e68d4695f70db41b88afa9ccf07ac0f08afc9a1307cc2c44cef9a120adc6774da3992e00aa6b9d2710b0d345e085848a9a13342468b4b3f90fe136a38bc2cb0e2e0d8a597c371165b1b8c1928b4a9657015484a4b23807601b257bcb2b16462cb2062caf7018a0cc41958b2a95ef2cfc57b8323165d34261578ce69a0b07242cb4cef855633ba591c2ad164533fe3e5846327f607049824cfb83f249aa5b5c68d12852d9e5b38b6b056e33ea5b3ce6716cd2dae6b682ab1a092c9e5b58b271ae60aac6844b27964e33fa5b5cda316d533ee1578cfa9ccf2c941568b3a9b472c9c59f4d9b869e0c7a6bac7b10f6a5a926b8c88518592dc65ba832516e1357e05383251345351e3e08d709a770f141e0842e9a7346c4699d19b1a1b0fb48d24c9d88c2115c5e64c9b8a96517a64bc7bb0f72040c8874c8f83fa4ea2639c7d1075131bea0083f8989f00e401a903c983f083c083923e97bf16ec2e0867897b31f341d44bc187862f025eacc1f1a720dbc6b8430d82620c325e0c3c5025e2eb6067844c96971f34b234b13975a0c945e04ae99a66555a530c1f303ce07b45ba482daa0220b2518ca3109da140c27c8da294632f545ec84df17bd28be2ed91a6943b17ec1f249a99aea30841b78d3a929b2efc0f08c1e928717648d348f5a1be0a04883412f8b7204ba468c089010e077243fc05f07d121863188278904f1e0c17787888fff0b2c752871783a20c6a35dc0210251146e0fa89eb035110fe169967083270cac0c9434f8396146a114c33104510c1e19884fb11090a6632a829885b704ac18f42a78a7e05749364265878e542456a42638c6209da122c63128c506563ff894a83271f040f084fb022e1af42af417980e200ec07541598b8a170c16a82d3292e00aa09dc7b10f521e14214878682330df408c413587121aea08cc2d32c35029e4d4832b14c1027eb0e8c028107029c0418611013d03de22c81e907e9027e07b809f0f5204d408c80f7010619a43358667014e027c3d487b52c7628bcaff84f92a2a07f428393d7296e250c1f2813b02f20564b30832d190105660ac82a5193e32041e9822321c505e66258c45188e3fa419190e30502442209dc31d03ae04ecb5b4159826631b46378c6903d610fa08cc0f7013e1ea408c8135a6b258ec5c441198afa03dc04186690cce029c04f80610f521ed4b1d811902f204d4b30887f190104d604f80830cd209140308667023219ac4a68a2f09fe029c366813521ce056411182a5190105e619f81530d4e1c942858d9b1f650566636819518d104d60f68c4b188e58f40988369026a064c183960a826b312c5f787d32d79046638b94f481ef027c07b965926d22c2207bc09f023203dc132809f054e04c40f68b09010619ac3d484f512b6425c98a939a81ef027c04181790cd21ed4167833e8107020c5ca809f014e1ea450e8189170232a413180f7026a33640fe926b0a0e056209acc8d06461f4c1a793b9180503de64683230262330427c8cb501ee3364b2f850719961bb409a88f5104e24e44d98117180503de65a8c8d064604c407b8cc084c7020c50e81891952027c5c08a39146a029c03087bb0f521ed4a80886119b207f413186730cde033c2e480eb24d600ec43582da84c7020c04f8189170207f43da9501147228d40348a312492098a1fac3d3026613e49f488d1104222fc477814b07ea127425f4a31819202ac075486199822e5427c81eb147228d463c865b0afa1f4c4308ccb0a1617cc4cd8cb50cde5aec2e4499b88aa) (ReplayFast.packedGroup 6 0x529295fd389257d520e0f48150a8c71f3c0f884670b11517e19892baa8ab205476844d189a2018c1f554538dea1362a24c5b50b7a5122a25c127016a06baa24c48b00360fa2a1bc62b082950ae2ff87bca853576c3094431886253a4216541baa4200ac9a9805b0541500600a801d00dd21960f783aa85231984148886527ff1f2434453f98a8211b491853f58b861714a8e802aa7e70f141e085bf0b62196421553ed8d4a1212988d14b22d212bc8014fb5962a328415b8cc09f634c447da8fb0a7d3197c34351578b6e21fa804d15722a245fc2599008a7bf16ac2da8658a7b701bc02b805d08a14ed632f96aea75f150435e91c880bf0fac02f8854a1e70174037430f913e226c440888d21e60c3a9d6c7c908c227a29cdc73b16314e463d887a50d214e2e305860525914e1e303860d2591048e3ef926a823b048c001811ca68b17dc30b531d8be6558a621c3c326892eae19683211755305e1b68c4297ab305c5ea4e0b805e382a923c53b248d39e60d08e789a8f1f2c6a34e6783d2399a8d9c73b236547fe3ed94d0a0b71becb634fc18df653b27d9c32b2b2910fe3a0843e9bff19949f44d318ba257ba08cc74102312b3e3808fb2904f180cb3746af82721aba239c74328a90eee1dd84728feb11949b947ed82621fd23dcc05d2ce504be3da812f0f721fb430d866d0bfa4e1441385f30c3237fc1bf85dd159e4b6ca6a874b01b6537498e89611f811ee69fb87b8959f1b5c56748539a624d9a3dcc85321424c7409792db0be6209c3dd87b9069e27ac07595b9261621fc038931b20b60bec51595e50d624e1a429c82725b604bc85087b10f521e0ca418ac50396144c429866b0c164b349c593871c1247fa9c3c7b5270d4e2e33592cd21421ed401e95e505f61ac49c3c4db0a15214e28992db0be6185c2d7905b00e20174429505ba5b61ec43d490a10f0a0dfc2d78513158a17cc3da803d05f60b7c18e960510a53f060418fc1227e41e48988fb900724ef4ac1905aa63b1ec43d488270f0a0dfc3c19483025e2b14a6e87bb0f7200ec07480710ab64c729c2d235063a00ec1a74827825e1a34413536d8bc60f3a9acc7810ef60bfa9a5d0ef04a2428a9a2c5fb0b914cee9f99364a6631f2c2c24c8783da321a562c013003601c24dec01f00e1139e2738ac51379139e27389b709de2af2273c50109ce26c2993c3ed22b94c86b588b8ca63b05cc98553119f62129c254900ca60b32141118c70a5f32b0c568846d15694b9600a801d00e14b3602e95bea51325cc82c84a9091e4172936cc5f085949460a89387074917f602d85fca3771ec43da84db03a214ca8d4c3cd233b153c48488ac9fcb4bbc2fe4fbb9fca3eec7f54fe5893612cc7f25199806e00e47f14fa79f4e4a249985157a2ae40342568ffea2af12c42579154928325046af50d385964cca85ec5f30bbe185a429c7a90f621b4c3c187b50ab6214a5c8cb9109da13e465d4831822e20c2854cc4b16f60cc462c4941928246a2343c68727553c660f58f18a1431b4c289468792821a1a694c0851a51425e19e8bf4a0cf2874654501b99422fec1b58c949fc34054810849b20353f1617f927105ed17f62fe82469f834b342ea85d722a93ef67de84b3093a46ea7ded19f093e46627ddc49d21793ed68bd84b3200d3ec68aa914f09563ffa7d3d331093e12cc8a64f458d321b1a6d1d0a11fc2127c8544b1788da045c8294acf8da61862429d0970a15209e2f985d90c2d0916b598b90832b1b5c3678c5c825f04bc0ca87ed01064fdc1198827049a036c8b392db1f8645e484085d100624d948838e7b2202458c1068c5f078a09141bf8f44904f04bc0ca87ed01064fdc12687b10f5202cc05880e701d208cc58b9179200e214c3c1882722ee1b5c84083cf189e5ad48a78847095e22c44704853810608cc8bc874b084a107c8a791630c42214c96d908090a700dc2e796b5108e210c45892a3251e19048bd867b145d0a5614a88608fdb1ea43da919c8d83083c6d14195825e4fdc126874b0f621ea492880690a26142c38286d30c1e1844a4187850f060f3c2f992db04ba0dfc567827f0cee5ab406693f52c2e581c03b8021004a317c094930923fe1a4c3f68fb5010606547dd8fa71f623a1c4298851116224cc97586c126613ec68338d1721a53e9e1dc8faf1f4e3ef47e08fb1040200e431080f500aa17c497c4fbba0fa3eec8ab8d178c424ef23f6c08322be42147e290db22e6402c1dd82010062015474380f50fd92b3e2ad812f079e1ed4217834f178218bc963840f0886136c56785c51a2d06568a4915521a23a1c2e681950d81416e87b905b1f71425e26d8d17a65a345c84b5251825e4fdc3d887a9016602ac05880e701d2144c58b86d30c221e143c192db04ba0dfc84b93f5041e325c5e0923ea3ff156c84b86b1091544263588d16a20f01f4aaf509785ea1dfc17d505b8c4601f4a1b80a09f6b173c8ff4f458f621ea43c28dff220d2dde262850a929b2ddc4a648278f621ea44134d318f9e3d22530c7d11e8a4eb21dac3b52c4e2e5a4a6ca6112992fae3e6909707592d2e0f583310dc22d2a50ed109180527a67a4936692871ed42fd813d14391e8e0f981eb136d05665f58d3106622eaa09ad05b093640fa097c12f019a19543d887a900d24b6c12e89430da604d4012802927ea)))) (q (q (ReplayFast.packedGroup 6 0x772301c10f0a7213742b781bf037207143ca856d1b4a141c2b1856117ae36a46178dab0296207c412882b12ae0614301836f1a4a59f469f4de18c3a174c20f8e5f093611a445b88af251e0f340198de09cbf3c5c30e802d0ade15b471884b3251e22cc424890f1cbe369428383ed1ea617dc12f86189e2f39ec016861d1e463c5a78dcecf1d42492c09484db01fe17dc78d4f238a52148c1e285730ad615b420e85550ab6102c5508d7b1b3212cc24d86bd1f12375c7188d971d421d543918f232bb60b8c78dc6b30b913c5e29485231cf60f14016861d0ae615ac2b68417083a15542ad840b1baa3ce47a38aa11af6366424f87551d421af47118f1b1b2e0b8c39186b31deb576c2e44ecf802a009c09446bb80221aea750c5f50df2172273dc4110c3a15cc2b7856d081a363428385611af239ae6c886bd1b25398e02280b69cbb00f4a124e5792161542729c04724a538fe01683ce9c231f7c2c84e0d8c5617222eec5730ade02143128408805b177401646418c42100492c86409c03100470684d091b33e142628f9091af006c094402d805a18722efc5730ade38fa268c56f0ada235a234c56f0ae21a6423a402d8bb200b47a384d11e5e0fc479e85df107e211c421926311b24a8c2008f311c0237d423484650c8a1d4c70844698ae615b42344e018ae615b470084699bca11a2700c0df1d7d177e2ec8f470bbe393c70093651be938062ec8f470bbe393c6ea85b30b6216bc2e5856b0076243c7118e531e862b6c79c81011c124c7c0cb818d09922344a304adb8ade15c434c84971c022b6c23a4e53807606840948ac5049a0852700c56f0ada1d4c24b854e89a300b42ef8e4f09a23ce47008e23093e3a4c72e88e29c0300b42688e011e71384620f8f429c031a642ec8f470bbe393c6ea85b30b6215bc2b585712c42017401e8e111bea394c01580ed08fa237c46284011e62111470080fa9ca701740558b229c2300f434c856f0ae200c49b2883f108e236c403847d001603b46e7d29f014913462ec802d1e8e177c7278dd50b6616c42e585ab0ad6134402e8dcf1c4600f4080802b00ee38446fa803126ca39ec42388431e62201c951809701423a8423292a69c232344700c0e91645373e01685df1c9e243c2ef802d1c9e00d46e78f3d0956210c9518e012a721c2c77d4e01805a17647a385cb0b4e190c6f2c67f1d7d373e2d785ab1b9d00b62ef85b30b6216bc2e585ab0ad60fcc1f68e6b005a3d5c6ec8e632c42017401c88ab1f0213446f283cd251e12b471a932d1f2200f408085270056034c0ee819b1c11379602e85b30b6222a44599263109210047b3890f1c6a00f4080840f0055373e26283eb00364c7a455c56f0ae2373a016c5df0ade15c40168e53007222ac7a98dcf89361a6477a88e0915700e42d785cb115637e47288e7f1cf612b42598f4d1eb6373c71348ab8ade15b445588e1115222bc931890b08023d3420f8f5b11af1d4c2a748ab895a12cc7ad8e791c4d00b62ef85b30b6216ac2b596211ce2529c02e84c5005a375c72f88ab095a12cc7c28e3129f200f4307806d0a26033c2c68c8f11a24aa2455c0390b5639c4262805d11c222cc455884911ae37947008d31121e093498d8e309bcb00ec03685730ada036c234867f1d9d00b602e85b30b62172c2b7856b0ae2126c34c8475116e4eec45783cd251e4bac01680391c2237942d08e57011a1114036802b01d203ea735c5df0bb2172c2d5856f0ae23d747358f951ce200e42628f8909361a641e68ef5a6e211d2737c087011a2152200c5730ade18842004e3f80fe100a30ec61d1c7e54b47a5803707e60fb47cd8f610bee017473884c51f1a127474988b7115e0f342eb8e6f1dbf097cac44eb182fa1542749c56f0ae203d423b4e0da4c6241230ec61d00963d2a6eec1010055290e3f185908c3b3b7c30e8e0d01be57a473780390bae15cc2b683f307da3e6c7b094f90bee39c412684c5042e3e3442388071162236405083cd08d201fc24a867f1ed63e8420e8fa48c3b3b7c01e8ddd0ad60fcc1f68f9b1ec253e41e1805d2c4217dca538e7104ba01b40678acf1d26495c78b80e910d6187407d81dd1d6248fc60f828114860c0c77a55ff8d3e11f2af4c3ed1ec2097ca7c55e58d3e0b1aaecc7db0761572624a8e7e9bd3175c6f453978a960dc49cb42c584a20c0c1098ba7107e169c16255b787361bdc3de43118db61ed418882210541569628196688c07140c1a3406580ca180aad0c3890f15567e30586050b91565e3f1866b0b2e0734228406180c24912301c60307d14b8e971929aab2b1bf426c55838cda49bcaabd557053955ae2da85ad0c3154e62ea953884930064068824924dd1aa635686a90f79557e37c87bd0d5a136aaabc0d104f5553e35186a10f79550e39685410eb554a615881ef08b2038aa88c125024e4d4a9bac7dd0fd53c3606393749e173c3478581dca9eb176430952b3822e138c0a692b309814a1e3e881f308c24a1aa76c6f30de21722a68c4650fa2229c4099516a9870eb40e0889f1042520aa60c1ef0646516ca9454b78fc24c52a5ac3d109854e9e0f793a6a94b07bc06087d126e7197c22f93728fcf07f43f392c2a947075c22853a7a74e038aa50c2b71abd525e09986e10f9a0eb444f882111de254c4d99285093e1c429c4c13309de) (q (ReplayFast.packedGroup 6 0x1af45f38d031b8e22ec2328d6b2c762d92320c5730ade39aa301c5730ade469c5b5867b0cd6020c7638edb0b9a190435e87531b22155476b41838ad615849e494fd039a060c3018c2f10a9180e2b9856f1b222f2c3018d52977b155c68291b297570afc9034ba98896215426283e103a62bc429b48c19aea112a14cc2990b1616342b788c10aaa58eca6b8b4596a211946d34af18e7e1d0c2e448c18532141c2aa8c648533141c2b994fd18ca0a64ad88d7e8533137428394fd18ca15ccad8829887ef19ac42a40958baa125c3ab8f44812315cc2b883f7012a102c04888c11b1215b46c294fd1aa2137446cc603179123062b8856d0ae636147478b4508ca1abc6c34413866233ba1fbc09508160244016861d0ae615ac1fb88c10a0e060c6bf8d9d082612b42a68753079e30b47a395d727be53d2209c3f70ae6025420588c10a0e2a9c6bf8413082202441e2802d0c3a15ac6ed88d91f0a120434087e30c3648fc5a648c187ee02542058411012200b430e85730ad615b45508d970e4635ec4608ddb0d022b4e7c288d98936127c7a1804b1c711a061e28680918315cc2b6809508160fdc6cb8d7b0e462a8420883c5005a18742b584ad092e0f3c6ea8f390d0314ac23f8ef487ef0fdc382851287ef0254205841101220f1426e857329fa042414ccd4f0c062f1a084c56b005a1c140c194fd0c3a15cc35e81090c06356a0c1d3c90fb21cec0e78681285104262b9856b17a626ac9e487d90e763a840e787bd053250a204ac091078a1374016861d0ae615bc0dc85eb012a2eaca7e8c65021226d45e58be5177a103468986bd1d422f9c9fb8d4b15e22ea42328b2d17c60da432a878a821353f41e2802d0ae615bc0848ad31b2235a42068ea118ce344c1fb818318c10fdeacb91a71b8a114423280cf16c5060ea7e856f1ad215cc6c8802d0c3a06fc0dc81c50f2a0f441f088d90c260534a8c940d103e208c5b18c3b10562304a6083f701be12b40c14d138c3618642fb959698cf0cb41918c6718c3352c6964109878a00b42b9856f021234fc19583311aa63184689840d0e02352a677c79f037207143ca927691b312c424f88d91eb5319626e856f1b522f5c3018d5c9757025428948bb8f3e06e43ca8331055a1c544ac8d5e904b033c2284095812217ac1e2861d0ae615bc2b5856d0a0e2f845658d8d1b4a103439180951ace0e5c412866b0c22567c63286a90d564a7469583271e0e125c78848258ada15bc6df846529a62d8204ac61d005a02442f5856f0ada141c6d285731b1a103c2068acb17c21bd41e288bb16c2033c41280951e220cb41918dab18c90256016861d095a125c25883cf1e72388c2628101012a1142412c56f0ada141c2b98d8d15962a2c41284cd07c2370c2e4856f0ada2f8426e81c50f2a184482d8c6517564fbc3ab8f10917715b404885eb0ade141c06d84650d5e36fa412c7dd0caa4e2c3c146af8c2201ca2f5c4dd0c3a15cc2b7856b037207142b8856d1b0636c42f58db3281a565c33587e3186e0f442cb81cf17b6367c08b814b104623041fb849b095a3e1435484848bd715c42b7856d1b6253f46b184dd0bd636d45ed8603866234fa2f5c56f0ada15c46d88e8f08ca2d6a048c5730ade15c42b68091083e10742f58d831b62162c3018db308ca323c5ad46038ade15c42b992731b0517ae2b985710ada15542058d8482130ccc69f4091882e024420e8f47083e37d478b856f0ada180c084802d0ae615c428386130c3617ac2fb85f9049a3cbc73e805507be097c45d8e4f109234c2301c091082e107478b8e7b078a180c35780831d7d1abe2c594688c071374016861d0ae615bc2b68d8d0cd61abc30186050a25180e2b6856f1596180c2e446af8ae615bc2b68d8d1e8e07143ca8611299637046b392730fae370c3aa8be106624fba301cdd50ade15ac2b68c650c321c8c5f086ab1df64a741938d2a888f469c30985f708a104266f28dbe812b15bc2b691a71456141c6df8465247e2d82048cf171cf600b4301809103a6025420a81090a0e34942b7861d1e2e04242838e7b0c06024404a8563083a105426e802d098a0f842238bd71b5234fc309833129963572223c4b3093633bc71841099e2e39ec3018091012a10540e983c50d5e131408484510cd615bc2b68dbf159600b422346af9e2e39ec3018091012a10540e981d1078a00b430e86af08a2132c1f0856d0ade2b2c0ea856b1b4a2094259849b032238c2301cf17078a00b430e85730ade15ac2b681cb039a073c2c68acb1b1a180c357845109960f846d284b3093638c40cd88249b57352c6954d3f8f3e06e40e2879524f120962b492df0a251abe3da844309b5180e0168f170ae615bc2b6858d1b1a073426284510cd62b2c1e285650d5e36fcaef844788ca2d8491f8a2a81233c5c73d861d0ae615bc2b5856d0c06132422384151b1a35e400880910ac612cc7048dcd03b9111e30184c5088e076c3dd8450888f3c5c30184c9098a0f1430e856f0ad615b40ee95b90122111c06b882515963694259856b07da389c0809460904b15ac2c586a90916004c03646039bc23c5c73d83c5005a18742b9856f0ad615b4301849b1bae34fc5658d8d1d42103c41284db007a492a69fc3c50a0e158c35d8ecf082a3a8441284db03ae34962288c2f8cd6469a412c4cd088a) (ReplayFast.packedGroup 6 0x215426b840d081e105c3d78ea10bd6005478d492182461bd4490418395a602440b184d7039649ac3f1812309a62364016861d1542060a569c0910ae615bc3d387b524d6073456988551af12b4e04881630f4e49ac0e584d507861bf437a86f911b200b4569861c96670cc42818cee95a715bc0c18aad01612366048858f8fb215842c844138b3215cc2b7858f039607340fc84d928a61ed42288d791aa636445e58c27022e13ec209458f824649ac3d387a90fb21364a51818282c704244c88091005a15ac0b1965f2a2a07f43d687df29c256cc24541638212024430e856f02c616443ef87e30fb223620b1c1091322024401685730ade15ac2b1858f24d6073c0b18ad31796309c6bc84f9022e38d4581c03d1c112b4e3358ad282c7058c08480910ade15c458188c11b652c0e048856f0ae211945ad88c18dea541a0b1c1090122163c93581cf0ac22644016861d0ade15ac0c1816308ca2b4c33588c095a70f1c354845110aa121424583e1081a009c2e4458f821215844c8802d0c3a15ac3d487ad0fbe163c3f1818329c211442438aa187c2184a4c8c0910c3a15bc0e6812324d61f8c3ec8183019e23660b184651183369c6e286bd1b8d060e2b9856f0c8235e20b1cb5116c61af45b241098ada15bc66840b1881a1722048c5730ade15c42b680910212060c6d88d8d016213142258bad0cd62d842328dbe8163024408485730ade15b40c18d8d016221540678b6108ca058c6df45eb8bd63ce42598e308bd7126c46c41638d5e144a058c56d030604242b780910ae236c42b98d8d0a4e13342658acb159a02c4016861d0f621eec3358565089236fc359846516c22304adc8c970bd630e40b18b028bd715bc2b68109030615cc6c6866b1b7e11945b080b10c3a05d42f548c183ea17ae097856f0ada30e46e185690a9a2b4a293c44b089a1ed40eb84da8307060c0848091005a15c42b6852711820f1c4c88aa11b7a2b742f54aa183060244550855b0a612a860848b77118126462b8856d10aa112c0e984c5277e36f2460c52703060424048802d0ada180c46083c3132221545d481d315ba1cec29b499181221ec429b81830212149c30188c10cd60d94016856d132211942ad8b6915ba2cca4c8c091030619ac084852706ca15b42ad8dca91b3127c711460386ca15c42b6855b1b79149e084850b012223643b0802d021202c40c1860309ba15b446083c313222ea454189b70a4e15744f24991805a042405881830122180c29c88d90ec223041e184cb0f62387455085370cd613742b6846513222ccc54189e50a4e26da599c16b02de0f0c581d23f26892a8633587b1037215b456b8d49187e15945508be893231ec40dc856d13222c0c599856515e62a8635981171755236601680910212060c2b683c70a16131423f844b175a19ac2b2899108ca2b5a45dc44b175a19ac5ae84651b71180e1b28b770a63112c22687b128e90d9629785310f6252120c1c0b102120244016861d0ae615c42b68d8515422a8c0c18d990d7a365c37a83650c0614bc2988af103a217dc26d46038c3a00b42b8856d0ae604246c280b10306366435e8d9706ca2f3404884dd08fe0f3c2b9856d276234f45518aa10a4e30a49e287432b3e2d24059842c8a4f153430143658ae615b408485711b0a187405881831b321af46cb8bcd0dea2a8c550809109ba00b42b581bf0f2a14e445d852708fe149471f855d1852180c69e839911b236545a487232bb6230c2e495c3261218c4a69842f1a020d946aa809b06d20ab470b48d998ba3882301c1170c0522ee29c85730ada042405881831b322f3404884dd0aba30a408b87610c0634f23b0c17127cd180e0df81b9038a0dbc9e3818483070424048855b0e7614bc29a81d50ae215b42b98d8508fe131c39d8aa3154215ac28987230f06570c3de40b1821215cc2b68d7b0306180c0588109012200b42b68ab1156636bc5d4873b0aca11fc2ad852e8c0704242b7856d1b4902c6084856f0ada369408485730ada35ec01680910212060c2b680b108960f0c5588ba8816319ac3d887b5005a024408481830f361e542b68ab1156636b42b2846508fe2d4c6ba852f1c3a14dc35980cf07c614e461881c902de05c415f86c11a825334058836f111a257c1e787610c7610ba2f5c47f0ac9060e2b8856d1992042604885730ae204242f58603030656c46bb4603853215cc2b8858dab62362a0c1c1830fbe17aca648109012213742b985710c0607240e581cd0b1a07fc29a85310f5e1ec4244885506362f246128d511a3a0c8c44246038bd6060c3ef96c08bd704242c5c56f0ae2331a14cc7d91779060e084861d030615542b785711b6a15846cf86bd1b6d060e08485eb012256bca7e810909ba15cc2b88d8911b23542084c09109ba00b430e85730a0e0a640c186030b1653f445d864117c6571c309861b0b6a17d40848bd11b3a2d346ac938d1a961e9469193c5064635c25f1c61d0a0e0a6401684dd0122060c301858b117619042b9940d0fc6165c0e494930a6a14c43a184c5021230b46ce854d079e3d0c1f68f5a9177215422581cd07c2165c3f186128b17187401684dd0122141c14c81830ade162c2aa85630c82499c5f186bd11762f9c61e811719de0cc40d88d6a97c715bc66a46038c3a00b404885070c060a6245dc61d0ade))) (q (ReplayFast.packedGroup 6 0x2443d687a90f4e15bc2b8856d1b62104c26b81d10396075c09c8be110aa103c2b7856b0ada369427c8f81079e518479e849d1c69104e048802d0e3e144a1f1c02d0d4a02443d487a50816112c209885481230f8c048856d197d0f8e26a858b012200b42b7856b0c06036c1f185072b6215845a2861d072e11221f1d5b10b16180c93581cb01b60244016856f0ad62d14335856102c6176c1f186d88c0702442b786a32cbe180a351c0910ade56c45a8963b0c3b15bc2838da917ae137401686b50f3e06e40e2879509963572301d5b116a1162e26a85910a0e1374a7e8091005a1ad43cf856f037207143ca95b11aba2f5c2658da889ab02442b785712b62367a265c3311bcd12d619287f888871a8c35295ce816305c43a383628123024405885710ada3322058d5b101610f8639d85570f7a073c2cb418386e2060a058c58b012300b42b7856b012207340eb81db019e02c41f0844324d6141c2cb8b6308ca15846e284498cd6553c72a4443805a15bc2b5856d16c237042328dbf0cd6553c39083e38dea135c24580130cd618449ed43e1816202441f0802d0bb6076c2b5802d0ade15b40678b6108ca36fc335954f0e0a4e7436c43e187c202440e685970a7249ac26e870501ae033c0ed81d7005a1ad43cf87950e1a255c47483e307da56ec5918acf1bf23bfc76192c301be03121f1c5db0d6a15ac25a846b00da136c29380150f5e1a8437e848124e650a21f0c091039a49ac2cb870501ae033c0ed802d0ad6112422284cb2a9e1ef474687650db2179c591842e86cb0eb44ac870e816302c404881d3277e076c2b5802d2a9e3954058840b08960f841e1809103a64efc0ed856b005a553c06b80cf03ae1e6c0df81b90f2a15b437a88c30f7a1d0c26a836509ae1494591842c86cb0f841e195b108161ad426283650aba0f8c22140b18122075c01687b50892136439087b50122075c22484db005a1a940e993bf1ca9024604880b10a26180c04843e395ba26dc4f283e31505180e390802c8b1b34bc6b644cd8b66171436c40b1ab6202c20c1c54d03050f8e2a6836f030751f459840b1812202c40c18855089a19ac26683e289ab179c92980150b9113360168507145d0f8e337802d0ade15b456585db1885060e04880b107c6060c22883e1012202c41f183c5005a15ac22884cb099a13541cd87bd0c66176c7d1861889ab024422884cb09aa02c41f184dd005a15bc2b587950b1a1ef431983c50bb6184c63186d90b9227cc9bc93f7273629344da8a6915220aaca60458d839e165c2ed86131d1a49ca26ac0910162144c1f1c3c5005a15bc2b6850715960f8c22883e1081a110e36a85c887c72b2c1e286d50ac902c601686cd0161060e0c1802c816300b42b580b12a9e060e3358a2e81631a9435386930ade15c40268dd71ba203e423e88e31ba621f4aa94091805a15bc2b8856d012202c43da866f0cee0f8c34986a70d4a060c26b8443039649ac5f084f91ece3e0477780f908fa237c46285dd0bbe3aa4abf8e0487c71ed4a3f88d307c600b426a85db0ac902c6048802d0ad62154228816307c20f8c26a85db078a02c226ac56f0ada0054565965f00d912061e285e11c190246048924082c7553c35286a103b2135a048c47f005a058c35287b528fe19bc33980910b9111fe2ed802c82c71ed446c8182812315b4ad88a2c805b02440b1847f2c72058c23f8555005a02440b1847f0c061f8c3d2861d0ae6164c0e481fd0a6a12046be8465168500b6048816308fe13543d38603005a494c2aa800f0b26072c98b84d889ab11fc0b185730ae213542c687df2b6236222c6c09108fe58e40b144d588fe058c048861d0ae615c426a89910d7a16342c8926b0aae07349208d8a8b1b18744c886bd08fe058c2b985710fb216324c8c5730ae235dc301c47f2b62058a26ac47f02c602443d4963882d705ac01544818902129c25184911e86148c79c44819e7a126c2568f810a463e4223fc091005a11fc1e784ce88ff17dcb0384d502c6180c23f83c7012200b424084cf24a6102c00a85650895133e2678f3d07da3d5a267c3f107e63cba240c163081600b41e792670c060f8426a84cf02c60f1c048802d0ada12041f9899110aa07340678a510c262a8475f4a519baa15ac56982328903499c30183e307c21354267816309020f1c048802d0ad615b46ec899110aa073406780d3157a535c7698a5115e200ac946803b085d2b4e3ee86110f7a50045784abd8ada184c7698aa1a58a2d9a4c8c7a90cd61c948d3460382c6102c30188bb8bee39c2301c5710ada22ea26ac163081615c42b684d502c6024430e8603132214dc0e988550f6a1ea46d086bd0e4a36ea4c8c1630ae215b426a8abd157e00b43d88af10bee112a26ac1630122060c26a87b511b31ec4221950f09ad13560b184d503ae490226ac0910306058c26b87af2482104e0e984450a6d060e26a84d303ae1ed422841638c3a00b404881630306104a320c32b2b4917ae3d48724882715bc2b68da517c213e47c0849b093e3cf4a998e34830702442b781bf037207142b8859911b2060c6b18db7082636d409181f917b630dc6cf84f9022e0dc49e38b30882715c42b788d9030636dc30e86bd1b3d060e46c8163012200b430e818308260f0c490864107c2264430995130fc619ac0e581f90b22) (q (ReplayFast.packedGroup 6 0x8b411585ec8bdf0e741cc8e131eca01fc01986210b9e0ee40268203001a22cc465957b080e383c7bf8515086e512413b45ed8a720e641cd839d072e33946788ce70ac61cbc67681f329310eee1cc83970715020600282f11f3100162e783b9009a080c6ec8399071a0e74002849b1efe2ee4776869b0102398401c83bb1d4e384caa88f651c06188403f879f26ca4ef441f88470e9a1d44931891f100e383c2f885ef0bda028406088d4877702047308039000a126c7bf8bb91dda173c0268623253620fc930887307765644005859b04d10eee02681d903b6073c0ea83031e150206002849b1efe2ee477684b31c6612b47c786b50c7601340ec87b303b61eb40e781d505da1e1479280811c0655440d08ea7067a3c2c1818c0c810300142598e3309363dfc1768f250eaa2ee477685cf01023d947208ea71ce6216caa04081800a12cc719849b1efe0bb4792875517723bb434d85cf0772013410186211be61fec21b8080800b173c1dc8399073a00147538e131eca1884aa88e0300664bac03f88a9116622bc931881b1266101c70784370d8e38cc46d8621009a080c6ec838d0fe63bb45dc8f7f0d3203d41df8f450a320eec48f86c5023e1b849c487510bda23ca3f9c87304061a6c079891f0fd208b4ac846c79092013410193651cc20b9c776869b123e02062f896211ea9001600286230b9e3764026838d1c661b1c9758e7f010239845d28eec8d8f38cc31185cf07923764026838d06ee3bb4947808181e61a6c01b83b9040622a445988af10e6247c40d80811266564416485ed0fe6047c36286c702b60d140f09666800b39fc73085cf009a22b41e68ed1050200149308929175122b645692a31753188c92f82ed1e492e9631185cf07920ee4026820305ce2ee41bb8e331efe00cc03e92eb01ea1a6445487e924c2247c11595e296ef3f541f68fd096cf15e4a194b638b6e16bc30c4b5d819a4eca5adc6ab05bd1bae06695a30fc6546421486908d0f0adc22f86868dcf22342a5872f02b651141b795272a3e49ec95686e70dd62f0a5a3c69901ea55221a9c35305bd2d1687b9123067a44ba599cae917d92bfe01e8ddc95db0acc9434add872604c441b4ad383a20d8a55ec7c702ba151470b4aa783de0adc060937b2b592a8637d82cf063d2a663f083b095231f941d841b78e8206da147c65b01060a3a541c383261929a627f858894a30abc33087cf28c6119c7a44a4d8a4a12123cfc5d10f3d28be7de8fe08483088c12049d7829e26d60f5945a935703e4af249918f6a17f418e456b854a15aa4acc6090c1e1722480c42d286e10d2474c5bb0b66184a46cc32b1a221af468d48c3a21254ac17b487d876a4bfa3fcd19b236e127480e479f80623a023cdd1ed2452126c91047958b6a16b4309478f8ac657323aec6f706351c3e1668316866b1f1c3e08334844f089c3f446a38ba255c4698461d8e1e1eec3d686a30d223af477c861d07360ab438fcc8d06462e5230ec04d07320e6c1ce839718da320430e830304ee09d477285bd2ae91c3e75e954d0c3a1a8e1cd839d072e31b46348ef906462e0a340c7bb03b6215230ec04d05023a7a301c7dd0d210ed61cf83b48bcf1c849ca459383d607bc579456b8642088c86644cf915a4a8c95344cb88c232d2240c49b2bba4d6c7a2447f8baa54dc7a244438886404424d900e888712cc24e918e88233cdc10b43e18a96079ca4c4365a8c64af4a5041bf8a8651da0cac6f509a5060e3c8878f08da130428f88fd11d902460f3939e805b15bc0488573196211fc2aa94fd012215cc64f847f06ca133c2838555005a060c9e584431ca9060e23f8365099e141c2aa94fd012200b435a879f0f3615cc0df81b9038a1e540ca83e11afe30b40c18bd087c311fc2aa80910ae62fe423f83650a0e53f426e8091005a1ad43cf8573037207143ca83e109962f1a1f0c6b50f3e1e6c2b981bf037207143ca818317a60dc425a854d174a3ca414cc2e52539060e0c18480832b15ac23f87d906ca133c9e481c902de131c1f08299078a4fdc048802d0ae6164c2f3841113ae2bfc0ca84651855179e048802d0ae62a645a1819508ca35f22c9c091005a15cc4d58aed032a11945e74411899e00b436b811706ca11fc9e481c902de073c14c84110fb2141c04885730ad61a045998aa6899f0d94480802c890336046ce8d5b0662133a1b2c47f005a12041b285550c3a179c2c9859103921f7caaa860286cb00b423f80910f3615cc2b781bf03721e541b28d790b32354c35a85610ac6364c613818317950d962b980910ade11fc2cc8d53005a1ad43cd81b90f2a164cae6859103fa2f2c61387df0fc61f645a38d911b1e364c15b833106e20eb41b2875c8c3b1f642ab85908c0714cc3d2859082df155c03a416b82de05aa2c5c7210a25133e08b84fb26c512060489621099d11fe04885730ada32ca1f1c2ef05d20d8a084caf1090214d2048c47f012204241f187ad0f521e94016856b290e1dc493e86d889ab097430d43af83f60eba084c4d502110d9601686b50f3e06e43ca867f06c9135604887d90b161c141f184d50059162e2c580910f5a1ea43d2802d0ade15ac2b6927d1b81162e1f18091005a1f7c3ec84d588fe1b62224c75f28062f621f1c09107c61f8c3ef84138b5e56ca1f1c3e3005a1a942e285c30b5e) (ReplayFast.packedGroup 6 0x97403841478d4a148c2454121846e0a8208dc6e109d61c52052c64710b64c0204ac15b06de061a029c323288501462e8824f050219fc9c7404f8502578a002c04d03b2076c0e781d5009e3bb45dc8f7f000a3e3c0288f2500a638cc17382eb1cc23c2c7cc8251012a17544a588490429014e0288f25000a3e3c0278eed17723dfc3d987ad039e0754087817f093206ac0298e6105d23e643c38e3680a7013c7768bb91efe00147c7849900a23c940bf80f5009a07640ed81cf03aa00d40908817108a3c2c128951a80a307540278eed17721ecc00285331f1e073c3d685951efe01340ec81db07361edc1cb82e105ca0b8c7308f991c663c2c39285d5006a125c07a825108fe4a04941874b0a8a152c0298dc0800b013c7768bb91efe376402681d903b6073c0ea839b073a0e5c0528f990d32001479282e105c639847198f0b0baa00d424f80f504a2085c23f9281250621140a18147043224cc23d86c50e5a0574384870706560cc467382871da10016002861d084a001430e8e0300a202947cc804f1dda2ee47bf80050c3a1d542e68e0b1c660b9c73084171a2e3d92052c04f1dda001430e842505d2380c7308423082e3e4c0528f6480a3108c7c9404f800a187402681d90f66076c3d681cf03aa0e6c0278f2500a2398408d82f31f323c2c18181bf08465b4c7c941bf809a073c0ea81d903b60144730811b1e160c0c3db87ad05e61c947cc804f1e4a1ecc1cd83971f1e1e1c3ab8d351a360cc45d8411b809e3c9402682030f660e643d681cf03aa0e6c1ce8e3301e606fc7c781ab02fe08ac7538e132a9a55447b28f930f12380c1de807f0eb200bc08d8c131816089c400422b809a0e641ce822a837f001430e8425037d08ae768833d050230220dfce33009e3c94701817b039e07540d3804d03b2076c1cd8f0b06062fca08dc07f2aed01461cc839d00a23a9caa68e132aa23e4c7b28e03014b1e7c7b84051809e3c940268399073a0cf42cd8c6a809f073c0ea81d903b6013c78582f10f6e1eb4392839b072e21f2027c04f000a187402082bf000a1874a0482fa809f07640ed87ad039e07541cd87b7072e0142002c1d903b61eb40e781d507361edc1cb804f000a014617780a4800b06fc776811b1c66014404d80051f2655347538399039e075479281a702f6425a0dfc11b1c66014404d804f079207641cc81db0f5a073c0ea839b0f6e0e5c1748bb905c23e6482c8f0b0e4a3c940d38d4302f6551c5b8411b800a3e4c027954d1d4e0bb408d4051800a3e4caa68ea700a2046e79281d903b6073c0ea94551e1501461e483771dda013c02681d903b6073c0ea82ef05da3e647198f0b09663962027c3c9023608b402782f10349013e1168e610236013c7c78e4d05e238ca027ce61000a3e4c116954d1d4e175c01c929b108e22c4403883f24c6498403e811b009e3bb41dc804d04060bc471980f30fd20154028822b0c4a577498089551a5255ec2038e752a8a0d1414584590882233c0df422d823639840278eed0072175c0028f9307320e747928267045a4a6c423880705863a9c316827d00ee3b4405080df1ee10b0e94d883f10e6498403e833d04d6171c98085a71efe3d9416486a50a4603b424542679cc2013c7768f25000a3e4c01c804d03b2076c0e781d5073a380ca5d8ea7067a0b14785422d9f1e398408d80390bae1ecc0ea929b2b9239344238f7f1c66201ca9595f10a6a3904753422b883a3d92112c4ad2bb9013e027811b83b2076c3d681cf03aa0e6c3db8397014b3c2c392887c80a70cc446c404f97723dfc1e483770bae1ad41758e332ac212741728e2f1e4900160028f99009e3bb41748bb905d639847bf8e33093a39fa027c0051f32013c753805310be21e40528e6105de3c9419e804d03b2076c0e781d505e638cc78580f306060b0a052c05324c220fc7284053809e3a9c0028f9900a6398405282ef1e490296311804d067a166c1334053809e3a9c2e780392536210c951805301360f2410881a5000a3e6473982f11e4a0cf43ac85c726023e3c7bf8f650103148ca954053809e3a9c70180531cc201f401986230b9e0134a0e92612bc60a04144828b26ca4ef44238843100e4a8c05280a10c86078c3e187f480a7380c019804f1d4e00147cc805305de3c940bd82f31c65014e0269545100249842cd95e2809f00147cc85cf0732073c0ea839d1c263d940298f250236013caa88e030102069a08dc0332aa2380a027c0531e4a0e741cc8e131eca00147cc85cf009e5544701808181020bcc730408180fe18849b293bd107e211c9318807080e029428a836f2a56171c7bf404f80a63c941ce83991c263d9471980f32aa218842e783b9009a080c0ed8e0300fe05ec05288011012201c93187e91262211c203804f24d2513494d85150e963e3c730803f0ad2568c0364053873a0e6470980051f3218ec1e4955100a60eec3bf843280a700147cc839d0732384c7b2804d2aa2380c0408e3304560da46ec81d903b60e340e781d502ea06a43bf8f0b060617b418180f300fe00cc31085cf0772080c0528801100a20244399263123e1fa440b888912620b0c2038e0f0e621a740298051044a046c934815f0cca051c19a92f684570e741cc8e13010238cc07995511c060da40028f990c760f2402685f11eaa10cc3bf83bb0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ee01883ff9fa20f660d096da871b0f041e291e5076e16744a5838c846b14bc1e090a304020f1c8f883c523ca0f0c8ed83b7189e40f407a823523f20d5c1ec800d0b3a169c94d883f11b62f2c3f443d98b8614bc0428be7078208d48fc8e8d17860f1c8f8846d14490f5e97c846513190b2621c91ec801b080416483d707a600343f488e3107e0f62164c20108120b2446588c707b6212445b83d99bde11f21abc3c1078a479403f838c859300344658408846b02145f383c12146313c1e291e50b8616c42e886212536210c951823518221b6211ac3c1078a47941e391f1214602146278be7076e2f0c11a89690d3e461c17287f9184a471a11ac3c10786476c1ea83d90be22a7487780d9185502161e0847b23f620f415f90a30a5e170c11a85d123f202140df8e8d21de1c648cd831906062992042c3c10402007c00b8c4f207a021441f951b049a01c2042c3c7078247c407c869f078a47941e191db004a16fc1db887311b60b241df833b07b61fa4042827b222508d61e383c123e220f407c869f214608041e291e50786476c1db8235189e4a6c41f88db1c860efc1ec83db07fe247a11ac3c108f647ec1e191db233606fc85190ef26960d5c11a447b878e0f048f8883d21460f148f283c323b60edc2ea847b207a466c60c8215037e4d2a60cc3c7078247c441f887313560c0c0df90ee929708044a5483d87820edc1e191db078a47941e391f12146461c61691fb08f620f481e494b806201fca0f483d878e0f048f886990baa0b8c8cd883d0d8a252c4248c2f042920f61e087051832571a23dc6990baa080401a890f01ea20fc42488db077e11ec1ec83db107a0ffe1ff87e8985b0b941e091c72336007c00b8c3700d9306660c914e984b30948a7496984021744310896925352f2e1ed847c846b01542f8823506060bac8c3452f802e007c297806c8b2b175cac0452f87820f0c29790a3215a0fb485b452f985a0f041e283c7186247948f8851718720f141e38aaf1796524c46a852f157207243d28595178d30e61e383c123e2125c24c91fb207a0bc491e91c7186f453c60bc3af182d30c600b801f00e209341e183c70bae00e410b884711620f3424a920b07da4882617c255229d30b61e083c323ee483c1f69224985709749a84c27878a0f1c90c849d209d30661e08c19238d30961b483a11532285260cca91182f0e8450a4ad385960c6418b87af15a5304e2eb8216981b0f041e283c723ca126c90c4c098f5e1e943924bed8be23c225f3c3c1078e41648fd8be5a0c212749174be394ee37dc5644be189ba4a225e6c3c3078a23624c0c98105a22852375c66d0dd52f265e48bcd13d92b7609793a4930328544c08a83139928660f4958e941b0ad40609372930328545f0898103c603642e185b10b7e16e450c8a410ae60304995891b14124da4b64845d27fa24745068add134128361e283c702ba056c514876114192f868ff8a1497b729bc6fb8abe97a726146fb898c97a31f2c27e8580979b2b7c29f8ad497970f141e38e3a97932f242a2854b15992f264f3853d13c52f1e5e3854d0a962aca5e3c9dd0a8e279a5e1c6f528fd2ef616582f69763501c01283c1002e0f1405b842c975713f49d64ba98dea141ca3f4ba586de547a06cc67701b12dc61e993e309ca542a06cc3c3078a036422949a9803e005c036493783a2072c0d5493187860f14335845291e748b48fb849b24652366335844a91ab059ca4948cfa80e4fca3c6c0d90f1912062e984808fe729946fb8aaa82c3058409281aa8c4b42a4312435186a20bfa0bcc1790ff61fcc03292432cfa5232456ccdb10bf338cb128c0490b72fdc1588af8904f0174b5f480586da437a3fdd46f29220f9a3fad4912b7e0a823bac7750ed21ef23aec2cb0eb91fce0bc805d292256fc15080cd00e51e7e2aa848a82f305e4039475b8d2217dc99e4759a3da48a425990548797415c24e922284830db4a8f417982f2209c02e861b0bee58843a68619248a1efc3d387e30fae1f94b5f80cf01d607d49c296a712c218941e58cab171231b41208c8087970a9463d8bf118ee0f2cb1247518a96079c9e845ff8bfe1bd473843598c6a0d6413e47318a4a1d220bcd25d00ba0f0c398931b02f21f743a686910e42588406782c50c565afc9728edf2b3e03ac0e786ab05f505e602e9621019e2e040fd81788e631cc4a698b808e6301741e187dd0e9a1a442fb96211ce2033c162862b0e611d3633592cc8e631f74b5f92e5069e03acacf83f7039e1ab45b3470983fa048a376c6270c521ef2368c50102620caca7346cb81060cd2363d3090b9218b414f469da0aa037c7d546838a4615a2323c6270c5a4e92312cb7b18aa312c5f78c5918b61404b1245ef935217bc60c83711a9917be1b58c168bdb1bb4099962f27c1171e3ef8cfa827304e41fb459b8d4a122a275c6cb0da2172223fccab2c6a337a203d041094640fa1fbc6f509ad0ee631683b8877b0ef41fb906105da474a1fbc2f305de40b21ded0c121320bc47f343bb867a349c13543b9aa9609dc04782a0871b10a47e84335819a0a82162c0cf07ed0b0e32a8690850f18b4ad3422b88c24d9c48a88bf0455099e3ef85072cbd08b63e7846109fe4afa115c46107f1089e3ad89370d050866380943a8407148c88441db8c1653b20dfc03d00b6) (ReplayFast.packedGroup 6 0x4bc348424184824dac9a74009987a00245358029002e04a455d89dd0b8616c461e86d9147a0f041e38999088627441958a2e88872aec2e185b1187a1b644ee838d17ce09f61e183c71bee143a004c47b157628f452089e713ba20144c08025067616fc13e86bd0b8616c461e86d900520f0400b83c70012447c88a849d02523fe2004cabb147a29044f389dd0d7a2f1c39785c30b6230f436c833b071a00a41e0801707860f1c00481290a1a20f46fb833d05be110c8c4447b94821fcc46a892715662b342a0847a924f1fcc5108a3d1482170c2d88c3d0db20cec01480250b7e0f041e283c70d7a151c40291c918c2260416f827d2322448419e91d5033e10b243ac32b21491fce29c8a3d14821f043978391071a318443a87f3156629942b68927156a260454d8c3b149121d629c855d18b2318451e8a410f821cbc1c8838d07860f1c35e847b0ada20144c08a1503ee262436d86e310ea136c522815f0256268c0f6949b0b0a0da4488942d0ffa29cc05f83af17a1262640289810aba2b0c4c48a4f0cca198454f8bcd15a12b0e2b686bd0f821cbc1c8838d25152626402898107860f141e389890a4e0f7661b83dd148d26260af8805142a07dc29c872f179a26241b4942c93131f9435e87c1071a437c3af81f112ce246444c8581278210ecb1d8988900b1cbc0f98804924f0db4192963e88f7290451e86bd0e5e170c2d88c3d0db20f0c55b8acd0ade057c23d93c1124e2b645e68aa3158610f421d920895871f0439783911246257cb4a8ac2924f1af43e08ac688f72adc35e87c10e5e0e4447d889912be249cb4a875f08f628541b48a9115b12ad61c680d914fa2f34524898b156a518c330932898c30f0c1e38df718b30e34286800894d7158c53589a8989f07cc3e583312d71290661e8a4097a71f2c1c68bd30b012aee61e8a4114420dbc51e872f02ea170c2d88c3d0db20cec1c680290782005c1e386bd07c204a4819838b26d22aea320c7c90c81310e19881eb294120c63e6833110611fce51e83c3078e1fca61ecc31016f0f041e28561016e10b261dc6651246244422a85808fe71b8437187f297a31cd42b78391147a0f0c1e283c71316491c29d898d138a1b8c61c892312222f4422d8527131130e632f8661131203644c14c378cbe199452c487587860f1c37086e310e930c61c68513001130be21c8c26985b415c24d9038976354645d84c2b89360fb482b4c2787820f0c825849b206930961e183c5078e41348298439208902de012801727964fdc05b4c19825e0cd260bd5931a11304e0f69650982311542308aa487b70f0c1e283da981b4d7c99849af87860f1c37089ae97a72f4c2308ae293630f141e389232a4e1cb429749a38b8616c42df85b907860f1c37086e3136237dc4d14bdb83e2203a5d5c66117552f4e22a8bcd1551266e332899a97970cbcb124bc3a6fa545a563cab70fd20e3423d928a958750bc50a4abb8b8616c42df85b92d912ade1e183c70dc21b8c5ed4aab8ae215bc55d4a7d87860f145d64a6baa324fca533c7e30d21292e1b79342944b0f0c1e38a631bee2a724e2c3c3078e2f4a4dfc44d131126f61e183c7026604c45f149af8dc62f8a4b4c3c3078e29146fb8a4a9297199470f488f866233fa43acabb1bee29aa41ec38d07c252640f689988ff30e340044493892647ca343c65f0d0d11c6246903a88df1f4c3e38ade87b7033c229438d88e213742e185b10b7e16e41c68bc308de2aaa1c6c3db09ee0e3456347e9871e0e544c08a528b470f4c6ff452f959a1d8454244df8fa20ab4344447b8cbe198455180d914a511c627684df135d0e361c68471135d0e3626e8bc3071a11c627c84dd178613dc4df446f89f226c2204ce7710c90ffe56192e713190f7e2b1899887bb198455243db956e140c4d743d994fa1d8455d418583ca05740c243d58e5a1f1c3af43b7911e53321c6c503156d0d5e12e89c485930fb490842358bae0f72100c6f70631021618189ab10ea49545f64009837e097c004808523620f0c68641bf802e26f2042c0090a5e007c00b83c300da01c406d824d010a06fc85685d70072304c4238807116208047128fd484030f1c1e1920b00520f3424e83d9208d06fe00b801f00e209741268009004a16fc1f6916721e242dc02a85f10bae00e4208827f050209e488c4085803e005c03683c522c602141b48c16810b00241e290b3239a175c01c8255042e211c45883cd181a309c178921c801b15c42b7847c801314bc01483c1002e0f141e391e523e2428c0428235001211b40068fd1006201fc0df929b108e201c6e741bf8b860f042e885d523f247ec1758e8d230e06fc5e18719233643bc18c830314cd003611a852f00520f62004c2350a5e0f04851802908f60f04851800923f208d42978085076e0f0c8ed83c523ca0f1c8f882010c4200a4006807f07fd080631085d10016000c238929b12d220fc1ea92630811002629783c121460f1c8f883c523ca0f0c8ed838d08523f4401882010b3a168c2d3929b107e22d446d847d00120b241ef42018782428c2978085046a10a47e8803106ae08041e391f1078a47941e191db076e003407c8471230e0bac8fd85d5253620fc931891f07aa10221c6c52f046a0d5c1e090a3010a0f1c8f883c523ca0f0c8ed8029076e0f6c237838d001a)) (q (ReplayFast.packedGroup 6 0xa321eec0db135109f61be827c85770e3c0ae8dfa851b0024165875d03a200942df827d84f20d7a132c265014e0c8c5044265814e0c8c0f5832d04ca002400b82cb040208dc79d42658012099437b828d0ffe09f2146c0b9001200942df83c3078a02fc0608a470eba0b2c1ee427d84ca09f41468009057618444fb42bb817224c400480c70c2227ea146c2650172002401285bf07860f1415d8983132a30e43ae82cb051a0f760e8845307b71ec49ea42bb84ca0f1c1e28761078629f41ee828d148e293c4b48a591492115c1e9846d24090a363e38009037a0f1c1e28761018e2a7c5128aa50eba0b2c15681d104022a6c110854108da4dbc47f890310ce229414683ab04c20da41af427d8012009452d8997018e1d741658aa903a208041ed87b1052a0d9a132ca45017e031c4c28a7d14c5036637b831c816f1f142c240a7942a0de454c8009986202dc00480a713da036451082650b8616c436c80290782005c4e08129022e30b461240a787fe00245358ade80130ffc5108009078a0f1c05385410a5e029c29c8bb12b8d029e5108a3d0d7a029c13e8a2104ca170c2d886d9057600a41e08017078e48ac8f792230ac612740948c2a87b30f141e383d885770f0c904427d944228f435e87c107fe03642b98009071a0f141e38a850fd22adc3b08acd0e5a1d7c4b2895f12a626c415d866514a6260419889b8814f288451e86bd0f820ffc06c857304ca170c2d886d9071a0f0c1e287f904fa029c3f48ab714de26e419582bb12a2485c904843d1361029e3fc8369014e4bcc50a40a784fa0dc41cf8a3d014e288435e87c104ca170c2d886d9071a0f041e3922b23de488c1ef849d03d6157c2b189d087ff1fe42be851281b3288451e83ff08721af455480d915bd10e621c8bcd2b8d036606c838d14b629f45e6899714a22b8a21cc3ff144209940048a3d071a0f141e38aa914f62a8c3b085470b022a7c48a891111de254c47d8439144a1b8423684c103764dba21cc7c1071a1b8c38643ff87860f141e384390a4e0ffa21cca2104ca170c2d886d9001228f42dc83c5078e2aa453d86bd0ec2488c54f846d0c262a74a03899887ff28841328009147a00a400b83c5078e0ffc35e8a8d159227043b08a6b15aa04a458b89ec87ff288413285c30b621b6401483c1002e0f1c8f79223093a1254616922b0ac604a2132c26514410f5e1ca894a84cb170c2d886d904ca0f5c1ff843907da12740148017078604a4825443984ca0f0c1ff85c30b621b6428b43ff87ae0994014801707860f1c24d84b307da04a482243d78876233c21d83d70a32235441e85c30b621b6451e83c107860f141e384390fd22b34216842b0a824ebc9fc819f0c7648c455f83ff0a4e14c221cc43b07ae146446a883d0b8616c436c8a3d07860f1c2a39213246210e44c38531931a11b454f43d787820f1421680b307ad146621d8009147a1af42988a8c8877099451e85390ac610ec35e849b09662b7c4e089af071a0f0c1e381ed137a25c448a882111de0534260832b17c5145e1e38516887709941e185c30b621b641e3843b0a2f0fb4906443b8aba158c132883d0b8616c436c8a3d093a10ec4c7846d124d10ee2b1853907820f0c1e284391ebe412c0d081a3085e18ec51483ff887600b428c846d07fe26bc56f87cb26522f4a1ffc02d071a0f0c1e387c12a86259c4af891912461b8c55b845d08b64d3c4e28a1525ce0ffc6fb8a7284cb099428b855d0a2e099441e8a3d07820f0c1e389a30d7a2b542b18adf1312476421c8aa914fa2f344cb846715c5262635e8539093e11b44c48ac89347170c2d886d907820f1c8fa82650a2e0f141e191e1131e11b451e8563124f249c5e6898d9552289455188751359249e4938c111545249e1e183c5078e29f4293898d124e2afa4c7c3c3078a0f1c54f856314fa2f342938acd131e249e23392f88a2f099441e85c30b621b641e083c3078a0f1c46a89270a6247f48f091f50a2e2a7c4c3cbcd27e514c60b28a3d0d7a0df4a8683d7919e265c2318ade84cb20f42e185b10db228f41e083c3078a0f1c1eb8531124e261c35e89ed04ca150c8f991dd08da10e456485271551261e1e083c723fa47d428b89e30a9a0992493c5c30b621b640048a3d07822a3454086bd0a8247f2298c5c30b621b640048a3d07820f0c1e283c70ec214c45468a7b0d7a47821ebc83d0b8616c436c8a3d07820f0c1e383d723ea476435e8439155229f45e6899708ca2b8a1ebc5c30b621b6400483c107860f141e3892723c20f5c2b4876114f62a1453e8bcd130e119c54443d78782170c2d886d9124e0f141e191e1147a15544cc83d708da2a7c53e8bcd1346263a1ebc3c1078a0f0c8f08a9d14fa2f341eb49a388ca4be24ccc3c3078a0f1c25d8527144a2aa44ec81931359249e41e85c30b621b640048a3d0052005c1e183c5078e1af424f8a8d0ec22b542368ac90a4e2aa40948c2e907b170c2d886d9001228f401483c1002e0f141e3892723c647a435e8497093e2a3441e90370ec22b542368ac9025226261e183c71bee29dc1c6856315be27045e981ed137a0cac9b048758dc621d2493c3c3078a0f1c493849b07da4802493c5c30b621b641e183c507da480a41ec3c1078a0f1c8f3921b0936487a2c0c7cb0b011fce37183250e2111ee3d787868887) (q (ReplayFast.packedGroup 6 0xc2c999828b07fe29e2145d2f3050b0a14107820d06164ccc248820b0752282c4e48a2d02b6079c266856b219e0d141458289069a281c16d852f14210d362488289051615b41ca843b0fa60d32266c20f041a0c2c99983ff0a610b6e2b68491072a083c10587d32746228c44d81c705b6248a237c53f12790ea6248830b01060ea44be92ed14220ab451a87d705850ea6185849105560d368ff8a10850b0c2c8ff8a2d099a15b4107820d06164ccc2488395041628444e483ff03e61f4c0ad8e9b2192441474e90f901060a141568a350fae11bc0e3889111460d341d4872706061ef450386f70432139c2889110899b083c106830b2666282a1a1c491017e0eb44518395137604c40e3802d274d06162a18184861714c451f87c7068612441ca820f041626740f584cd040218445038a35064619841568d5f0b6225048668eb72246226c3a7830b124513361078209099a0bda2d8c4910416083447a912e8a6314c4508456b8922083c105820d220a449414090dc8abf00b478f45458f462a4c0f689a686af02cc4e44343868615144e485b30b76501c30b434386ae14c424895e7142228fc4f88a0b145a1f1c1b6856d03e64e8c451889b09220e54107820b041a433c87c912504460a2c1448343140e549c0e382db8db60b6a2a2ca3f0a620d5c0ba89d30922579c5088a0b03ca50640ad88a311362234a2289f10922579c10590cf09220e54107820b04460a245038219144626742b8949e86af0d5c4fe855f14ea12442988a97041615aa1abc20f041a0d7c0b2855f0a62124410583570a8a16c42dc856b13a916fe01995448b7314c41ab8371142116c652f8371139d15164fc837113850d5e248854506ae088c4f845458abe281a1abc20b041241a4107820d21920d7c0b283610e4e009419d85310922579c50889f1144e2724190854503ca2af41ab8f050062175497193068b03083c10582008abf083c105820d06c20d7c3d795d08a630ebc00a452f841e082c18c83170f4e149e0e583b28a3307dca20451782560c5a273c20f041608642e285b30b8216ec10084e689232804246c48d2d5a25f2246c0db002911be107820b02560c2418b8a06887b44a419e90fc88770d14184830b25ed10e621c8acb13ca150c55844398872278429d89da887314fc2a48aac814f07bc05343ff93920dac50543df8a0622f21eec1ef0d0d0f6e1b6886482e30e2c012c17100490f6600480cf073604fc380831b2b72307c04480ea878f1ebc3d38379124a0d8a00ec3d3119a23ac220879d2c9d005600a801d00d9061e0c394f6878717e412e9324878318d4abf43a78cda26421c6d05912e62f845f2406f808201ba1abc7c71e820e9a0dfc0090e821d14acf4173894e12448f940298946128424691f4804b083c106874706cd007e289949c802f1f447c1400982e600942e185b10b7e16e4b6489a900121f7c51089390052002400b8129135229f45d4801f07820f0c1e381bf13be27641e99017234612748ca41bf86ae007c1c68885022e26a49fb89a914fa00245d4801f07862aa456483d3202d029eada94a0804b00244d480a7004a28140df82ad07b100964d4857d004a06fc3e7801f071a170c2d885bf0b7226041ec8aed010627d419a8237141257dcb6543d9837e007c1c69286804b06fc2308465004a264a1ebc66511c90f163e98c16837f06fc51c861100110d5e0048a1529a626a2153c25d0c2d05ce2e185b10b7e16e4b65401f803e2682053d4d3142900961e183c508ae11845d68aa2803f26a400494d3142a0c8c00f87f907860f1cb31850a803f005c00f807113520024a698a150646029c30893f70b6216fc32c81fd00122ea43ef8575004a09ec00b801f00e2170c01483c10b2e34ec04d80e71272155409481730e920a9c0d281dd028251c45e095b6854f00243ef8575002e007c03882592c2e2f04adb8a08851b221c420427d8f621e1a0c3d24f114d029e0538323030e2822132c7df1271061e1ee80090dee0994053832d03d60c8c1c783c7078a1d841e1875d05961ffc09581d103ae08044fa8237030e0a34237835708a609f4153435780121d740e882cb004a16fc1ed42a7871a2a7c55182a713b10a361ab8a7d051a2a6a1abc0090eba075c1e183c5137d0a3600486f70fbe1d7409587ff078e0f143b083c31bee2aac1c78a7d153e2894554893913b24e0c0ae927e830f0f7416580090dee1ffc3ae80a7065a09944fa820107ae0f0c1e38df7030e0d5c00482cb040208dc146897886af00243ef893906ad061e09583c7078a1d8455581eb071e0f640ae87fd106620a447783df0a8a0dc40c38b3113150f7e1c68ac9157211b4399418783d60e3c095815d0ffa20a40eb8371030e026cad143d98052005c0ba8129078e0f143b0833b00120e341e183d9155e045c1e99047208a1c8461343d780120b2c10082370dee1ffc1e183c71bee07ac1e2876106760e3423783d7149e2b344cd83d887af002437b87ff08de0b2c100823704421d740e8812b078e0f143b083c31bee2aac0f5838f06760f7c55f8a5312ee2b7c332872d04fa279c5e4815d06e21ff441a883907ae257c47e88670dca1ba493d968325c109f601285bf04f90f7e00486f70ffe11bc3ae812b071e0e3415380090596080411b875d03a200942df827906be0df44e6428d86fa) (ReplayFast.packedGroup 6 0x279a513c1690055289695892bd28bd288e7899108878f0b2c1bc83c6944317649a24a158ad60a8a1dfc699077d282e5678488941306340ee4135826a282482e84ad2075282624a8497208104d609a906286f71cf41bd8786940b19ac42a92672c89280627d93e4868f14043e5834724ea1b42049c09303b927f6397836f07c115d6ad986d880c715d403145fb8aea17ea495c57512551bb62ba86ec8eeb15d43ba46498aea19224fdc57516b527e62ba955e93ef15d4a1448d18aea2342354c5750d5127d62ba954e93db15d4adb49e78aea576a4f2c5751d211aae2ba86aa93c715d4a7049418aea25024f0c575261518062ba8600924b15d449249df8aea49f24e8c575251927362ba929681f715d407d47bd8aea1ef20eec57503b915ee4be87248af315d410587630ede193c30085c88aeb27344e885750af215ecb1083ed07e6142c7ac49cda54227324eed46d251d27367ba89d107de27324edc05b04ba4f3a4e8d52d13a1276695a92aa93ab4d94018955c93a716dc2d7861693a315d42bc89d10a163cfa4e8c5750af209124e7c1ed0dc250124e6d25d1ea12716010827a93874a3c454887301e61a6cb0085d3251e381c457832b1d1126ae18189aa938302cc8d549bf8bf2185a3fbc69b0fed235e00788d688bf117c6bd49bd8a8e14ec66b49b996a2151c5b244f389e62dfa337c7b50f5219cc33789ad0e4926c63e293fa8a4f2ecc5b9836d16e90f1e1e3871706361e9429346538c9a194c2e445778aee04bc36987d50e761e0c3de89af8c9e195c4be445f88ba117c6d649ad8daa1b342e449a983d61f347e94961a9b225821dfc0f5093a0efa3fbc5d3095a1d4c3fb88e0934b1bd439249a3a0be48dc81f49a18f9e1a224cdc7df10aa112c0e6926b0a0e0faa4c9c55d02ce264a4ccc5d90cb1018e03195bc932f0de49734995812e18dc13c499383ea4cfa4c8c0d7005501be02e806e874b04c41d2498faa12107c3b0492b8b9224ac30946c783d24df49ff42a78bf20a9a2fdc5fb2855002600486c689d70024275498d801252520edc00903b5262e0048afe92b300244ac4109801204224c4c00915e1261e0048ea082d700240b549858012506a4c1c009288d2606004938692fb0024a764979801254424bbc00927d525ce004959e8d83002436048838012220a4b4c0091f45259e0048d4a905b002441649658012307a2b2c0090ac9257e00495c292bb0024a81494b80124c224a0c00928c124f600493549263002462e492780124742492c00925bd248600492d291eb002496448f180124922472c00924952356004923e8057002401545c980121722467c9eb013122f63a9864491231a6ca9c48878aaa2572297c1eb24a10b6e16d842e84831f1c12044a383ce14ba10cc1ef0431029e15b80a687b71f1c1ed4173894605ca26fc66109bd21a622f8aa690cf07b4534486586e22af208dc7c9023508b60f6822c82c715e40b1436583e60d92431c0391bd1210615b94a4907b0304a9448398bb64c721ebc4e507ad20d63e98d0890671ab45264353820e0d4a112c5d30449164e0f98592905307bca50470f826e1c3a3fcc50712411fb61bf90d28fd300b471647a3805a3cd23c9c02d1eed1e2e0168e848e9f00b47744735805a3c0a399c02d1d451c360168e5a8dcb00b46fe4687805a3de22e1c02d1ec516ee0168f6e8b7300b47be45b3805a3d3a2d8c02d1ee515ae004827f09224d4a1fac66507e9155e0f393388a6307c46b9452f8f8a326a103c2070fd9145e018910689cf078459844cd89ca266a21dc4ff11e10ffe32f961287531f04a9f43a5866259da1a6c20510c5039623180e48687078457e430f86564252185c6f12b310c26191952485b710d42ae841480eb01d400a80b3002a01d4185828b8ace27aca864285819e215210cc2ab075901d64e4807512fa0a149fb830a80eb0a14979820f041a0c2c9998a0b00ea2844145815d0ade124415581e3017e0e5410c87fd038e0b6c44d88691122281c43283a525321e4c18189628433083c1058309140e0864511813313390c26098899c80eb01d4142830b144e19541a242db89220aac05f8395041e082c3fe889b10ca1f341008a3a80eb124450882ab0516078c05f830b050a083c1069333072a082c1848219068601d45438ac102b615c416d87fd11360c3a16dc20f041608645608133137501d6107820b0432124415581e3017e0c2c1069333072a171401393ab11360b6c1a687fd02aa056c53f8557263e01d21a6c20f0416145a1a1c20f04160c242488a1105560a2c0f180bf072a15bc0ae8a352756228c28b81c6861f21943e6820115c10c262488a1105560a2c0f180bf041e08341859333072a082c1a683430ade05741d48a8714e22b8439a87cd064a1b8c43288a3061e071c18490ce875305742b784910556078c05f820f041a0c2c99983952756228c0e383a914ba04c44d243a989220aac33093ab11364b444b192f1111a1f442b780bf072a4a6421d8a0686870d345088343144e0a2c24882ab0cc20c2c14283450c760ea21a1c4910556078c185820f041a4ccc5438a7115c2056c3e6832506850d361a6863b09222844155828b146a19841d4c46527b90d36142830b069a15843c5434d8da60c2a1a2c7d928410b6e24882ab1d750a2e14582db06d6284216dc20f041a)))) (q (q (ReplayFast.packedGroup 6 0xe7c2788a49049a09243bc84f108f21c8438d860b043e032c9a494dd25ca180c21f8369183e0bfa21fceb50c161f741cf912f0a5e2bfc52685390cce19ac34689312a5a10ac21f841484931f741059265273219b49ba8647248a2f4c1244a49854a5a9c5f8962518ed275e126821b25f911e6126821b043e2922065c47906d207d412693b30166074c0658be2904f01d455182fe900b4ea44138a8a88f311e43bcc32d06422e1223cd40708f213c461b807503ea58fc29c81612766512c4ae4479a80e0df423c8309046658fc29c8c392dae2d749d980b303a620144eb8778900b0e7c12682a52d4e31ec638880518d50c265c98cdb19160c241108223269231da23cc4f1185e0a9423c8c379726322c66e81310f8e4fba23cc4792c7e227c41096d72b962d746344c2f89e230bc5c98be1191530be27887dd03ea07cc23c88a311362464968911716ba4f4c6179641197113c699084f109f22e4a5c7cb8f172530c661b832d189230f42768c30985730ac6614a0183c22802624cc4919b9275e08789d6987b2ff41b88cce98770494093802a98731f343e38ce298634aec44f88212a761f4c4eb8c3129cd30de5cc837116dd2e3e0f987d3171e2e0c2668b8a986304cc0bf8bfc985f31c465793051e1930b626e9515046530ae6558b97180a22146714c298f3e143a613d1cf23960fbc8e24c2589ba13fca8a8c54865f0cbc655832d172d0cbe1979618983f00f45628128982f312c5bd8323188d30461f983f12329180602686008a5f54ec2978b930262322a5f3ccdd1726336c65f830718012f966538cab171232b4b4c8ca097bb150466849cf97ba329c6518cab139e2e22297d53b0a5e2e4a551c12715452f8e98d81a697c304c42974a8f93c22a3a4c9c99307151b664fa86d88f3f007c3cf8df697a725f40df4bd1a2b2452c1f79166979b41fc86a8251226d2f261f983f122912f1e00f851097673cec5d945b78b5616dc36c4bc193c25afa5d9d4dd12ed2736106860b0c0a1c6c32489cd0c6a09da164c2c923be0fc48fc42c987e60b225bbcb7707e20fcc7e74ad195a20fc41f9909c976341dc84f47038bea1c0a5bcc52716f12eb6993914e975344c489b8b7f87da44ca57ec0e915f9110e3eb844296fb04f40eb885496e71bec18d4b65930a52aa5adc68d0d562d6a086c6ab02192d6e4fa82fa849309ecac185f904912d462aa93d8968710bc21a855526fd2cce2598e0696631c04a394b17801e4c5a589c5d915992bfe30281bf124a0e2a57ec0e701f62352578c5db0ece27da576c6ff20c52ba62ec94f527be1ddc3b589f695c70b2c1c545eb8f6a17aa570c98b034a278a56fc70110592b663a0874512b12af62fb9594939b0e643de89cd15792b563298abf16cd2b4685183ed21592b36376865895971d1cb3843678cae193c37d416982d2077408183669593103c42a499393261d22031c06307d51de60fa81a8896b1b8c25a476d8eda1de24c2c01913092b1e3ea89ec8a5b175c2964ac3895e04d2560c1350966472255fc629157b1d042e44985801e261237ecb670dfa172255dc2f1203d19c668a86711add26e64dc853b0a7a2d6255cc1ed15d52ade3a285c888b72d0c22d8b5282af26240ab4ab58a464dfa3bcc7790f792acea5f937e8d071a0c217410d8d520432558c4b3096247da37fc4a9095612948fe46fb8dfe1bec2e446338c661ef2557cc8710cd2ab64d682fa87730ee414e4aab8c5a1722554c5af289e10b41bf8c5e954f1dac3bb87bc954b26043c4467186562efa08cc6711296046413d4aa3824a257254fc5e5289d261600d89848357074c0e681aa953b17641534a9b839a05824c7c08b0c6e317c4c7841485fb27d435582fc952f00f417f4a8f82820772537c97d124924be3b789f48c8707ec075457f95220ec43f086128a5b12bcac044cfa52252e225ec0ff0055022604181d3039203ac044866b2a5a10acae296210a5a46eca8c866d25b6523c33d84bd0a16133a25ec57f21fa440c87f84bd21f515fe2bf915122fa45c424786428aff24bc250864322d6457c8b984bd8afe12f466446438c46190a497d14b229215fc66484bd2299190e2e78643125e22c45ce83f320fd133e8b79101210245dc8bc914f092a175c26790c292cb019c17d820f12ca1b0446a81032a3a07744ac87b30c71256e4ad8a6e94fb29f44234a8d91ca136a544c12f1249026604c802a950f181c3294a85a9a6536430d4a7388c229ca53ac01511e20c7453a8a818f4e1ed43484a7f80362c8a53ec02f1032201cb014a3b829228ea53aca7500b201b253dca8f042529e65748b13166529de156918294eb036418e85f50c2529ce22a8d2092b7256c22c8cb294df4cdc58d4a6b81061a42534d08d21c6093c8994a6581060a8453391aa94c71754af64a5d815623520c5c18b0b3a297252fc5d5031522f695a88bc8317037c018818b14b1297606f807f2ada296252dc2fb041e259446a810303b929660188e2494a71edc3d68724949f1bd409e4a4d825e0e2a301d4b904f221842da86030c2d292689d9091049e43a2523d08f226e093c8734a4584a609548354a4188ae30a251fc6330829029631180a487af333c65c8c7d19ba0f5c6484a3d8742346a51dc30316f914d64c48534837f0e640df87bc947313b45fe49d580fe2752514c3970fca) (q (ReplayFast.packedGroup 6 0xdb460e45778ce2182c2ec93452a5a01cc97294dd1456185cac688250de64f7c3ba8577120116be2d786588f3f1594228475b92960a8237fc05508211bf60198fae8dd7262c35946718c16186a329cf3b2469191e37d82ce8c4b446428b8fd68c17007c03941bf8fba06fa2bcc6570af1181619889a881ef199407b46038192233a004c48d0011128e0f584a28933078424c460189562ac228dc51b150d17f63e687f28bdb54844c645858e02259a15dc48d124d09263a08248843f0aec10f452f83ce4b021bdc7db06f513ce3e584f286af0d5c00a451b803e0052270c2210c0110260f18408844f1f0c11344cd893e2d1a251c4e1292d126609992b288f313ec41842b185620f12224c4a10891101e23c86ff080d11e68fb91fb096240f21d3c3a723f111be868825120f511262538aec874f428c87791ed00a2444a0c3c463030d0e8e2ca91ec86a70bec1a982fe868f2ec485b433f863652b4478420b96e6082c18b431f89322b0c8fa4309a26239fc83c43078f821122167d4ad12ed0b1635484d682b305643384107820e077215dc04d04a2094c72242a59822465c1f791a0843f087c0264257ac7e14e428d424985a60d82123cbbf09da3592111c8e509ad032e03488d511ca278c26d40c7a3922b049a0813480c319443eb893d11ea2d9a00fc2a529b2018400f86eb26922d7406380cb046e1892065c0c7003e2d749a482210dd6536443e8c2d063e088c1d3896d0611031e00f934926ea18440658248803f53640638c2d003e54540fe87e3280e143c9e99621074621f46158247171232b45fb8ca103263202123c01f0fc6031c61694d9280e545428781fd27a658841d1887d1856091c4d48c9117e60c1c642424797322e145b784b51719007e0638c2d29b20b1443e8347059e091c059894d003e095c6558c6d193e328c6a384cc84af30e412b82ba803f0b6400f42bb8a220aec8b342d980ca17dc56783e484af115412b8331196d091e1a789db063a0c5c3d387b50bea2a041079245048d0b3e19f8a8a858b031c1628c2d2c4254b42898d38858b031c61694d9058a4ee498783fd063e0b3c6538cab195a2fdc65283430e5a514423742cf95160cfc06394d9277230b418f88ad059e0b6411143a387361f8c5678701253a37dc10585f927ae4424358860d131224c43de43479726336c1988ca6867f276c56788ba859f26a41a342bb971e0e8c1988c7b19b632dc2668ccc818f1f7406386110bf2499430586f701960cfc1058691059e24c2063d4d900c2031c308860b18962dec15d89f10fba1a440418931226e0c8c62382cf04010aee308806116f611e462294d91896031c3ee868d0196311c1918f01226e46c487389cd2429031e3ee94d900c200b425192730c221a446258b7b18b63114626808303d611540638c552a32545428394070aaa31445f78c5302660aea251c0610c22316c25180cb188d128e308806116f611e4a6c8c4b03d60c8c2518c552a2a07f4283880518a23fa42f644a3a9b2018462584552c4a31349dc8bee88f3018461244438dfa1ef21d3c85f19550c7e18f8b92865f0dbc251431f97122e64b128b6e8613320416cc2d91921088e6538cdb1916088c1d24257971611545c9424f8fae1e22123c39b0d1e193432986fb0d560c7a111cc49194d087e75a824f1c9102be5e88bc9175902265238a45179901861528247031209349728ac529ba091c3a6866d0bfa087c03080892a325454111803b11e202ba111c0892a2a54641268ac500c2087c123866d0bfa1d341a780af954230a2044c21f065e091c336824d29ba4b9456280610bfa1d346168083073602bc01d80e901ce23c45e08aa10d1a4ecc04485390f3e088c61889ce815f091c1268061069e0e9a054c0a9015e00aa123c24713b61bac02d8221049a087ca96806116ba0c244a78691065e25343df8c2d25fa5afc21a853904362f1c0bc825710b2215c48c88a10b0a0eb46534309848e17e4126821f2679091e030824d25ca0c24540824700762eca123c3091502091c030443fa29e39fc840430980c2093410f92e52ad6176437d94dd061200ec4bb430980c20934972821f2ad61bec123c34f0639088e5f2963f17cd087e126806101961f7434887eb25ca17f403086f7063a220c1a740cb8fba1bdc1cd86ed0d1a181430594dd25ca25cc5e986ab2a9659749cc82472d7e366a030c24d019610fc4b0847901062d8cab584432a321bac3f18a6700c21d6c2119265267a087c2fa8223072e28a43ba8555132e1d22111cc8118da088c523830914d1110e21f80cb29b2110a23cd4d9049a10fc4b080cb088607f423c4443971232046558347868e329a21fc7dd2c760934305821f04924d240658b8918da32041938223219a291c0bc8a692a5a0c261f690e08197032c152c6550885032e126839f087e032c18495150dd6137429782a52d4e31ec5f88c6903ca2cba297c24d061207f43bc8479900a44dca96962116fe44c2184c43f01961de418484790c0614bc9a4851313ad14be152839f049a14ba301c479087e1de4289913a8a5f5a9c63d8bcb17e111e621f8232861310fc0658c49061110fe0658779073e09341249349087e54540fe84dd0a0e20143058605043e0f945238a6907da11e415296a717e22e0c4428c7088f30f3c898443f849a09249a480cb0ef2) (ReplayFast.packedGroup 6 0x37c28b427d8dda09f20a9c87b047e054a2fdd171093645fa293c5270bf613d45ea4099835e48e409280988233083408c444989ba1122238c4dd08e11d6e246875a94f72a1429c8a7a89470cc42514aaf815a52f2356c6290d590a5e3188296897b083c25e4aab841a2aaa552c015003e2b5a54ac015003e2a52538c015003e29c24ddc015003e26ea51ac015003e28d2373c7c50dcd2a8e0138ae095431dcc5784a8b89fe2aba08cc11910c11b1e23286c682131784084434795a20d1a543c32317c12a161e48ac094f70f24561445f85a609ba1afc35f0745116e5aa845f08b529a649986c294cf32b48448ce0949b31f459082af19c1053e199814e94930774abc445f88ce117a523c03114f529169ef85af00112906b1581d7298928fe0bf914694572fc41578c02890312048b2436597ee3004601836515f128a63168c4128150f761ee8b1486bb0d743de43dd995e3284660901b07b9289e041829d2355288e58d8cd9056e329a14bc2972c89285e11b8ace887b10f48a349fb806655924fbd3570d8526e66078c33064a30722f7c5ef08ca2d0457d8b3506d62c1a085c6b10216034c2b288548ed33f8c85a849f2175125e4dc8768833345b48b4849722c9063e0cc818f13c11bfe01886fe93e31b8c0988de693bb420c2ca91508a6f452c2ca907e82d705ac29b43a3874642da4edc02b01a62b224ebc7a713ae515a4eac4ad0b2913863ef933480cb4ddc03242dd85760b7414d406589c201942d5967e9323145c7e8456b8ec61dbc4fb429b8ad60a6a3b4cb5316d215045b047118f961c42398d14d22aa125c8a846798886143a0c8c19111ad13869bb80650576455c14d447b8ad60a7a13ec4e10f79034e069899083bb1ea413e419b8f4e11ea0c8c19b03220772270c4e10cf11ab63b486ad0e610dc659c8b5906e22c0247ac61d1ef6126c7b6461593ce18521afd225245212b48f6417391ea1e1a014c17300520d7c25689d486bf00a41af91fa91e71e9c4eb42499e264424124417391e605cc8fe848f2461275e3d787b50885275624b91f0938b288c43d435d8c6a0d744e289fa8a6f262429b447388e6548c2e4478591ea1e124d1c7d71345274e5cd8c6c939f1524a9d4093811e024a4e6c0132c211d8656589950ec1270e4bb8bf6935307bc59649a3803e00545524997959e143a379c981256d0fae37983ea931b2e6450b8cac930707c4407886692ef2dbc1918bf292e72b9cab38b1088bb300457c845d17f1259e062846302b113965888b1f06622b9a123c24709fe13945dd42c5957a17244c382c4890b1aa424248bd93ea39521f3c5d1117a085a02fc05f07cd149e2938b79178a0dac5da428d86720a3410b493d841a24f24b0d4170a5d253e317842e926324c480a84ab233d25164f385c887d71bd41f546fb8df60c6249ec927135924c625384a92041249e318863513bd1b2607d96da8d871b242cf86c286c707ac6af43618aca112a137c36106c609bc51344938cc233da238d237092612942384493a46e124c4d144498892101a32cc435085e14a451f45af8b7a16ba2fdc5fb0cb235841b78d3686a70d4c1f5490185b61a0a402c7c527e117ee32c837106d635122bbcfbb1b450d4e97d85fa80e301cc00f880506a60e5c2bb8070900b0d4c03896bf00ba3b2c76083ed2a5a18721a9c07100e60d4c07496bf13c2063460f467199b2115465a4353aa5a0d4a2bbc5772d7d0d4e338807100e603a4962867100e201cc07496bf13c2016400f803b1e7620144e992d90e4203641a9480580e201cc00f96bf0aee2012365c075033e3b3a18fc01f0d962e02167c39b020652a209ac2cf0f4e0ec2083c3770207040c08340c7818e04d4258831e90df1cf44f342b990de0ae2319c5551d1d18be317863291cb033c32147f7993a2f3c22a8be8890f148c24347bfa11e465c8da9629203115de0418985170111be04187748487514c122409993060262038c07100e611bca698fb680e354b403840a380661fda038c60b0aee01c4472867108de1c6c391808300e605e4a6e824280e354b4a6e80730ce211bc2bb860b014600fc038805d0e46239438d90bd0485194e70c8eb30966270a121d58d086a10bc41287bd0a521052051c67108de1c6c39080a3064e01cc1a794dd0c16090c32980d9025e003c01e8fe503ea2282184d37718be1e32051c577014600fc038805d1751028e8988fb9006644fc2e7807301b62b141849079253627544239135100e028c0ba8c1f1ff61efc259817d2282051c89e4327864e305a37ec0390df911bea96846e91e3105c8bb48e58b6a16b430b446f88de182c515861b0daa17aa237c46f150a01ca237c60b00e653741a7846f1702090c1e1833488df11bc467cedf100b0174057446f915a182c30d8073069e036ca6e824307860cd4057805d268a588403886d5019e516401e8fb1100a11bc60b42438c3603643ae89db04864e949c98616915b44ec3bcd13107e644da193c77919020c9c5c448a185fe2b8c17d43598f7a0cd41ac488392ba190a42fc7b10d661592341c683086921662178ab50869215e5a8843486bf1254917424984923f641af4803aa5e02844018944906350445208c3e900b39fc7d7908720e23f6c01989dd1ce91fce9388aba8fbb3fb4868849d21ad1efe8988ffb093a44e232ccc15186a))) (q (ReplayFast.packedGroup 6 0x3a4073809b034a296a111c4b30b2907ee37a8a8c820f01d417f82f701fe2352012c0710326183c033825f00d2033c0fd809b01d2041c3908719004a00840138aa3044622ec01380cf0d9a1e7a012c1fb00e229740c981070e4207ec038860f29a61824065825f049a17042e2807505e21b4c059838b004a4ae421c82cf2d920d5c8dc96ca820f01c40c9860903f6041c142825f00d24ee4b3a42cf8922213c4ee428581d2026c107837711aa39bc43585ea820f07ec074809b019e041c038825f019e019c0fd80e90042026c551819300d2183c01382cf104a17fc142819300e2019c06780e90042009c12f809b15460f043d986b307690f060388021004e2bf417d42cf8f6a1b0442f41fb80e2064c30780cb2b1a07ec16783c10bd6009c2b287b50a16120c16a885e878301c40c9958d019e03ac0fa81fb059e009c30794d30c12097c41288bb0bfe24941e0848302721c8c32486ab0e820e2c17b43d7860621321e0c285076b10344ac42cf804e1c8438c871d059e0a144fa862f12b10b3e013866e83f7064c038825d069e0364a6980cb00ce01a40fd802b145a281c4ce8a35142204c4191893484c7093413142b985720b3c55284ff13750b3e03a83690922198453b42b9952613fc4d3426380ea0da410680db0c4a098c15c82cf136e11844dd42cf86462a1454342b99526118454a426394da118453841fb819e03ac0fa89eb00e2064c307806704be01a4011840f276e276c217866f0e42098c7e2419380e2019c034801f082623a4a968193004202ac0fd89db081e257c21741fb8326032405580eb03ea01c4034801f11d20084441952d0196097412f96210252007c2098513046603ac0fa801f0c620ae48b39055034321c459a811712e9064ea9680cb0a261b2c00f88e900e201a4033802b0826032c12e825f049a0b3c4f581a1032603343fa82b88327007c3ca80db04f20f041eb870f10fa535406d827907820d3c43e83b50b96190c0fd92c311ca21fc3d382db0d06136c0c943d781b6007c3ca827907820d3c47485ab0bee17cc55e8647104a21f41da85cb05b653540c9c3d7003e036c312843f167637244188461032632320d0c005003e23a43ca85d929ea2dac57489990c8e17d419a83af0eea21f4a8681a0859f1b2c002801f11d201c403480670056097412f80e701d22bf4167801f0dfa176c30985f71a7221f4a6a85748dfb001459646cb819608ca318c01f0fee37247c383311a65189631290b68b97595c5c9443f887e1ddc2e585951321172e856816920d90f068df909123363f3488685cf03650ae6126827f066a1d6c04185cb229e4364840915d0dfa377a0d0d1bd232644ec7e6818112e905a62f88055057103ee00f816906462e545c180fb171505a66468c8318d203ee26f92cb2861032e0658c8f2b465634a9680c901f61c243ef871b02d2253c42b4169803e1f7cac687090e364fdc58940fb8196007c3ca952d2b460324647801f27ee266442b40cb815601c412f801f0196235410788e90e121c8436582fa819705a41e080cb03421c24390871b0ac601c412f80e700ce07f404d842515464fdc9b48069083e259407d80ff0f661acc58341a180e2097c073806703fa026c0b4842515464fdc12e82cf004e032cb0b936900d2007c209887d034215542ba8631145e2c1c07d463190e221920d0c0e7013607f43c781a10a1e06944904169a7ee07f403880e701964da412f85970f4a1eb40b480fb02060bd4059838a8aeb176c2ba43c1803e4fdc4cc84291d1e1e52065c1fd00e20974106895d1686039c0108067003e0f041ce83350fea040c4f187b50f521ec431880cb2cbe20e435989590a1d0f065a18071041a2574010801f2afe2184aa883c10f2a19243844b4380e208344ae8b4303fa4bbc01094b89687323ca968b4292bb01a44ae88d50116568a505c5d914de53d2502c04d1e2a378c77949d78c2228c23dcc06d0f7228c428780048eef444c2ca907484c72814131954d140a08343bb8aa7141618b410694b92c8a00644eb845294171fec3c642638cee0dfc1314a058c5a2814a27486f8b9221bcad349c5941627121d1c75907452d861198a0f2d162d84a718a1296c331a4640818716190e965888b0d163e0e945734b5d96de30045f98b59a9c6301242dc85b17dd2d563ec85610cae05ca5a9c7cb0f9e337a5a8cca7214e3362427ca11055a28d215ccf3305020ae44274ac988c2300a3bbc7770ed62b225a3cc01235e2fda5a0cc7d195a0ab46704341868232a24bac97517ed2cee00f87f6966b007c88d41ad8ace06b2597c3ed1df9194e75a86531db92cb608182fa92eb25d46014b01960215242a38c0690e321c46604b0787320e2ca9a4865998a328465e886517f504ee210813b10a92c0666e854d18012bfeabe8f1495f71c8430d4af1930e136a576c7ad28c92b96839906b050241fa2c9c4571a3d11be2c9846e95c7164c57181e916752b8e2c9846f177d2b863e2858895af32941558c749563452c55891668243020c09091aa95a308dca484ab995722c7a564c64f08852b1604191ab073a1ef255cd63119bd11be0f88ab8818f3e9c23780c6958712b424a9174958331f45f88c6b065e31da55dc5e10db1297e8d88a5f22752ad65728b74956312a48014a5f9f9a42448d68a5f23812a167e69091221a) (q (ReplayFast.packedGroup 6 0x2034405882111de4b4418794f312c6032c5f9401796de005c57c802d0106018c602865b27fe24fc40881e90d8e4b7405f80e0802f018c602802d0106196c5b7818917ee07ac1988016819708845678bfc805b018c60280830f761ea432d89cb138e00b4064809718022fe4335867718062fc423287c9072a2be40fe965f271a4fdc287855509ba2fec29c8c0717fe1af4396928b044e1b7c37186dd0c7a18fc5f9883b027e2324adc81550196255c4a8889925a24f04694840501860a3a065c063180a032460087a9012e2fe43358c0308ca2be45fd93f7180e1af4b2f84dd16de1c4c19880e880c71eec3d480d9019230045b7809717f219ac3398c0308ca2be40fe965f04ce4e3406793f70c66032c26e8bfd17f614e46038bff089a04cc23683d100c612fc0aa88ed11fa4dba04bc45908ae025a06cc00716de036460080eb0a0e2ff409984dd01062be40f480e717f2007606092dd003a202a073caf901b230040738c030cee2fc4a6880fba6d22fda075cb6f01ce300c06c8c0101d62be40f480fb0cee2fc4a68859917ed03ee57c8c030106196c5fc884125ba2fdc40895ab127e1a242b087c3180d03ae06c87091801039e06c8c010106196c00f866b0cda2be45fc8bf101822dbc0f492dd101623342d1844117fa0f4428394530396048a06cc57d16de30045fd857d010613d40758af901ce300c33580d917f2201460340eb803e300c07d84ff01d503ee00f8ac881d707b43e780830cb627a2074d63b17ed039e3e7808328c6245c92680e717e219dc9f88bf881cf119c0f6931881c32fc433b8bf881b3300427a81ed0106272400f866b0cce19a457c845d17f2030406c8c0509d6038c926891701c2160a06cc01f15f21f2c9f840cb96de2fec2058bff0cd6300c04187a90f6a13e40658e1129fa4e342cb850717ee2be40e58bfd0fa25304232846d17e64594244831a81972dbc33b8bf10cd6300c0418561180e1f0c0038af908ca02fc0f48bc281932b24231807a8157027c48d8bf316de0ec43f08b58812f300c03dc01f15f101e628081ed181a0532034c66f08a1019ea5683190d4e1722012c3b72831001ea96800680470ab488784de800f01c40c9860f0c12032c12e825f049a007c01296210156039c011806700d2025c3fb8071049a025c5d482ad0cfe001c7e383ed1f91001e00380330062422a003c007211a0fb4845400783d60e3c39a824d003e036c28b8213107e211c425880714b20284003807700f601e4083836918e6228c0e38131045e439487590c718c610745544097a36a44dc8d090e7211e3f2c2ea82ad0be21bfa034c02300e2097c12e80cb03260094b1080ab01ce56341a794d3049a007c06d8f87236a44dc8d090e7211e3f2c8cb85d50be2218c0b480550062211c8858411100e09fc84d810700d2514c12391b080d31c6c391886106b1019e011807104be09740658193004a02ac073860f29a6093400f80db00ce03247c3913721ce423c8cb82bd10da218a033c34f13d601c40338069003e123406683352c2e252c3da87b1025e050404b8a45085d032601180cb03260094a69801f01d203243fb8b35226d0326011807104be09740658193004a588405580e7069e0364ac689eb0c1e534c304801f054a032407583690682419c03a8107025e29bc139931281d71f4c34b93ef026229ca064d58d13d607d407580c9104e0da434b82572bd604944a040e98046064c012962129a6032c00f8b511751008e038825f04ba032c0c980250156039c1a780d929a6007c011863b02d6585c0f9858d03e6329c0f980e901f60da45c9832303d6347c676865f14ed07ce074820d04c603ec0f9832309fe10ec1ff866119d103ee03881070c060ff407d41f383e60da45c58b3527d1098e5c484ff08760ffc249420d803e32a40b8c01f0e3d03a600f87f71f0e0c8c539801f0fee0c8c074416b804601c40c980ab2b1a183c304801f041a2aac3788a890b5d03a62c98d2e804701c412f825d0196064c01296210156039c307860900ce01a401180e9085d050601593f505aa1baa074c20d012e18dc6318859005619644be82d50d65008e1a7958d29a61824126801f2c2e10bc963814102d61c8c32480e9004619620b5c34f01b2585c00f80db28a602bc1228b3516a218947c3846108aa0c8c6904141ac2e007c06d86f50e3609140578b510c4a040e22a84ca81d31c94317895913f2142a073d58d0c121c6438e80e7135a18bc376842e81cf1c841a780d92b1a534c00f8023091a15145ef89df0cb2098c31d82b88157064c0558721016603a407394d301961b4c08182f10d920e6430e80050a4e0fcc78e4103832602ac36686d3016603a4073809b00e2534c12f81a50206278c2458a5d02e201d2081c07104be026c0d280e70326183c055871d0e3202cc07486090196019c0348141004e040c4d682f50c5e1bb40b592b90855050603881930c1200940558721149e0a14038825f0136069407381930c1e097405586cd0eb61b4c074802529a6019c034801f04020bd40a08a8f11a200ac2e08bdf13be0d6c4c9428580e2083c52e40ab81660094b1080710326032c12f82cf01560a12167c07100d2039c074809b059e1b24382861d0b420ddc7bd8ee70072382447a8890859f01c4033806901560a14af58afd1316294c0fd850a850b) (ReplayFast.packedGroup 6 0x11844338911111a24544a9882109fe07b4a698c05075e538c08d836906f21c545f98bfd17ea1e5c94e82bf069606ec0a840ab80c630040538c070f8a0324601846110ce247445280cf17ee02ac1b140cf813e03246018063180207b4a6982d1180a2eac5f840ab80c630040538c070f8a0324601846110ce247445284ff13922fdc5a3809712ee0da41b68c050dee2fd456c8716813f027c0318c0103da2be40648c0308c2029c60387c510ce245c92680eb1222223448a88bf09fe15b400b80db056e2fdc074891b01561f849628bf306d207341c995f7053e09841bc8bf50e5e0d2418289230cbe2fe41fc83d1019d036e04f8063180207b457c80c9180611840538c070f8a219c48b924d01d6244444684ff01b24fc40718bf9037a2b449bb8b5d12ee09845fb87e12d520ec45fa8369281d027e57c80631802029c60387c50192300c2308867122e24ec9268915117e13fc5f7809f01b6286434280e507f64bac05d89fa81b31f144d89505038206ec0e181448193032403840cf95a20c244bb96a917ed032607d8063019e007c57c8c01014e301c3e281ed0ada005c28080c917fa04cc3708589122a2444477938907a203645f780f706620cac5fb8bf329ae246c1e381cd17e22fd4a93866508a22fe207bc7c50a0207b42c480f71229036628083332911032600f8af9014e301c0318c0101921c045f98131065626c2064c06318021404382801f15f203645fb80c9005a2d740c3885b027e58ac5f840d9802e0e5c3f287bd0e4e018c60080a7180e07b454883690197437c5fd40a780c6300400b89c917f613d40538af901b247fc5fb8835123a22940838bef0196300c1b28c4312ee3014091c0cd158d041e19682b08197032c07dc6111809032e05380d900c630045fd84f523fe2fdc41a891d114a24544a987d315f2005c4e48331189e08645fe8bf1073a03ec325865100c223cc11d80ca81f71f5c3f540eb97e228ac98c40e980c630145ae80e712362fc206dcaf9049a018c60084f503da300c04f87cf28c608aca098a0d1222245c1e88bf117f2214c47d924d0f1a1e6450c83fd081606f45ff853b0a41036603180cf81923002053cbfb00c6300406494d500c6300400f8c030f9e219c48e88a5122a220427a81ed002e27245fb807b17de025c60287d5014e4a1c4bb89ed019b1cdc39c8958814f007c00b89c912ea0e740668335046e08ec5f980eb02620c443078924812f2fdc0318c01012e517a03dc2b3065a0eb2031d36900f6033c35a80a717e2018c5fe8133002e2fdc06d8c0501b22be407480fb020e520c40e882111d6227c261964f04320f445fc87c708a2301c0e693c8820f018c51c40fb81d2029c5f8806317fa033c35a807b01b6301406c8af90f22086444f80f7904204cc276948281d3018c5fe80cf0d6a01ec06d8c0501b22be43ef80a717e225dc1968bef0da6301c07488a31022229c2328611180503a600b89ed13920f6c56c8bf481b707ac27786e10662346206cc01f18061f440f5807b00c62ff406d8bef065a03641d640db819e007c601806317fa1b4c5fd80a717e2005c06d89770dee54040708bf908ae07ac1fa40e18fbe27b41cd844f271a2094294946f06a62b4c1aa820081b7018c5fe84ed003e300c3e881eb00f60eb444f8821279901ee0538bf126d22fdc4ba82ab00f5033e0538bf1019e2be407480cf15f2018c5fe80db180a2fec0538bf109462fdc0d880e71805033e06d8c0517f6018c5fe80cf09460382067c01f01b6033c60240db81b6001c57c40eba9a6270a06dc0db01d611943578c0281d72fec0538bf100c62ff407b8bf901d602fc0f487df09c604cc071880d104222fc0a583fb17f6005c259849d2b623dec242922281d72fc4074ca2b055606c45fb40e7817e198415786c681c31f9c5fb40a781c2029c9b48bf7073a005c073833112ee301411b86f70fbe08043de8a41059618d4948827a81cf018c5fe84ed01c2029c57c936917ee04cca41881d104223ac44f882918061fec30894bf180a53cc5fc40e1814e2be49b48bf703d6018c5fe813317de216c19684ed29062074411882111d6493444f883d075a2fe43c894b5297d029e9b48bf703d6018c5fe801f1806029c5f7832d05660d8c06cc89f104204cc2768150814f4da45fb81eb00c62ff40998017066a08dc1108bf312ee13b4a5794ea80c7018c6028507014e1c2457c40a781b2300c0318c050a0e1bd43ef801701b6119409185990b221fe40e681cf17ee14e423587bd056e029c393852517f22ffc42a83fd0a3a23fc481924d114a229c1b18bf112ee285c03940a790d2029c1e8812d12ed03660318c051392005c28386f50fbe048c2c887f9039e1ef40df86ad0d21033e2819369012f300c3e48017019d018e0318503002e025c60187c926d2033e5fb8975056e0acc57c8bef066a088411b896f17e5032e4f29582812f007c57c87e300c6140c00b809717ee216c155860517e22cc45f9409783fe4b0a031c0630196301c04b8bfa8197032c6018465096d032e3ec80170585025e031809717ee1f340f58331075a227c4a983a8812f025c5fc801729fa06c4601846515f2033c227841f0c85018e0038af901f600b60f485030f9a0cc4a6193a6802f196c0418063180a00b400b8c03003e19ac3368af917f22fc45b781e925ba))))) (q (q (q (ReplayFast.packedGroup 6 0x181c346801f10aa05cc862851b07d227e20b9c68d0d1e165c0e68855003e00542ec81c90c0e14d40e581cf0c2200a4287806102e617643148abf0e9227e458b843083131a3c2cb81cf0c22181ca7e940d0d1a1a3c00f80150052143c03085d915aa0e2a0b9c64d088505ae355851a82131844391860902e6091a052c0a50d7651ea052c18d024a065c00a806f8312010e037809b2a5a010c2d0800703b2107c176955106ee1874084839d072e10a48d58eb91dba3acc74a8ed91d8a174c19e87550149010e021821104d1010e108821f013654b41bb861d0b4a211c458883f10e6067c0848043173a00e60268e0902522bfc076803902d626ac7c540398072013424d83d71dd50a5e76e849b1d9909a6a96809b052d076604d952d0c3a04240b181d90b4209a476e89d51da909a604d952d03b2168430e810900860a940cf8269055612b424a8e091f150aae04d952d03b216840b185950c3909a6aa8804d2a5a1874431883f24c200e40b1809b06ee04247cf8ef11d560a044aa8f6908423e743118f0f04d20c0c005884c854b54b404d81d9052f04241bb82f683b30764aa8809b2a5a0ddc084804d0f660e643d6839d05da1e1c14b8eb51e2a3bdc74c8ee10eae0a0419e8cf4852f5544026839907360a5c76e8eb31d2a3ae4181833d0eae343a14bd551009a0e6c1cb829706063c841408eaf1d361d5c51e42979dc6205474b41d9aaa23aac76a82ed1e1e20547934163849a01c2037c0710f761eb434886110f5a073c03784290b2e144a084c2f302120e6c1cb832702120134110839d072e058475a4109800e042439085db0f6e010c14787b90a264f2caaa4109aaa20934175809b05e201d408486110c1226b4a33861f0b42001c02687b30f5a1edc1cb8ac51d6a3a547598eb9067a0c0c5d3410985e201d40ec87bb0f5a07543db829702c6135c55e8e552a5639e40848aec852f28c4002428f808604a40039584850b1c842ba4273937a2f7466e427189f22212137c03710ed098e2f080ab0ad5095eac28b230a265b6c02c805703f22822123c5d927be184c391871b162508b631192af254d089e1c9838f1901086634c958680bf04cc0f08543012e045c3454029844e182c308824d00de1a3c34680291486166493584290396097c02f841d0a3627d44fc89d710fa297a02fc0290d1e49ac0e58a430c16181c037868d0bb2007c00a864d083a0b1402f40298c16097c116860b00de1a3c34685d9003e005428d864d0d5200a4479821909a500a6346868f00de182c28d89f50d5208b4113860700be23640148423003e275c4ad879b048d00a6116860b0c0e1a3402f88d90d1e01bc28d89f50d52089c00f952d0052091e58a8c85197e32ec5b88cae845f0044218422d8bb2182c037868d0d1e007c00a86070c56172435489f508321844126841d005208cc58a8cbf08c60d7a113c60b00de1a3c34685d9003e005428d864d0d56097437d41db8d1e176400f801513a2279c0ed861880df0e740268221072e089c0b08ecb000a007c11683f300de1872116c39d009a08841cb81611d960fc476042278d1e073c93580050c2208ca10cc5f700be2df4162420da51e29a445741ff8bee07ce2ed956282ff12940bf811c82d705aca96918882d707cc003816a83fb001c879416b807a46341f6816a83e74b6c17d41c38ba2276443141bf84ba01c20c9cc8d29c62e520c4c0ad128105aea12918a82d3274c5074161863e2c220aac72f06de1d4207bc5db0e4203dc72a414180fe49a4a1a9426825b144c1199091203a466c29691bc82372a5c03640fb80ea1f54304860f0f0903de3b8876513ea2512075c0cd0f0503a6a0391aa819f1cc456185fa806300c461195ee81975514a1a8e72819300dc2e9925a818f1dec55d40ab8fae176c3b1864b0d1a24bc4a240a78bb61ef44c086d8813f001c01f825f21e500b615b84650059025e0ae938080f718448d5404980f60ee433685e5012e12344a586cf0f621ea404f87870ace108c33a8b5501061ed4a488045073a029c02482e7203d029e3a586cf05f21ac4063845b229645b42408fbe813f179403d83b9012e12344a5866d29221b3c2f2878107120e1417680830c760f3c80483dc80f700fc2f2848d073a0b7403d87a90f62252c04b82970d9e0b4c1bf87871d4a09bc0e8819105f101eeac285ec808b179424692d7008a027c03d82870c5a022c39e837f0156306473184290232029a055c2390476117c2e4409f808a4b5c2f280972baa027c00f8e6308520964053c3b90bda0a841be8a9a813f179496b85af289e096415d40978cda55e203dcadd08524b5c2f2848d00f6252c36781dd0712398c12c965480f70114aea829f08f6398c0e6838902c1018e1109490802f2dbc0648c0300c630040538c070f8a07b42308867123a229404f801717de08b403d8bf105a22fda00bc09f00c630040538c0703da005ca6983af180a0da41bc8bf50e5e032a00bc0cf0156018c60080a7180e1f140648c0308c2219c48e88a509fe005c5fb809712ea25dc60280db8dee51ca067c0ab013e018c60080a7180e1f140648c0308c2219c48e88a5122a220427f81ed002e27240678bf7012e25d46398c05066a4e941b4836d044208ec11b8bf517e609c4098830d135a304c15f90ae819f027c0318c01014e301c3e280c91806) (q (ReplayFast.packedGroup 6 0x225444b9261108a0854109859d000209aa0b4c0050bb21c7438c86090dda13ac56640f5a28e45141f6914280d701aca96902280d703d402d800704ba01ac7fe8179204a0fbc81695bb023503d607a902507da40a207acfef1ffa404c12992db1fbe218c41f884b0316001c07a9031117617dc567816905023fd4377857f2bf226540e1902682d31bbc2fb90130afe3ff40bc800700f605a20c5cfef04fe5244743962120490586256803e81eb40a407a84291f52062c8118ffd083a409c1f690252c42027c0b081788317108c07a4161849a10dc0c58fde81eb4db407a902920463ff41f6806102f2409207ad02920460fcc1f6902d204a288404f8ceb049a0b747ef40e9a1962c72069c0750dee2b4c5de8717047e1b543668ab6809f0adca0c404d936a26ca021c1fd1cce2ad2002d52d0009003e3718710800b03a400780050c3a01341cc839b073a3ae474a8e131d8a502caa8827704ea3b646f585bd00420b7c759804306063ad2021c39907360e5c63f8c8106d60db40a0400fa5b6010c0278005009a08841cc81cf03aa0e741cb81a50136069c00b81e3050205846358c6d06d63cac003800f2355010e02780050c3a0e641cb804301a6087c07a8eb91c8a37ac76c830d0bae08d40d9807d108e201ca13817520ce119476540f5808601341cc81cf03aa0e741cb828118d631b407a836b06da005c0d68c7c81eb0e741cb8f2b000e0c348d540d3800a034c173804d07320e6c75c8eb3067a03d475a404f800a068c02782f305ce034c75c8edd05723aca027c0050346010c087861d009a0e641ce821f04de0a04635804f06ee37c419e8dec809f0e641ce804d050231ac1cb8c6d0b9e00cc051804f1c960db4065426f8c3a39140518dea8347001430e81cf03aa068c0d2809b034e005c02781e3857a3862027c04d07320e741cb8281009e31b4635926106d620fc4318e4a834700140698e191d723ad40d18eb317720ddc1748ecd1c163b720d1ceb9009a0e641cd833d01eb0c0c63f4005800a03a6003804d04421eec3d6839d072e058411791aa81a70134110839d072e097c0b04005800a3864069861d07320e5c5dc82e51d9a0a5c76e80f50ba64a3c457893304de3d140ba874b0715034e70c861d01d23914b148e7f1c9a3b7406982c32ab23b52074c61d05de194a002c005000e187407483ed1cba3b02074c0051d95028e2eb8033042e211c45892eb10864a8c403883f24c206cc0f185be800b0bb40d1830d0c3a03a417882e3000a16847368e47014639a2186c06100e1068e1cd8397000e0e7457b82e3000a013472383031c9103a600380051cca068c01cc03d0619001600387b30f5a1edc1cb8ac50c3a0b8c178821f0b2a01344318845111203a40028007007103a627c84a709ee281201cc04d10c620fc4398595073a0e5c0388611007203a4289403985c600f401c430dab0a04a20f1c1e3254e578c98385bf1ce615343e18a4b0f56545a182c00700d90bf621381ae85bb408c817902b092a165216ac4bb077d0b465ab8371169e2ce45a58aee859f079468542c5880e180422484af24650b0e30e84a900090af60bd8eb88343007c0d040b198be26540588ab285731d542e686231ce624a493088730d360eea12cc58104b1025e2a18096856701844d140b78a8e02da158c7e324e50ab6571857d08dd0aae0038a74854b15b4373420f90ae2402085c20f021509a623181f129f65144396853d0a39096637b882c845f018434840b783da13d405b41fd83c2078c0f28aea83b30a1c62f822f2a95067e143926c830f59e49794173a17e19c2081c1032bfa05ca081c01f020505ce00f8cd882d7005c5808cc50a9632fa0abc0e310262682086c2fb06a221ea024c259153e01248ff91aa807f04347f5825f20ae54b4820803f03fa055a086d00d021a54b4820905702f2055a086d52d2082415c086962102af0fb4825410daa5a4104806825d1fe6218c41f92612922043483281571f5a52ec7fc828112aa10848284157821a419412e84372a5a41048068ff310c6211c458824d20ae062c82883f307da2e74830904b19d6107453d410d84ba5244a969041201a3fcc43188432546175c82b867f03864a9c7fc899520a1031e6568c7d030e2c82030c06104be00a4308801f001e031c28987b7007a561409487b90346156446140c78d1a1a3c0b5851b021a1a34347861100c2031c0cf410d803e0054014868f0d1a181c3088061001e16f406385d903461e040ab8509021a15a20abc0610f02003c01481a30c221a3434786070bb2007c00a8268821b1be40ab40d39c321274766400f80c200a42118611083a034c007825d0a1e2b3c08683970c3a1a0498b887d165e3c02086c25f0d1e2d6c28d40d38a36018420e868d0d1e007c00a817310aa1a040e981d7021a034a0b9c65500c2097c014842309ba1844303801f02e6501c0ec868d0a361a3ca0386550c9a097c01486110c0e176400f801505fa09a60d8838b157e19e20ecc397073a0e6c1cc861d034a0e2c00b81d907da09a4b038ec084d327bc50780df16422c3425a8b1083b338ac0bd8f1c83130fb483e406180c205ce30885130051018630886070bb21a343478029003e00542cb81cf0a1e018455d818902e618ac2e486ab033f097c17b4173a81a1a3c2cb81cb039a073c30880290a1e) (ReplayFast.packedGroup 6 0x176ca7a81b90b91000e03f85db000e032c45c88c500fe000c2dd82ed0f46009c00a8721000a555413187e90e961a1c0ed840104061e4a001c0270006011ca04807e80071e8c1f785b100061274019800d11ba1fbc082403380fe02043f44005804e01fc39080070009000e00188a9116a236c1128e930065000e2b7857101f211dc23a80030b3e0f32019c033020b0894013807f0e4256ec00380051c2903e646e87ef044a00cc46e87ef0197089403f95bb0f1500ce0df8e8a804f01fc01387e900660206175874e80671b940658687006601fc01387e9010203b407c85bb028e0bcc15c40818dca032c343803300fe009c3f4835f0b9e04143869293107e0ae446d8141010216ea0a0c56f0ae257fa082c07f004e0bcc3f440cb819604142dd40cb804e00cc065807500fe1dec2f087e90d4a54acaaa852504250416013807f0fd20bac3a7835f0ade15c407c869f08fa238c42482f31ca21c32065c07f05e21fa2019c0270fd201fc10480330f260d7c01387e90dca01fc2b7856d0302154448588af173a0bcc3864033804e1fa403f82f10f260d7c24a85bb094216c401387e900fe1a9499184c709920404a9580330d0e17841e4856d085a18aca6f80710a3250544b487350e420562019c35f07924f0a013c6e506be00cc2b7856d02fa1a1c0138793095e0df4470402780fe0dc42dd86e506be05f434385cf0d4a00cc2ed8027095216c439095550e961d943b8877f04de01d42af85c902f6032c0a087330c6e170a013c07f0bb60dc42dd86e506be05f434385cf0d4a15cc2b7836b0b86051c7418027020a4b542068565130e172407b85f709b105f603f83710b761a941af86e50ae215b40be841d1d1a170c38287210bbe16c439a88c709520e3a0bec07f0bc20dc42dd86e50f2605f41b283592aa90dc6372835f093a3a4c46f88b7118a242445792eb0d0e15bc2b685df0b861074758879286cb01fc2b785710ada1c1439085b10e6a12940a485510a0a23dc483435f8f460bb6a98807e8573170c1b2870c8427257c109420985e2157a006c69f01f200320edc56f0ada12bc01b85cf235106e63148212816309442ca407f837202c4372807f084a1e8a03fc0b10dca06e42dc807f0d0e076c3f4928f1152498c2008203883e170a0edc0b10dca071600380a4837316e403f868701621b943c981b9038a1e8c56d84d10b7624144859263115e10045ce928f0b861c343f4808d0412029408088d500e1071605886e50f2606e403f86870b72106c70085c2837316e425684b10f46012c3f440b180fe16e434380b10f261d4c1b887a3072606e43f484b102fa29f448741b9838a16ec3a981da816316e403f8687038a16ec1af85b101621c3410187a303721fa408083650b86121c26285b326ca20fc45a8225000e52ac02d878a8407105c1b285c2816316e403f8687016206e42f487a2837307142dd835f0b62173404d856f0ae20f2494784b306ee22a44578523040622d443989331b3e1d3c26296012a5e16cc0dc8bd6816316e403f8687038a16ec1af85b10b9a15cc3f4810105da157c3aa8df30b86080c243874f098a0ae4058873286bf0d7c3d18399072e1c321ccc35f0f46129c01985cd26760f321cbc3ef013e16ca1afc41706be170a0e2c1c50f460e5c2e18adb082e1e4a1cbc1c50f460d7e2b9835f072717a438641c5806622aa0dcc32b0a0606e40e28225295e53c21b2c57306bf383c71e88ca844b15cc2b88b2a83b715bc2b68b0302ea154c1b2936480ff08943d183930fd215cc2b781db06be01fc20188cb101216e42e9836b093600cc2dd866302ea2c0a1afc35f0dc9076e0ed85c2872708940ed835f06ee16e21c7c14911f214121bec8af02fa395a1bbc6e50b861e8c2e984b306d508960ed835f0b72178c37285c3044a108c3c942258ade15b42ef88c7121654cc3f484b11d61076e1af85b90dca076c20c87a283b718ac2b7837713321074030879303b6089425688a911b611a42dd852b19790dde3a58371083a1e4a1b8c56f0ada0894256919c86d7177c94a95dc86cb212448643638a0e23021afc5b906be15bc2b684210852109c39985c30f461e4c2ee84ad118e498c48588a90a9e4a3c5ce87570fd21c34176855e86bf52ec2b9856f0842499c658828708524ec21aec635050105460f48915122e2084926815106b707040d9422f810608ba1acc77d00ea098a11dc083053e46aa0d6c23b03590d5e0e593c884af32ac5c48ca90c823202002c00504ad091e002824684c700141314109800a04220c7c005031d024e002809281ef001407b40ab800a02aa0edc00503b5029e00280a686ab00145054353800a21ba13ec00504f90d3e002835c867b001430a4191800a064219ac00509090c9e00288bc863f001449e4311800a249a187c0050c5d0c360028aa685df001422142e3800a1db216ec00515410b0e0028ae8857b00144954297800a1bb2140c0050c9109de00289f484df00144f3426b800a2502129c00512d508fe00289e0843f00144924213800a277a0fec0050f79079e15b8467235d05960b283e283c70afc35a90ae83ab152c0f393fd259e02520b0c4af02c1073e0eb8b3e836707a407141adaaae1d6a0d3c0050af1014e0f58052834b07848e141a39f6617f415f86b505f1062e1988bd8807f129c254803e8003))) (q (ReplayFast.packedGroup 6 0x26607b85e901ee049c803806122f219ec1269081006a05147e186a30c42458c04c917b07ce23c204cc67b00c2049c8bc824d01ee05148408fc31a62210c95186450e9602620a2d17921021744803867b083605148b140f7824e401c030917904be453c84085d7024e19ec12695ed0b2a210c7d8849d254638a407b4027963e2c340138b1a814f1834308801f002a029c3eb9554828b2764af6412784ba18444cb8127010a097c17f8611024e2a44030887d04ba007c02594ab00ae01745d48a650a25049e00f8127028352ac096c18f11ad049e00f8369010a097412f84dd0c2201843038141024e04b40d894cb12b504b600f812d0749049e89b8611024e21f20a0ca8109ba007c041822f0fca1f8c1d28511025a2d8414e949124de04340e7413ba26241e48a082231ff504b6096813b135211642318c9f0562329a09dc45908c632dc1588cda825b11642318c830562322a093c1b10a2504963f1822e820b005401d92912126067411f8a7f0055021630587210b161f8c0828085064d04160308a810c0e007c00a87210bb61b3c15e40f78c22176caaa8e550d2656a4030824d22e644ac80285d101e600d410b883f10e60b1c07b80998792026207bc24d229a165489c825d06061f7204cc6110bb6555407b80992a5a453207bd52d1ffd026601a8611003e005472a86a1010a029c3f18061049a54b48a996b5108e2064898956f0a26453a042c0852a5a0262042c25d0cd618440418e550d42176caaa95a90c0e093409e894313ae45748b790d9225a021489d40ab8b0a143a04cc7210106176caaa95a904be093404c82f104ba1d345d480ab224e45348688085229102ae055818920fd02ae2ca82350fba20fc42580ab07da2fb418191288157456c24e900081331c840418e550d42176cad48a910132097418c887c81331d345d440878e4220e43ca841301ed01fe15a846703e21f2c280833310a6536ca1e87a1038206ec0a2406f881a0d82022c27f0922252a018c7630ede02ac19e400180e200c403f838700de1dec3b1877d00020bcc0d78937008a0594a5d842705d21b4c179877d0ede1dec043887d020a08bc8d540878bc204ea000c087000204b4018806f00fe0e1c9e586d30466018411d90a10196459a043c001006201bc3be877b00fe00540e981cd0356021c092826a800301fc00a803100de1dec3be85e1035e48ec91c814105d60e1c0ba86d3024e000410583170c5608f404c40018efa093400a874b10fa02ac11d8b4521ee44bc83c800106e90506018806f0efa1dec0d782eb00de00c42f0877d0ec61dbc03f8015191228a40a081fd0d9e252a0a0c62d0bc21ed435081ad155504ee00a864f06ce25a2096c03100de17843b7807f002a0a1c3168c890d4e0d4a001c00302ed040e001952681f3000ca3c40e98006071a064c0030ff902d60018836815b000c49140818ee61d9c0fe406f8ace01bc1c482b280df159c03f8015071250e4074806f2a0202042b3838928721ffc06494732a7a01fc01886d7002a24dc4b487390c72023405a882c80df00c4369838710fa040c9e580f901d2159c1c4807f00de0bcc17481ab015a4d1cb3695e1235604165a28ffb226244f42578c9480df21f400a8105032e0634092806e820b0934096410381f200c43698567049a4f2c39e8c8902ca0bac09640f981d200c436b8e5281d3159c1c4943900621b4c03f8387279606bc91d923905d6322418d887d28ce1b4c119843318be08ec850913a81930e24a4040318ace00c4064838905fd0326ad0803101920e2417e40c9871200c407c8105201203a4081807f27961d2c0ba81af03560be443d86550276116c801916d229603248b2410581d201fc1c386552355040ea1f8381297606ba07cd5a10bca00c40388389033624dc3278968806300c4ad04077897a0cfa018c38903ba03a403b940b006201fc0818aaf01f1040e228844b084248e207cc01500ba30ea03bc0e900fe133ca1f403180fe03a41c380f9235601c412693cb02ea00c4644943f05ce52eca5c8077169241fc5238fbe806301fc074838701f246ac03893cb02ea502c32786570712049ca748b4900620b9c8a5916d22d210f42568c948063093417b803102062d240cc410382a62712018c45b0a6e1064213803081f301c403f801500c21bca075c7d501d503a62b383892b4207740748045247206bc14f82e719120762074c0710ace0e240ee807f002a0bfc4bc82a104724a4461d40cb81d2118c2328cd881670164a554031a2da41fc7df91610baa00c2040c0ad187501fe0598389051501e626e82430465018e9dc810280a74f2c28940338892101c162816120bd009e3e58ae703da04c4195802700662c841c380172d7a2c52019c6e30065009e2808b11004e011e4108052804f2c440318b2100f22c6439d80470a720c04280870503da005444f891528be062c41a808306d2009c12787d70c9619440fe878705de1a8438140799622011c0318b210a0207b429f801700f2227c48a945f106a009c3eb865514d501e61958131104222044a9814d021e0e240d14047865604c4280963f269e01e41b48915021e011a031c6e3065607b401940479102254c0d140339d5a2c52013c57d23562d24031896c801b176c13b85c88007009c01d8007284a16cc00182ed0f460fbc2d8400592be) (q (ReplayFast.packedGroup 6 0x64e66f8007163a01c423181951952246c0c9419599be583c0c8c047198205ee2a4854702f6005a023c04709fe2e52023c39f2a7658fc038836902fe011c6468ad3046e062600391aa808f2e549a78047122905fe1cf9067193200041b68ce082f70004670406d9952419c1a08369074201b20a0c331028101b6654806d03a22e5478c81418646337c3ae8c8c80db1cf46548a352bea06dc6468321064a315c66f806d12be03ba04bc0970f2e0082044c007011104f60038a128043138c09e401d89da0072008c011004101060208304821317640844119840a08b206cc46301b1017e259820c80b3138c02f4039828200e402c817a807300e4a55800100e204640198284823301c402d805d0032000400a803d0232144c28581fb0c2209240c582f7043a4f7c2d78473265904660009407048d016694894b90cda1ec43da8015007a52ac41c85d912be016452481190fe505eea559291130a52e20bcc2cb062d05468fd8e7f2181051e232801a81170d4413a40218042022c50a412980a212a40b0411fa356020c5b2411d9692006a085c6d306c503ce498805081e3001c948407b80f601c2077c7d5135e07f2076c31f0e4903a60c8891e803f007ca698cde815713fc2318151274100ee01d8b0c811359345ca408582d652c4140406d8da603ea030c7cd0f9232a201dcc81056e323201bc08515f500d62ed8178804b0174030401b804a45b4a9880ab2006006c8b38035029244da01ac03520fe00948b685db0156400c8a5803700362ac48b3913700da205c08f956f023a03b4079916522520b948a3817f02f645a47df81470076042cb1080ae80db211411a824d032a022201ac01b119d00960b180ab200601b483f80350036459c89b81490baa1c2c26691650d6a0bec15f84ab1d92298c1469281107e211c422800b01e203bc93088191266222408e86c30d8a0cdc01281e52832169c34a8301113e228c086888101d243f4189828904d901b603680ab200604a401b952d229504a600d91670156400c89b81490e1628ec89482e1228e06248b484ab025204740bd8fbf084a233a094c01b22ce02ac801913702921c2c0c49169095620644a486c30eaa45ac21188ce8157012c00d80071cba02ba00dd52d003602ac801406dab16435200dc007007a01b4025807104be41fc01e801b0252000402c9169049a452c2ca84ad00660a148b640ab815601c48a59165093a093412f8536815744dc0038015021e06742ed81590e4202142da85f30bea5554043861b000247fc0409169262202ac51f89b8833b4b6c0b1907f2296088c8b6419b8bb205e20ccc00700e6001c12f800100724d620a1c1bb02865672028c0512a5a466a028d13b000e46c402891bf00522a748748071049a097c8488863107e212c0cc91ab26d2032a0ccd0e904fe524474396212349014610d8051032f09740cac067137d01468d8867f079243a40ca90911a7201440e19621221a46b4222840f292251620cad1b1013e34320c8c6dd0e521adc3e080ad2bf5063e28385c6831b16d42d6817881cb1f4c072418b89122b3c43d4189895605fc3ab89f6830330ec0d4417d8f4a165a0bcc6190066184a0bbd42305bd0316062846514f105ae56c828082cb1e94ae7415783e2055a0b0d01902c254b480a41619ff60f240b083ed049a05e480b4161a02a0fcc1f6901d202e17dc04f8ceb02b23f74517859482b307cc01985e682a711849b3400d8e320c3c006414d996e2e2c1988c9e828b07bc0f48b88827b04ccb1b41278eca1dc40fe401d826607a400e412590aa035c4cd401d88b2007207bcb0516da2cf457a822916bd016602b80590321037e12a951a818f0d744ac4023994e008c63b40a785c603aa04cc1950d4a234a033c03300e1018602b8452806702640308067006610d400f80a5a956015c05981908133012c01940678066007c05240338132020c00f8067018e00cc42a809b81ae2c8a019c099024a08bc3eb8067018e026c053801f083e102c24b8032814f007c58a409b818e026c04c8611045e1f9409280a719422e3465f888f1985029e06f80c70136019c04c8611045e1f943eb81250106007c0b580a681bf031c04d80670132184411787e50fae01849c881250106007c9818273014f00cc20f885524ce02e450794cf2d1500ce30680c71ca6018404c8a810c2204941198083024e417c8fb8033093a029c91640c780ce0264308822f0fca1f5c12f8125046618340938061003e037c34e83cf25220974217949107fa102c20682792d1627bc56b83a7018e127413440df803e2c5403380990c2208bc3f287d7024a007c11982ad04ba5244507968b09ca2e8c5904067aa5a018430380f707ca04f404c8435085e184411787e50fae097c092860d024e007c12692912b0a0974243823307ca34e4540801f0cf60d1c0a28b7712ce0b2406f86a30c3e0b6c033838d05a1051682a91ed244212742ca413d8132184411787e5024a08cc306812700c2007c729929104ba00ec155887d1a7103de04c8611045e1f5c0308a8104be049411980830c1a181c093801f049a04f405380f71ca6256c1d140f7950204f4119801f01ee16f4a969291041d03de00f80150cf6172430f895b01ed02663088061024e181c04c8a81046628c415887e324d6072cb0384d881ef489c85b86a31fad) (ReplayFast.packedGroup 6 0x332c02386e1172a007466c84e903da14e42ad93311982334c48a88ef0041011e0268ce119be47fc023404d99be013400b80470082332c5ca801d19b213a43e2852f0a962444489888d1056251c02c815b06de1cbca6689fd065e5114273927b0d361b1449692a680b31f84b548c98809b52dc023c04d1952007466c8b9500c60da402c804700020cb41918ce118ae32341b68c9901a6096c5694059809a007402c8cd880c732a40208ccb172a007466c84e9003e4cbc0268059800233842a38cc0809b007466c801705ae32a40208ccb172a13a400f932f00da011a00ec04119962e54099801f09da018c00b805927ee1f642b089f3163a32a400e8cb52b62165c6698cc10396057408b854303060134204814120cd018e5ca80411996007c2708cdf1e321cac654405999c22e540208ccb003e005c02c8ca906823c6466f806b19a656c4319806280d71f1c00f8b9503c20eac4518899113e23bc0208ccb012e330202cc06b19a60164660406b972a0104665801f110e56c4031cb1d003a32d202ccb950082332c396805880832e540208b1d00d633640318b5319be07b400f80cb01564e84a718333122e323462b924d142e038c05f8c788083010403b8a83195101de0358cd900c6337c00f945f113e2084512804103ea02a40b983d90329018e020806b19b201dca5b8ca9003e018c000817119c204fc0a08c9906da531c660406399b213fc00f80628153058c62b406380c60f1203bc06b19b213fc0208b1d019601dc62b8107296e32a203bc06b01962c7466c84ff03da010400f800119c21f145708917249a52dc0d98ca9017e53046468a1718f101ae020872b195207ac02093cb19c2007c660807706da32640548cdf066213ec35e8d190dc601aa054c18f008101de02093cb19c21f1c00f81eb0756227c4a9818f19be0cc427d906e8083005c0208ce100ee32a40548c8d064609c466040a98082338400b801f00ee32a4a0c889d128e226c44688a3105e3304b3e80a880ef4da466c8cc1002e0104670854b03c202dc27a8117122a244c410882b1496326400b811703c20f1cb0f8c8c8083005c020807723fe32a2042c1c1101d01de0858cd91982007c27a89cf269a0c8c64c806bacfa3232020ccc100d6336466f8017003e045c27d8041191a0cac03b8821113e0b3c4f98ca8808301ac66c87d919be010400b81e1003e03844f98ca900c2419c07983ab0a86227c6698821010903ce50e847881c31cf4afa95d30fda07f40b68294810b04fc66f84fb002e045c0358cd90fb2010400f873b03fa196c0978b1d029e315c50b831d18f208844b192d1113627cc6548331059d01ae66f8041002e007c2be85011982045c2798915123a2084452945f19521f6c1c28077191a2b3c1d981c9029e315c035891b19a61cec2ad93bf04fa4bd203bc32b034901ae28a929d221219f2020c017003e1c0437a8c8d19be04c4195804119520b3c44f882114023302020c701191a1bd400b8385062a00ae66f832b02622d4cb5e8cc0803f330400f8cd9008201c49b48ca900d6337c51a8b95066213ec0708017110a045c67081610d76235c01e8e0900ee00ac56f86db01fa021466540e180d6337c27d801f19b20104038936919520cc40f58083146a00040fc8ce10d7a0384a728c9902fe1cbc11883070db614e42a094732a02334c4e0816729160602070c01f19b20104038936901061ebc3d29473127246aa035c041003e3364038808329de1bdca3991ab04ca007c66c807100821bdca77808328e646ac1338ccb2a0228d409180e1196a0f4c16c8cc119c21f7c4f6801703420d042a680f300d641241c58833059606a482240f38d7600f412c404180822e52054c01719c2153465487c70682079464c838b0e5e292ca6681e30ebd01060208017003e33649b48ca9191a28d41918cc1022e13e40b081a5110a1aec46b803d1c1212f440f8ce1005620ac07e816f1d4a334c8338184810b12640b7955a808332340208085003e099466c4041991a0104042ccdf1982007c66c936919522e5419181eb000233843e386bd09f627c2020c01f19b233049b491ab195232345ca832300e2020c51a89850786289c15080d112f21824042831f008203ca00fccc103261c140548a99003e52dc1b48b1d172a267c00b40a9995206441d087d300e233040bd8193010628d45ca832309ea32349a786f7122a24444899473104223bc968888d11f620ac63c91ab024633840ce86b90d7e04ac64c934d0e5e090400b8137057e53fc1a481bb0506040c054849f254902a603886f7146a540416680a903ea42e46698167023204fc129855d0301046651b8ccb0dd2046209bc6f7063604dc07888d4825731e437b833b0eba59f4165812b19960c6411081a3035213043ce86e90356334c3a38acb29ca098400b8293037a139a0d5c51f0a3a06f41a68292835311ac236876119a5068e3cb872d0982334c2358760833b28d40418071032632a40c88323191a048c6708cc102f61bdca3991ab09ea4d3c48a88e70742526c0ce87270e5e11ac64c84b929ca06820cec4f5269e244c4a3949b07aa1cbc6698c9905961d820c9ccc119be05ec5ca81ed12e224544108193032b1b4464641939982337c0bd8b9503da25c40c98195195228dc5198a83078e47fc00b8c99282e33820cac39f0311)))) (q (q (ReplayFast.packedGroup 6 0x22cc457884b103624cc01f90ab17da3a1c1808ae5021a42d405b832b043100fea96800d251e22a446d8ceb11760b5485a400baa5a003401f8e7f2a5a003405a92db2176002c85b40b5a5b654b43df400b894e174c38583c909ba4b6c8cc935d079a22cc4458849016a03fc0a4800a81ff4b6c73f8fe28017174c96d9199079a22a493183c91666002c73f86930b4e4b6c1a39621086e1014858840d024601c205ad2db09ba019c30d84d5049a006c10b8fe3068e0524b10833929220e7c07f40a5872a02fc05a4027a0aa12bc9124007800e009a020c0070081024e0038092806f001c01b4073800e0292035c00700e5014e0358052819b01ac066402b80d6001c0154039800e00e2026c0070099047e003811e82d7001cb244169800e288a08ec007023901ee003807a81df01ac077403b800e00ea037c06b00dd059e0038a6682cb01ac0b54161800e289a082c0070209029e03580a6818f01ac06340b3800e02ca021c00700850576003823a81d701ac075415980d605a20abc06b1559032e00380ca8093001c024411b800e046a084c06b021101a6035806882ab01ac1aa414f80d626ba0a0c007055904860038120827f001c5624139800e57ca09bc007149904ce00384e4825f001c4b9412b800e256a092c06b1359048e0358958823301ac4c4410b800e11fa083c0071f69040e0038e6681ff001c59340fd800e57e207bc007296503d6035821e81e7001c4bf40e9800e25ea073c0071629038e0038b2081c3001c58d40df800e2b9a06ec007162103560038b1e81a7001c58740c1800e2c2a04fc0071651021e0038b2480eb017426e8075013e58842fb88bb01aa176c01a80d3032e0fac38e8acf010e1a942e4856506220c3c14b86390e8a21ec17a40879176176c0cb8acf2c4217dc01a949101a6027c00380c102720744948807505ea1b344d6808702ed035602e80072956027c17f40d380ba031600394aa818317dc45d83f7006902de3b49569216902ae31e80e88153228443e409b8796126c25990528133030464f40979532144a049d491023900c6327877d00ea1d8c3b7800504de13ac018408f88ca0072001c587122620ac48a882109fe050c047814b01ba000a047c531037a566a045cacf09120802043c31f0115021637a809880c31f440308caa80ef17d42f9830d27bd005603e946b2bc50036038825d003601c4041825f001a0a7415081cd03ae0354047949104fe001c00a909f21da093400d91972c42475c7438851109621e441f80df207200f403b898b230a26ac8f5400d803601c400380150066007404191ab26d25924042801123da003427e8ab8801b4b143f086090396073403c800d10aa581a042c01b00e200cc00e825f000e46ac9b49649232e0e7c84f824d23de175410a8845150647fc4448017149a4ff448a88bf07f61c2c27f833880ef03fc25e80930535014e3ea8076806f04141d840138e12005433781248023004ca968037006607fc0028007002a1c842ed8159031a469c04385f90b16014ca5f84350856004420a8085131e0a8a042c1d3039a05f429940538e4200dc01985db000e0054043952d000a014c223809b0869014e3908037006602140038053164e2d3400d405380a602140038037006646aa029c58b006e00cc00380150bb61c840c68159002607fc0298af106ae16da029c72102b2014c01b80050066001c00a80872a5a10d4215808d0b161c840c680a9082a025c16e8344812f00dc0198007002a021c00980052a5a006c21a842b011a1c840c680a9082a542404281590bf207fc26e85db0d6a17bc021809717d6031437d82e501e9025e04b845708b203da054c037000a00cc0038015010e54b421a87210bb6026c2234097966e33dc6ab80e7176d02169b4858a80271c842ed9555006e00140198007002602142cd82dd068a144a042c0011399004e2ed87212aaa00dc0028033000e0054042859b002650240438434810b00dc002855b0651014e02985b680e74da465f8071162a00742339369296e005c0428c711532246c039408589e22942039c369070a0de464a8073198901de2f58725181203bc5d740738e5e056c9fe875103aa224c48889131436287c642863d0c7e578c446882b128e0a9442e94ff0cba0b042d4406d83e2118c43380851515018e0cc8786808b183c02240478cfe55ca01fc03f0eb100a62838e10801347fc004802927bd0026038819b0c1e4b140e681cb29a600543f08a990b3218ec03185b50b7a18ac313864d052e00242ff845302e6047403c804680c700143f0857a800b00cc031806b27be066c366800480d7001c00a406380660d643be807502d10166060865f02ad0136154801c808f00748d591ff15060de49b48a4d002e2b04b24815503690106020846308ca2fa2020caf508c22bca015c0730e7e1d0c4ac4025932a218401240218bee066a00ecb950082332c00f801d19b213a402386e10056338466080b709461af443a89151952323447783c7250a008464c846b19a627f400b93150aba0592015ccc1009a007466c80470e0a2e540208ccb003e28d4251850d19521f6c1c28059070e1cec00b802b0f0e1e248dc8c8d0d9e069c1b382eb063101665ca801f008e010466584a319521c1400e850d009a33642748cd3248e11b429d8c99245a4fb41bd404d8082) (q (ReplayFast.packedGroup 6 0x187c18780132c4202bc02382c88047009c026807104220bec00a836309c222ec17f93690036014c0118122802b02c4013400f88ca06ca001c46728c62464014400180024da400a4001800231b40018379001d00560008c6c801f00046368a99006a31da000c00101be00741cf813d028d0006007800118f5003e00e802d01810006000800f073e00740378a0313fe03040178b828003003c00e839f0182005c000939718f9003e63b84e1018200740078017009e228c408889f10422e0c15b84650029003e1cf800f00360004043400f801e00741cf809f011e341c0f793ab08ca227c4518ba11042204427080151815003e1b4806318f9000e5c1800323fe31f2001d369000631dc0fb92c5001d000e00b8c6b26d2007463b836f140627fc00180c0805f05d43e7846700da03944c1802f017602f43f8811318e1005600a8c70806b47fc63e800f818231ec01a800f007e016402f833101b100fe0078c6d08ce00d45128b82801f2a0c0074035801e2a0c037400f802e003c00e939718d9003e0078c7b006a2e0c50189ff18d60dbc0014035806a00fc02c80410a022582007c379078e31ec2be8067001e2e0a025c1f103da037a007c00f18d100e603980390096071421a40498ac610d2018cb990062038a00ac11703d20d6c00a400382b61f0c233854b000500c600e8ce318b601fc66e4003800604442ab4029855e198449f868880074ba4489882b03e2000c08a8a4a80430a84037401b811a026ca9685610b1e4f2401881cd0042006c0388039016a067c024835080434f240e681df011a00c43278561013654b431d87d92796007402680a50052018c0a783690ed601dc02a809d0cb600848c18ca0814b013432b80a4811b54b42b08435279610ac04680f681974ddc0404067803a03042338c76809b019c026409380ce024a035c06700d50076033801c8173019c0b4408980ce022201dc067007502de033816680f7019c03d40b580ce0572058c0670195029e0338574814b019c223404380ce010a04ec067027d02560338136811f019c5a0406f80ce0622034c06702150186033810680bf019c67e405980ce2e7a020c06719e500fe0338a56806b019c52a4033806646040088034806700cc038824d25b64214a96807322a61654256917c806b45e401a952d22a500d60198035230200fc24784a122e645f43528101007a5704704403f80ce44fc01a918125b642142ed803f04a20a9c86d403fa5b616548424035a27e06fc86d84a725b602c48424033a01601c40199179049a097ca969085006a454a019d52d006500d62548594806700cc459884920164b6c8428011121e4602019d15320164a3c008918080470b4c1c5401f81c6034c1b680dc802b13e40a540038a964ba4489894710562444446891d08ce1f141c88ba5299a056c04a872f112602743af869b040e029400180c88003000401a8062800300542b0800100ce0224a9686d320122e3200ac00100ce0224020801a800702f400a400180ce0004047801a8003019c038800100c61b4c0b48083003e062406d82b700760dfc1b18ca3007e13b49da8c9e8003018c1b484ff000201c400181e70c22007a000c071004615f427f80610002040c028806306d2267c2be800908c613fc36987050e9601bc07585390b06245445f83fb0792017c96d8150804715f4031836909fe118c8d780610002040c03880331842008c115805901720f440348c1a8007018c67c80710afa002423184ff0002040c03183690da61c143a580610c22014403780eb0a72160c48a88bf07f6000c3e7801e8007118c27f800300be3e5a037c57d0012018c1b486d301d614e42c189151226208441581430295018626e806300de01c470d806080df01bc03840818256006a037c0630106196c0008017070a25341b48611003a032c4298a61194d018e03886d30faa03ec066806280c30204037404980ce0122012c67b00c1006600c802480ef019c03b40538b5a014a04dc1870011022e033899880f7095c06e406f861a029a02ac06702a9014e2de806e80870484038403f8ff60c2201bc4890aed00d609680c48047119c5ed94628043033c8048f2d051e5172004c0670196006c0108067133218b4123800927be176430b825d02c10086011807100ce0b0c0108b6b000a00d408e845101ae4b6c08d40358046019c16195d9023e032c013402380e2019c0ac80cd000218ec0cc805301de042426e865b01060da408e8677006a010c00e80cb0496008a01ac07100ce05640cc8053070a0422007d2b1122a254c44085010f960cac0988fb3001e078c609400d81360032013c0712a5a002c033825f004e006c01a871d04ba182438c80050bb6055c3668311061e0aec217803700f500d62ed8035234e17d42db808105e9009e005825d04be093400d80672a5a00fc2ed82e5003600440068067006a469c2fb85f5068e309c2ca8235025221142db83a1112e1d2c0938373004e0cec0c58470807f1a9c12e812306220b9454c8160801754b400692db001601c4126825d003600fc2ca8235013620fc4238ceb109622c405a808b021a01542f88f33016e03fa086d2090966410a045cacf0116143a07fcff7251e447205bc10d013502d687a84b31fe100fe005807104ba093405a952d001a4b6c8cc90bb1fc641ac2e9928f1152) (ReplayFast.packedGroup 5 0x45c002400180e20004004800d001e009c028400f90fa063400c400d80020034028952d0ef10036004800110fa4b6c0178a3100ae2b3c110800e801300040048089001a014427c8060801b0024041804d00ba00ec04486090002183c0978323001a0c2c3ef80150dea0d8c04e80ed005601540424015803a012465184ed276a327c01e8c63009d003600e80090106013402e812f0112119400080b909fe4b6c00d4009800254b44568001003a003400a8023003e00bc5c882990011007e12d82e9040100561b192db172200ba006c00d04ba016a006c4f1005100060068001004a063400a8019809a010c010803f03ae00dc0bc827a80030034008803909ba54b4304860f0e361c8c0128089009a020c04e800102ca03d408c803b026200641b18061066a28ba00cc0b7011202e405889b101ba007c34b400d803a0034099887d003201a4044804d056e016402b8ca307be053200cc00d0266051c00e400d802200e426e952d003a1824307871b0e460064044804d01060274000816501ea0464113812f131a00ec2328145056e1f0c0988c93194a057c01680b906c60cd40068060805b0074232815318de24441e880c900a6026200cc01d00320004011c147025d0066011801106c600e4a9692db003a006465094d101cd008e391871b002200e426e80810052000402f805b00460d3c9a382fa805302c40a0801d0cc2214c65394d101c1009e03485030111009696d802c801f007402080250266119401480bf10220a440078b968003011c0004009aa5a00d41f78075004d0006004800080bf032c000405d81b6000202dc09300010166568800080af285c000405580ca0002029c3090001013e3c68000800b00141de404d84fe01ba024c7fb0001011e7e08000808b246c000404184fe03f201fd471000100f69bb8000806f03440004035800a41ea019c0051fcd00be0029080805b001483c4027800a41f2011c6770001008611b80008037001485b4019800a00dc17d4013817e030c0504009808a1bdc0638a40800b006ca96801d000a00e401e810f02c6031407880b3038a02c402d805700ba01e40048083004226148ff800100260abc54c8135000d002602d800902c600cc0408093229e3f0c00c80a32201008604180208037001406280390f1e235a00ac08900d200ec03d85030c09004e000801d02d601bc04a82af15060de406980171126145c0ea4005800a063400980090036022a009c16300e2084400982ff000a0974a968027003a02c4026810500364da4a48804901fa02a409d4013802a001400d80a6800b058c038952d0c1200543ef80230e3200440928005004e))) (q (ReplayFast.packedGroup 3 0x1c1c52580f9015604544008012800b000454c8369296e005c3f0870500060384b5491ff01a6038c39784f107c20cbc2e6801d00060384025872f0a96056c06f87cf0a5e02441f0891112262234415834b288a292c273807d022a200a001d2db0002000c0028a990021001604b8000800700740008385001a337423387cf1732001467180310a02538c0018045192100160008385001a2e641c1801706d2002400586b500d613c4002400d801e0034008c0b10466006a007c513001b00041c1801706f2002400586b505e201ac2788033022e2e4c4fe8b86801700043f089a50162091400d4009802200e4058800a800b) (q (ReplayFast.packedGroup 1 0x114330839501be038406a850100961f3c07480f3150647fc1e3801701c6034c09c83430a961cbc0ad832f13fa244448980ad012218fc41586db0dbe) (ReplayFast.packedGroup 0 0x326d20002001c071000200740018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38703 : (runProg 6 (evenMask 217) (s38703,get4 s38703 0) p38703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h86 h88 h90 h92 h100 h102 h104 h106 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38703 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7086 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4254 u22 22) u86 86),Z7770,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5084 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),Z6079,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,(R Z7210 u88 88),(R u1 Z206 1)⟩,⟨Z1130,Z4496,Z1130,Z1130⟩,⟨Z2122,(R (R Z5341 u22 22) u86 86),Z2122,Z2122⟩,⟨(R Z2880 u52 52),Z6262,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3739,(R Z7406 u88 88),(R u65 Z441 65)⟩,⟨Z1341,(R Z4761 u106 106),Z1341,Z1341⟩,⟨Z2261,Z5484,Z2261,Z2261⟩,⟨(R u127 Z3063 127),(R (R Z6466 u92 92) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,(R (R Z3988 u22 22) u86 86),(R Z7566 u88 88),Z691⟩,⟨Z1536,(R Z4935 u76 76),Z1536,Z1536⟩,⟨Z2475,(R Z5822 u106 106),Z2475,Z2475⟩,⟨Z3223,Z6655,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7117 u92 92),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7818 u104 104),Z917⟩,⟨(R u102 Z1960 102),Z5145,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2706 49),Z6130,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3617,Z7251,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z4634,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2147,(R (R (R Z5366 u22 22) u86 86) u106 106),Z2147,Z2147⟩,⟨(R u113 Z2940 113),Z6311,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3767,Z7485,(R Z484 u26 26)⟩,⟨Z1399,(R (R Z4798 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2319,Z5629,Z2319,Z2319⟩,⟨(R u116 Z3111 116),Z6510,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z715,(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7653 u92 92) u104 104),Z715⟩,⟨Z1617,(R Z4965 u76 76),Z1617,Z1617⟩,⟨(R u49 Z2512 49),(R Z5839 u106 106),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3245 63),Z6699,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7136,(R u68 (R u65 Z65 65) 68)⟩,⟨Z960,(R (R Z4312 u22 22) u86 86),Z960,Z960⟩,⟨Z2002,Z5189,Z2002,Z2002⟩,⟨(R Z2774 u38 38),Z6170,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3656,Z7286,(R u15 Z309 15)⟩,⟨Z1248,Z4682,Z1248,Z1248⟩,⟨Z2212,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2212,Z2212⟩,⟨(R Z2987 u26 26),(R Z6366 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),Z3832,(R (R Z7511 u88 88) u92 92),(R Z562 u76 76)⟩,⟨Z1457,Z4858,Z1457,Z1457⟩,⟨Z2354,(R Z5689 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6554,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4120 u76 76),(R Z7681 u92 92),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z5864,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z6953 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z7166,(R u65 Z128 65)⟩,⟨Z1023,Z4428,Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z5263,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2815 63),Z6214,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z375 u4 4),Z3703,(R Z7333 u92 92),(R Z375 u4 4)⟩,⟨(R u90 Z1319 90),Z4722,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2245,(R (R Z5416 u22 22) u86 86),Z2245,Z2245⟩,⟨(R u63 Z3024 63),(R Z6402 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3874,(R (R Z7539 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1495,Z4894,Z1495,Z1495⟩,⟨(R u102 Z2388 102),(R Z5737 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3201,Z6599,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z759 15),Z4170,Z7740,(R u15 Z759 15)⟩,⟨Z1808,(R Z5047 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6031,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z7043,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7091 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4264 u22 22) u86 86),(R Z7781 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z5090,Z1897,Z1897⟩,⟨(R u116 Z2682 116),Z6094,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3585,(R Z7227 u92 92),(R u65 Z225 65)⟩,⟨Z1141,Z4504,Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R (R Z5347 u22 22) u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2884 u52 52),Z6274,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R Z7425 u92 92),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z4768 u22 22) u86 86),Z1355,Z1355⟩,⟨(R (R Z2289 u100 100) u106 106),Z5506,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3084,(R Z6473 u92 92),Z3084,Z3084⟩⟩,⟨⟨Z696,Z4020,Z7596,Z696⟩,⟨(R u90 Z1545 90),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2479,Z5826,Z2479,Z2479⟩,⟨Z3227,Z6667,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R Z7121 u104 104),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4296 u22 22) u86 86),(R Z7826 u104 104),Z935⟩,⟨(R u102 Z1970 102),Z5168,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2731 113),Z6138,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z275,Z3632,Z7256,Z275⟩,⟨Z1189,Z4648,Z1189,Z1189⟩,⟨Z2151,(R (R Z5370 u22 22) u86 86),Z2151,Z2151⟩,⟨(R u113 Z2952 113),Z6331,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3810,(R (R Z7494 u88 88) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1403,Z4812,Z1403,Z1403⟩,⟨Z2329,(R Z5636 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3125 63),Z6519,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z719,(R Z4080 u76 76),(R Z7659 u92 92),Z719⟩,⟨Z1629,(R Z4986 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z5845 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6890,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7141,(R u65 Z69 65)⟩,⟨Z967,(R Z4344 u106 106),Z967,Z967⟩,⟨Z2022,(R (R Z5196 u22 22) u86 86),Z2022,Z2022⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6186 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3668,Z7296,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z4692,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,(R (R Z5404 u22 22) u86 86),Z2219,Z2219⟩,⟨(R Z2991 u26 26),(R (R Z6373 u88 88) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z581,Z3848,(R Z7522 u88 88),Z581⟩,⟨Z1469,Z4879,Z1469,Z1469⟩,⟨Z2361,Z5702,Z2361,Z2361⟩,⟨Z3175,Z6566,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4126 u22 22) u86 86),Z7696,(R u79 Z742 79)⟩,⟨Z1712,(R Z5030 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2540 113),Z5869,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),(R Z6973 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3542,Z7177,(R u68 Z179 68)⟩,⟨(R Z1046 u22 22),Z4450,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2054 u38 38),(R (R Z5314 u22 22) u86 86),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2837 127),Z6226,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u68 Z390 68),Z3713,(R Z7338 u92 92),(R u68 Z390 68)⟩,⟨(R u90 Z1323 90),(R Z4738 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2249,Z5435,Z2249,Z2249⟩,⟨(R u63 Z3035 63),(R Z6423 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z656 79),Z3879,(R (R Z7548 u88 88) u104 104),(R u79 Z656 79)⟩,⟨Z1500,Z4900,Z1500,Z1500⟩,⟨(R Z2397 u106 106),Z5745,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3211,Z6614,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z763 15),Z4178,Z7747,(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R Z5051 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2577 113),Z6042,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7106,(R u65 Z20 65)⟩,⟨Z864,(R (R Z4270 u22 22) u86 86),Z7789,Z864⟩,⟨(R u102 Z1905 102),Z5125,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2691 116),Z6103,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R Z7233 u92 92),(R u65 Z233 65)⟩,⟨Z1154,Z4534,Z1154,Z1154⟩,⟨Z2139,(R (R Z5351 u22 22) u86 86),Z2139,Z2139⟩,⟨(R (R Z2909 u88 88) u104 104),Z6290,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z460,Z3758,Z7439,Z460⟩,⟨Z1366,(R (R Z4788 u22 22) u86 86),Z1366,Z1366⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5601 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3094,(R Z6479 u92 92),Z3094,Z3094⟩⟩,⟨⟨Z704,Z4034,Z7629,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u104 104),Z5830,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3233 63),Z6675,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z7126,(R u1 Z41 1)⟩,⟨Z939,(R (R Z4300 u22 22) u86 86),Z7839,Z939⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5174 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3639,(R Z7265 u104 104),(R u102 Z286 102)⟩,⟨Z1199,(R Z4658 u106 106),Z1199,Z1199⟩,⟨Z2155,(R (R Z5392 u22 22) u86 86),Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6347,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3817,(R (R Z7502 u88 88) u92 92),(R u15 Z518 15)⟩,⟨Z1413,Z4838,Z1413,Z1413⟩,⟨Z2343,Z5648,Z2343,Z2343⟩,⟨(R u63 Z3136 63),Z6539,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z723,(R Z4098 u76 76),(R (R Z7668 u92 92) u104 104),Z723⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4990 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2528 113),Z5853,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6918 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7151,(R u1 Z100 1)⟩,⟨Z972,Z4354,Z972,Z972⟩,⟨(R Z2028 u104 104),(R (R Z5202 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2790,Z6198,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z340 79),Z3683,(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z4700,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2230,(R (R Z5408 u22 22) u86 86),Z2230,Z2230⟩,⟨Z3002,(R Z6382 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z590 u4 4),Z3858,(R Z7527 u88 88),(R Z590 u4 4)⟩,⟨Z1478,(R Z4884 u106 106),Z1478,Z1478⟩,⟨(R Z2370 u38 38),Z5726,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3188,(R Z6576 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),Z4140,Z7722,(R u79 Z747 79)⟩,⟨Z1765,(R Z5034 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z5903,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z6996,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3550,(R Z7188 u88 88),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1064,Z4458,Z1064,Z1064⟩,⟨Z2093,(R (R (R Z5320 u22 22) u86 86) u106 106),Z2093,Z2093⟩,⟨(R u127 Z2847 127),Z6234,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3721,(R Z7378 u104 104),(R u1 Z411 1)⟩,⟨(R u90 Z1333 90),(R Z4746 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u36 Z2253 36),Z5442,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3045 127),Z6434,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3883,(R Z7553 u88 88),(R u79 Z660 79)⟩,⟨Z1516,(R Z4908 u76 76),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5749,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z6634 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4190 u22 22) u86 86),Z7754,(R u15 Z767 15)⟩,⟨(R u36 Z1823 36),(R (R Z5073 u22 22) u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2610 49),Z6058,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z7061 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R (R Z7111 u92 92) u104 104),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R (R Z4284 u22 22) u86 86),Z7803,(R Z888 u26 26)⟩,⟨(R u102 Z1956 102),Z5135,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6114 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z244,Z3613,Z7243,Z244⟩,⟨Z1174,(R Z4622 u106 106),Z1174,Z1174⟩,⟨Z2143,(R (R Z5360 u22 22) u86 86),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6302 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z474,Z3762,(R Z7469 u104 104),Z474⟩,⟨(R Z1389 u92 92),(R (R Z4794 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2312,Z5606,Z2312,Z2312⟩,⟨(R u116 Z3099 116),Z6494,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z709,(R Z4052 u76 76),(R Z7646 u92 92),Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u104 104),Z5834,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3238 63),Z6686,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R Z7130 u104 104),(R u1 Z45 1)⟩,⟨Z949,(R (R Z4304 u22 22) u86 86),Z949,Z949⟩,⟨Z1978,Z5183,Z1978,Z1978⟩,⟨Z2750,Z6155,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3645,(R Z7276 u104 104),Z300⟩,⟨(R Z1203 u22 22),(R Z4672 u106 106),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2159,(R (R Z5396 u22 22) u86 86),Z2159,Z2159⟩,⟨Z2971,(R Z6358 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z551 79),Z3828,(R (R Z7506 u88 88) u92 92),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R Z4852 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2348,Z5659,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6547,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4108 u76 76),(R Z7676 u92 92),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5005 u76 76) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z5857,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3514,Z7158,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4360,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u36 Z2037 36),(R (R Z5206 u22 22) u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2801 u86 86),(R Z6206 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3694,(R Z7315 u88 88),(R u79 Z346 79)⟩,⟨Z1274,Z4712,Z1274,Z1274⟩,⟨Z2240,(R (R Z5412 u22 22) u86 86),Z2240,Z2240⟩,⟨(R Z3012 u106 106),(R Z6394 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z620 15),Z3864,(R (R Z7532 u88 88) u104 104),(R u15 Z620 15)⟩,⟨Z1482,(R Z4888 u106 106),Z1482,Z1482⟩,⟨Z2378,Z5730,Z2378,Z2378⟩,⟨Z3197,Z6584,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),Z4160,Z7735,(R u79 Z752 79)⟩,⟨(R u36 Z1773 36),(R (R Z5040 u76 76) u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5935,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u127 Z3293 127),(R Z7020 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3559,(R (R Z7203 u88 88) u92 92),(R u1 Z195 1)⟩,⟨(R Z1072 u86 86),Z4470,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R (R Z5324 u22 22) u86 86),Z2107,Z2107⟩,⟨Z2855,Z6250,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3729,(R Z7400 u88 88),(R u1 Z426 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4752 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u36 Z2257 36),(R Z5457 u106 106),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3056 127),(R Z6454 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z677,Z3980,(R Z7559 u88 88),Z677⟩,⟨(R u90 Z1527 90),(R Z4920 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R Z6647 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z788 79),Z4210,Z7761,(R u79 Z788 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u52 52),(R (R Z5080 u22 22) u86 86),(R (R u36 (R Z1843 u4 4) 36) u52 52),(R (R u36 (R Z1843 u4 4) 36) u52 52)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6067,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R (R Z7088 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4255 u22 22) u86 86),Z7775,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5085 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),Z6082,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3578,(R Z7211 u88 88),(R u1 Z212 1)⟩,⟨Z1133,Z4498,Z1133,Z1133⟩,⟨Z2125,(R (R Z5344 u22 22) u86 86),Z2125,Z2125⟩,⟨(R Z2881 u52 52),(R Z6266 u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,(R Z7407 u88 88),(R u65 Z446 65)⟩,⟨Z1343,Z4764,Z1343,Z1343⟩,⟨(R u36 Z2262 36),Z5502,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3068,(R (R Z6467 u92 92) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z693,Z3992,(R Z7573 u92 92),Z693⟩,⟨(R u90 Z1538 90),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2476,Z5823,Z2476,Z2476⟩,⟨Z3224,Z6658,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3436,Z7118,(R u65 Z29 65)⟩,⟨Z922,(R (R Z4290 u22 22) u86 86),(R Z7822 u104 104),Z922⟩,⟨(R u102 Z1967 102),Z5147,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2707 49),Z6131,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3618,Z7252,(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,Z4636,Z1181,Z1181⟩,⟨Z2148,(R (R Z5367 u22 22) u86 86),Z2148,Z2148⟩,⟨(R u113 Z2943 113),(R Z6323 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3769,(R (R Z7489 u88 88) u92 92),(R Z485 u26 26)⟩,⟨Z1400,Z4800,Z1400,Z1400⟩,⟨Z2326,Z5630,Z2326,Z2326⟩,⟨(R u116 Z3114 116),Z6511,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z716,(R Z4072 u76 76),(R Z7654 u92 92),Z716⟩,⟨Z1623,(R Z4980 u76 76),Z1623,Z1623⟩,⟨(R u49 Z2514 49),(R Z5841 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z6710,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R Z7138 u104 104),(R u65 Z66 65)⟩,⟨Z961,Z4318,Z961,Z961⟩,⟨Z2015,Z5191,Z2015,Z2015⟩,⟨(R (R Z2776 u22 22) u38 38),Z6174,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3661,Z7288,(R u15 Z314 15)⟩,⟨(R Z1256 u26 26),Z4684,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2214,(R (R (R Z5401 u22 22) u86 86) u106 106),Z2214,Z2214⟩,⟨(R Z2988 u26 26),(R Z6367 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z568,Z3842,(R Z7512 u88 88),Z568⟩,⟨Z1464,(R Z4876 u106 106),Z1464,Z1464⟩,⟨Z2355,(R Z5691 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3164 127),Z6555,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4122,(R Z7687 u92 92),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z5865,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z6954 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z7169,(R u65 Z129 65)⟩,⟨Z1037,Z4440,Z1037,Z1037⟩,⟨(R u36 Z2048 36),Z5266,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2824 63),Z6215,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z378 u4 4),Z3706,(R Z7334 u92 92),(R Z378 u4 4)⟩,⟨(R u90 Z1320 90),Z4728,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2246,(R (R Z5417 u22 22) u86 86),Z2246,Z2246⟩,⟨(R u63 Z3025 63),Z6406,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3875,(R Z7541 u88 88),(R u79 Z646 79)⟩,⟨Z1496,Z4896,Z1496,Z1496⟩,⟨(R u102 Z2389 102),Z5738,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3208,(R Z6603 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4172,Z7742,(R u15 Z760 15)⟩,⟨Z1809,(R Z5048 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6034,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R Z7046 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R Z7093 u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4266 u22 22) u86 86),Z7782,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z5101,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2684 116),Z6098,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3587,(R Z7228 u92 92),(R u65 Z226 65)⟩,⟨Z1142,Z4510,Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R (R Z5348 u22 22) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2885 u52 52),Z6275,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R (R Z7427 u92 92) u104 104),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z4784 u22 22) u86 86),Z1356,Z1356⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5587,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3087,(R Z6474 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z697,(R Z4024 u106 106),Z7604,Z697⟩,⟨(R Z1550 u86 86),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2492,Z5827,Z2492,Z2492⟩,⟨Z3228,Z6670,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7122,(R u65 Z34 65)⟩,⟨Z936,(R (R Z4297 u22 22) u86 86),(R Z7829 u104 104),Z936⟩,⟨(R (R u102 Z1971 102) u104 104),Z5169,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2732 113),(R Z6142 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3633,(R Z7258 u104 104),(R u102 Z277 102)⟩,⟨Z1190,(R Z4652 u106 106),Z1190,Z1190⟩,⟨Z2152,(R (R Z5371 u22 22) u86 86),Z2152,Z2152⟩,⟨(R u113 Z2953 113),Z6334,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z3813,(R Z7495 u88 88),Z512⟩,⟨Z1404,Z4827,Z1404,Z1404⟩,⟨Z2338,Z5643,Z2338,Z2338⟩,⟨(R u63 Z3126 63),Z6526,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z720,(R Z4090 u76 76),(R (R Z7660 u92 92) u104 104),Z720⟩,⟨Z1630,(R Z4987 u76 76),Z1630,Z1630⟩,⟨(R u113 Z2525 113),(R Z5846 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6896,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7144,(R u65 Z70 65)⟩,⟨Z969,Z4348,Z969,Z969⟩,⟨(R Z2024 u104 104),(R (R Z5197 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,Z6190,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3670,(R Z7300 u104 104),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z4694,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2223,(R (R Z5405 u22 22) u86 86),Z2223,Z2223⟩,⟨Z2992,(R (R Z6374 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z587 u4 4),Z3849,(R (R Z7524 u88 88) u104 104),(R Z587 u4 4)⟩,⟨Z1470,Z4880,Z1470,Z1470⟩,⟨Z2364,Z5704,Z2364,Z2364⟩,⟨Z3177,Z6567,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4127 u22 22) u86 86),(R Z7698 u104 104),(R u79 Z743 79)⟩,⟨(R u36 Z1727 36),(R Z5031 u76 76),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2541,Z5870,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3545,(R Z7181 u104 104),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1048 u22 22),Z4452,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R (R Z5315 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6227,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3716,(R Z7341 u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z4740 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u36 Z2250 36),(R Z5436 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3036 63),Z6426,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3880,(R (R Z7550 u88 88) u104 104),(R u79 Z657 79)⟩,⟨Z1503,Z4901,Z1503,Z1503⟩,⟨Z2401,Z5746,Z2401,Z2401⟩,⟨Z3212,Z6627,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z764 15),Z4186,(R Z7748 u104 104),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R Z5052 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R Z6046 u88 88),Z2594,Z2594⟩,⟨Z3318,Z7052,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7107 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4271 u22 22) u86 86),Z7793,(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z5126,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6106,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,(R Z7236 u92 92),(R u65 Z237 65)⟩,⟨Z1155,Z4538,Z1155,Z1155⟩,⟨Z2140,(R (R Z5352 u22 22) u86 86),Z2140,Z2140⟩,⟨Z2912,Z6291,Z2912,Z2912⟩⟩,⟨⟨Z463,Z3759,Z7448,Z463⟩,⟨Z1367,(R (R Z4791 u22 22) u86 86),Z1367,Z1367⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5603,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R Z3095 u52 52),(R Z6486 u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z705,Z4036,(R Z7638 u92 92),Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u104 104),Z5831,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3234 63),Z6682,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7127,(R u1 Z42 1)⟩,⟨Z940,(R (R Z4301 u22 22) u86 86),Z7845,Z940⟩,⟨(R u102 Z1975 102),(R Z5176 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2743 113),Z6150,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3641,Z7267,(R u102 Z288 102)⟩,⟨Z1200,(R Z4660 u106 106),Z1200,Z1200⟩,⟨Z2156,(R (R Z5393 u22 22) u86 86),Z2156,Z2156⟩,⟨Z2961,(R Z6350 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z3823,(R (R Z7503 u88 88) u92 92),(R u15 Z519 15)⟩,⟨Z1414,Z4845,Z1414,Z1414⟩,⟨Z2344,Z5650,Z2344,Z2344⟩,⟨(R u63 Z3139 63),(R Z6542 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4100 u76 76),(R (R Z7671 u92 92) u104 104),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),(R Z4991 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2529 113),Z5854,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R Z6925 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R Z7152 u104 104),(R u1 Z102 1)⟩,⟨Z975,Z4356,Z975,Z975⟩,⟨Z2029,(R (R Z5203 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u102 Z2791 102),Z6199,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3684,(R Z7312 u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z4702,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,(R (R Z5409 u22 22) u86 86),Z2236,Z2236⟩,⟨(R u90 Z3004 90),(R Z6383 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z591 u4 4),Z3860,(R Z7529 u88 88),(R Z591 u4 4)⟩,⟨Z1479,(R Z4885 u106 106),Z1479,Z1479⟩,⟨(R Z2372 u38 38),Z5727,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3194,Z6579,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),Z4142,Z7726,(R u79 Z748 79)⟩,⟨(R u36 Z1770 36),(R Z5035 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),(R Z5907 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R Z7002 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3553,(R Z7195 u104 104),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1069,Z4460,Z1069,Z1069⟩,⟨Z2096,(R (R Z5321 u22 22) u86 86),Z2096,Z2096⟩,⟨(R u127 Z2849 127),(R Z6238 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R Z7381 u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1334 90),(R Z4747 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2254,Z5451,Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6446,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,Z3885,(R Z7555 u88 88),Z669⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4909 u76 76),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5750,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R Z6635 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4191 u22 22) u86 86),Z7755,(R u15 Z768 15)⟩,⟨(R u36 Z1829 36),(R (R Z5075 u22 22) u86 86),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6062,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3322,Z7067,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R Z7112 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4285 u22 22) u86 86) u106 106),Z7804,(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1957 102),Z5140,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6118,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z247,Z3614,Z7246,Z247⟩,⟨(R Z1176 u88 88),(R Z4624 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,(R (R Z5361 u22 22) u86 86),Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6306,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3763,(R Z7472 u104 104),(R Z480 u26 26)⟩,⟨(R Z1390 u92 92),(R (R Z4795 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z5607,Z2313,Z2313⟩,⟨(R u116 Z3105 116),Z6495,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z710,(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7647 u92 92),Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4953 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z5835,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z6687,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z7131,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R (R Z4306 u22 22) u86 86),Z950,Z950⟩,⟨Z1980,Z5185,Z1980,Z1980⟩,⟨Z2753,Z6162,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z302 15),Z3651,(R Z7277 u104 104),(R u15 Z302 15)⟩,⟨(R Z1204 u22 22),Z4676,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2189,(R (R (R Z5397 u22 22) u86 86) u106 106),Z2189,Z2189⟩,⟨Z2976,(R Z6359 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z555 79),Z3829,(R (R Z7507 u88 88) u92 92),(R u79 Z555 79)⟩,⟨Z1447,Z4855,Z1447,Z1447⟩,⟨Z2349,Z5660,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6550,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4110 u76 76),(R Z7677 u92 92),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z5858,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z6950 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3517,Z7159,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 Z1000 116),Z4368,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2038,(R (R Z5207 u22 22) u86 86),Z2038,Z2038⟩,⟨Z2806,(R Z6207 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3697,(R Z7318 u88 88),Z353⟩,⟨Z1277,Z4714,Z1277,Z1277⟩,⟨Z2241,(R (R Z5413 u22 22) u86 86),Z2241,Z2241⟩,⟨Z3018,(R Z6395 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z3866,(R Z7533 u88 88),(R u15 Z621 15)⟩,⟨Z1483,Z4889,Z1483,Z1483⟩,⟨(R u102 Z2382 102),Z5731,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3198,Z6587,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),(R Z4162 u106 106),Z7736,(R u79 Z754 79)⟩,⟨(R u36 Z1774 36),(R Z5042 u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5939,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨(R u127 Z3294 127),(R Z7039 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3560,(R Z7205 u88 88),(R u1 Z199 1)⟩,⟨(R Z1074 u86 86),Z4484,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R (R Z5325 u22 22) u86 86),Z2108,Z2108⟩,⟨Z2859,Z6254,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R Z7402 u88 88),(R u65 Z434 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z4756,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2258,Z5460,Z2258,Z2258⟩,⟨(R u127 Z3057 127),(R Z6455 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,(R (R Z3985 u22 22) u86 86),(R Z7560 u88 88),Z688⟩,⟨Z1530,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R Z6650 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z792 79),Z4224,Z7762,(R u79 Z792 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u52 52),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R u36 (R Z1844 u4 4) 36) u52 52),(R (R u36 (R Z1844 u4 4) 36) u52 52)⟩,⟨(R u113 Z2632 113),Z6070,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R (R Z7083 u88 88) u92 92),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R Z7089 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4256 u22 22) u86 86),(R Z7776 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5086 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2678 116),Z6083,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3581,(R Z7213 u88 88),(R u1 Z213 1)⟩,⟨Z1135,Z4500,Z1135,Z1135⟩,⟨(R Z2130 u106 106),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2882 u52 52),(R Z6267 u104 104),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3742,Z7412,(R u65 Z447 65)⟩,⟨Z1345,Z4765,Z1345,Z1345⟩,⟨Z2265,Z5503,Z2265,Z2265⟩,⟨Z3071,(R Z6470 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z694,Z4000,(R Z7590 u104 104),Z694⟩,⟨(R u90 Z1539 90),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2477,Z5824,Z2477,Z2477⟩,⟨Z3225,Z6659,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z7119,(R u65 Z30 65)⟩,⟨Z923,(R (R Z4292 u22 22) u86 86),(R Z7823 u104 104),Z923⟩,⟨(R u102 Z1968 102),Z5166,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2719 49),Z6134,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3619,Z7253,(R (R Z272 u22 22) u38 38)⟩,⟨Z1187,Z4640,Z1187,Z1187⟩,⟨Z2149,(R (R Z5368 u22 22) u86 86),Z2149,Z2149⟩,⟨(R u113 Z2946 113),Z6326,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3773,(R Z7490 u88 88),(R u90 Z491 90)⟩,⟨Z1401,Z4809,Z1401,Z1401⟩,⟨Z2327,(R Z5633 u106 106),Z2327,Z2327⟩,⟨(R Z3120 u92 92),Z6514,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z717,(R Z4074 u76 76),(R Z7655 u92 92),Z717⟩,⟨Z1627,(R Z4983 u76 76),Z1627,Z1627⟩,⟨(R u49 Z2515 49),(R Z5843 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z6711,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7139,(R u65 Z67 65)⟩,⟨Z965,Z4320,Z965,Z965⟩,⟨Z2016,(R (R Z5193 u22 22) u86 86),Z2016,Z2016⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6178 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3665,Z7292,(R u15 Z317 15)⟩,⟨(R Z1257 u26 26),Z4686,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,(R (R (R Z5402 u22 22) u86 86) u106 106),Z2217,Z2217⟩,⟨(R Z2989 u26 26),(R Z6370 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z569,Z3845,(R Z7513 u88 88),Z569⟩,⟨Z1465,Z4877,Z1465,Z1465⟩,⟨Z2358,(R Z5692 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4124,(R Z7690 u104 104),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z5866,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6957 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7172,(R u65 Z130 65)⟩,⟨Z1038,(R Z4444 u106 106),Z1038,Z1038⟩,⟨(R u36 Z2049 36),Z5303,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2826 63),Z6218,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u4 4),Z3708,(R Z7335 u92 92),(R Z379 u4 4)⟩,⟨(R u90 Z1321 90),(R Z4733 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2247 36),Z5431,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3030 63),Z6410,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z647 79),Z3876,(R (R Z7546 u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1497,Z4897,Z1497,Z1497⟩,⟨Z2390,Z5739,Z2390,Z2390⟩,⟨Z3209,Z6610,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),Z4174,Z7743,(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5049 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2574 113),Z6035,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3299 127),Z7047,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7094 u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4268 u22 22) u86 86),Z7786,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z5115,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2686 116),Z6099,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R Z7229 u92 92),(R u65 Z227 65)⟩,⟨Z1151,Z4512,Z1151,Z1151⟩,⟨Z2137,(R (R Z5349 u22 22) u86 86),Z2137,Z2137⟩,⟨(R u116 Z2886 116),Z6278,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z455,Z3749,(R Z7429 u92 92),Z455⟩,⟨Z1362,(R (R Z4786 u22 22) u86 86),Z1362,Z1362⟩,⟨(R (R Z2291 u76 76) u106 106),Z5596,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3092 u52 52),(R Z6476 u92 92),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z702,Z4028,(R Z7617 u104 104),Z702⟩,⟨Z1553,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1553,Z1553⟩,⟨Z2493,Z5828,Z2493,Z2493⟩,⟨Z3229,Z6671,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z7123,Z35⟩,⟨Z937,(R (R Z4298 u22 22) u86 86),Z7833,Z937⟩,⟨(R (R u102 Z1972 102) u104 104),Z5170,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6143 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3635,Z7260,(R u102 Z282 102)⟩,⟨Z1191,(R Z4654 u106 106),Z1191,Z1191⟩,⟨Z2153,(R (R Z5372 u22 22) u86 86),Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6342,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3814,(R Z7496 u88 88),(R u15 Z513 15)⟩,⟨Z1411,Z4835,Z1411,Z1411⟩,⟨Z2339,Z5645,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6530,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z721,(R Z4092 u76 76),(R Z7662 u92 92),Z721⟩,⟨Z1631,(R Z4988 u76 76),Z1631,Z1631⟩,⟨(R u113 Z2526 113),(R Z5847 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6900,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7146,(R u65 Z71 65)⟩,⟨Z970,Z4350,Z970,Z970⟩,⟨(R Z2025 u104 104),(R (R Z5200 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2782 102),Z6194,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3680,(R (R Z7308 u88 88) u92 92),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z4696,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2224,(R (R Z5406 u22 22) u86 86),Z2224,Z2224⟩,⟨(R u90 Z2995 90),(R Z6378 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z588,Z3852,(R Z7525 u88 88),Z588⟩,⟨Z1471,Z4881,Z1471,Z1471⟩,⟨Z2367,Z5706,Z2367,Z2367⟩,⟨Z3182,Z6571,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4128 u22 22) u86 86),Z7707,(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),(R Z5032 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2546 49),Z5883,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z6977 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3546,Z7183,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1049,Z4454,Z1049,Z1049⟩,⟨Z2084,(R (R Z5316 u22 22) u86 86),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6230,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3718,(R Z7355 u104 104),Z406⟩,⟨(R u90 Z1331 90),(R Z4743 u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u36 Z2251 36),Z5439,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3037 63),Z6430,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3881,(R (R Z7551 u88 88) u104 104),(R u79 Z658 79)⟩,⟨Z1504,Z4902,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5747,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,(R Z6630 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z765 15),Z4188,(R Z7749 u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),(R Z5054 u76 76),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2607 49),Z6050,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3319,(R Z7054 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7108 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4272 u22 22) u86 86),Z7796,(R (R Z886 u22 22) u26 26)⟩,⟨Z1923,(R Z5131 u106 106),Z1923,Z1923⟩,⟨(R u116 Z2695 116),Z6107,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3598,(R Z7237 u92 92),(R u65 Z238 65)⟩,⟨Z1168,Z4542,Z1168,Z1168⟩,⟨Z2141,(R (R (R Z5356 u22 22) u86 86) u106 106),Z2141,Z2141⟩,⟨(R u49 Z2914 49),(R Z6294 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z470,Z3760,Z7452,Z470⟩,⟨Z1381,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1381,Z1381⟩,⟨Z2295,Z5604,Z2295,Z2295⟩,⟨(R Z3096 u52 52),(R Z6490 u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z707,Z4040,(R Z7643 u92 92),Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2503,Z5832,Z2503,Z2503⟩,⟨(R u63 Z3235 63),Z6683,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7128,(R u1 Z43 1)⟩,⟨Z941,(R (R Z4302 u22 22) u86 86),Z941,Z941⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5177 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2744 113),Z6151,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3642,(R Z7272 u104 104),(R u102 Z291 102)⟩,⟨Z1201,(R Z4664 u106 106),Z1201,Z1201⟩,⟨Z2157,(R (R Z5394 u22 22) u86 86),Z2157,Z2157⟩,⟨Z2965,(R (R Z6354 u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3826,(R (R Z7504 u88 88) u92 92),(R u15 Z531 15)⟩,⟨(R Z1416 u26 26),Z4848,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2345,Z5652,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6543 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4102 u76 76),(R (R Z7672 u92 92) u104 104),(R u15 Z727 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5001 u76 76),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2530 113),Z5855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6930,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7153 u104 104),(R u1 Z104 1)⟩,⟨Z981,Z4357,Z981,Z981⟩,⟨(R u36 Z2035 36),(R (R Z5204 u22 22) u86 86),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u102 Z2793 102),Z6202,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3686,(R (R Z7313 u88 88) u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z4708,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2237,(R (R Z5410 u22 22) u86 86),Z2237,Z2237⟩,⟨(R u90 Z3006 90),(R Z6386 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z618,Z3861,(R Z7530 u88 88),Z618⟩,⟨Z1480,(R Z4886 u106 106),Z1480,Z1480⟩,⟨(R u102 Z2376 102),Z5728,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3195,Z6582,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),Z4146,Z7729,(R u79 Z749 79)⟩,⟨(R u36 Z1771 36),(R (R Z5036 u76 76) u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2550 49),Z5915,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7004,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3555,Z7197,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1070 u86 86),Z4466,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,(R (R Z5322 u22 22) u86 86),Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6242,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3724,(R Z7382 u104 104),(R u1 Z415 1)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z4748 u76 76),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2255,Z5453,Z2255,Z2255⟩,⟨(R u127 Z3050 127),Z6447,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,Z3886,(R Z7556 u88 88),Z671⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4910 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5751,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,(R Z6636 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4192 u22 22) u86 86),Z7758,(R u79 Z786 79)⟩,⟨(R u36 (R Z1840 u4 4) 36),(R (R Z5076 u22 22) u86 86),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6063,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3323,Z7071,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7113 u92 92),(R u65 Z26 65)⟩,⟨(R u90 Z905 90),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7811,(R u90 Z905 90)⟩,⟨(R u102 Z1958 102),(R Z5141 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6122 u92 92),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z249,Z3615,Z7248,Z249⟩,⟨(R Z1177 u88 88),Z4628,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R (R Z5362 u22 22) u86 86),Z2145,Z2145⟩,⟨(R u49 Z2927 49),Z6308,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3764,(R Z7473 u104 104),(R Z482 u26 26)⟩,⟨(R Z1392 u92 92),(R (R Z4796 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2316,Z5626,Z2316,Z2316⟩,⟨(R u116 Z3108 116),(R Z6506 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z711,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7650 u92 92),Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4955 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),Z5837,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6694,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,Z7132,(R u68 (R u65 Z63 65) 68)⟩,⟨Z951,(R (R Z4308 u22 22) u86 86),Z951,Z951⟩,⟨Z1989,Z5186,Z1989,Z1989⟩,⟨Z2755,Z6166,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3652,Z7282,(R u15 Z305 15)⟩,⟨(R Z1208 u22 22),Z4678,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2191,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2191,Z2191⟩,⟨Z2977,(R Z6362 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),Z3830,(R (R Z7508 u88 88) u92 92),(R u79 Z556 79)⟩,⟨Z1452,Z4856,Z1452,Z1452⟩,⟨Z2351,Z5683,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6551,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4114 u76 76),(R Z7678 u92 92),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z5859,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z6951 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3521,Z7162,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4422,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2039,Z5236,Z2039,Z2039⟩,⟨(R u63 Z2811 63),Z6210,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z356,Z3699,Z7321,Z356⟩,⟨Z1280,Z4718,Z1280,Z1280⟩,⟨Z2242,(R (R Z5414 u22 22) u86 86),Z2242,Z2242⟩,⟨(R u63 Z3019 63),(R Z6398 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3868,(R Z7534 u88 88),(R u15 Z622 15)⟩,⟨Z1491,Z4890,Z1491,Z1491⟩,⟨(R u102 Z2383 102),(R Z5733 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,Z6595,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z757 79),(R Z4164 u106 106),Z7737,(R u79 Z757 79)⟩,⟨Z1783,(R Z5043 u76 76),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5951,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨(R u127 Z3295 127),(R Z7041 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3561,(R Z7206 u88 88),(R u1 Z200 1)⟩,⟨Z1075,Z4492,Z1075,Z1075⟩,⟨Z2109,(R (R Z5326 u22 22) u86 86),Z2109,Z2109⟩,⟨Z2874,Z6255,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z3735,(R (R Z7404 u88 88) u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1339 90),Z4757,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u36 Z2259 36),Z5461,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3061 127),(R Z6458 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,(R (R Z3986 u22 22) u86 86),(R Z7562 u88 88),Z689⟩,⟨(R u90 Z1532 90),(R Z4924 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2454,(R Z5820 u106 106),Z2454,Z2454⟩,⟨Z3221,(R Z6651 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z793 79),Z4250,Z7765,(R u79 Z793 79)⟩,⟨Z1871,(R (R Z5082 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R Z6075 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R Z7084 u88 88),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7090 u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4262 u22 22) u86 86),(R Z7777 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5087 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2680 116),Z6086,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3582,(R Z7214 u88 88),(R u65 Z221 65)⟩,⟨Z1136,Z4502,Z1136,Z1136⟩,⟨(R Z2131 u106 106),(R (R Z5346 u22 22) u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2883,Z6270,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z449 65),Z3743,(R Z7423 u92 92),(R u65 Z449 65)⟩,⟨Z1350,Z4767,Z1350,Z1350⟩,⟨Z2274,Z5505,Z2274,Z2274⟩,⟨Z3075,(R Z6471 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z695,Z4004,Z7592,Z695⟩,⟨Z1542,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1542,Z1542⟩,⟨Z2478,Z5825,Z2478,Z2478⟩,⟨Z3226,Z6666,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,Z7120,(R u65 Z31 65)⟩,⟨Z934,(R (R Z4294 u22 22) u86 86),(R Z7825 u104 104),Z934⟩,⟨(R u102 Z1969 102),Z5167,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2727 113),Z6135,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3620,Z7255,(R (R Z273 u22 22) u38 38)⟩,⟨Z1188,Z4642,Z1188,Z1188⟩,⟨Z2150,(R (R Z5369 u22 22) u86 86),Z2150,Z2150⟩,⟨(R u113 Z2947 113),Z6330,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3774,(R Z7491 u88 88),(R u90 Z502 90)⟩,⟨Z1402,Z4811,Z1402,Z1402⟩,⟨Z2328,(R Z5635 u106 106),Z2328,Z2328⟩,⟨Z3124,Z6518,Z3124,Z3124⟩⟩,⟨⟨Z718,(R Z4078 u76 76),(R Z7658 u92 92),Z718⟩,⟨Z1628,(R (R Z4984 u76 76) u106 106),Z1628,Z1628⟩,⟨(R u49 Z2518 49),(R Z5844 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R Z6887 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7140,(R u65 Z68 65)⟩,⟨Z966,Z4340,Z966,Z966⟩,⟨Z2019,(R (R Z5195 u22 22) u86 86),Z2019,Z2019⟩,⟨(R (R Z2778 u22 22) u38 38),Z6182,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3666,(R Z7295 u92 92),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z4688,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,(R (R Z5403 u22 22) u86 86),Z2218,Z2218⟩,⟨(R Z2990 u26 26),(R Z6371 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z577,Z3847,(R (R Z7515 u88 88) u104 104),Z577⟩,⟨Z1468,Z4878,Z1468,Z1468⟩,⟨Z2360,Z5699,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z6563,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4125 u22 22) u86 86),Z7692,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),Z5867,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),(R Z6972 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3540,(R Z7174 u88 88),(R u68 Z173 68)⟩,⟨(R Z1045 u22 22),Z4448,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2050,Z5305,Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z6225,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u68 Z380 68),Z3710,(R (R Z7336 u92 92) u104 104),(R u68 Z380 68)⟩,⟨(R u90 Z1322 90),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2248,Z5432,Z2248,Z2248⟩,⟨(R u63 Z3031 63),(R Z6422 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z648 79),Z3878,(R (R Z7547 u88 88) u104 104),(R u79 Z648 79)⟩,⟨Z1499,Z4898,Z1499,Z1499⟩,⟨(R u102 Z2394 102),Z5743,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3210,Z6611,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z762 15),Z4176,Z7744,(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5050 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),Z6038,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),Z7048,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z7101,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4269 u22 22) u86 86),Z7787,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5120 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2688 116),Z6102,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R (R Z7231 u92 92) u104 104),(R u65 Z232 65)⟩,⟨Z1153,(R Z4527 u106 106),Z1153,Z1153⟩,⟨Z2138,(R (R Z5350 u22 22) u86 86),Z2138,Z2138⟩,⟨(R u116 Z2896 116),Z6286,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z459,Z3756,(R Z7432 u92 92),Z459⟩,⟨Z1364,(R (R Z4787 u22 22) u86 86),Z1364,Z1364⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5597,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R Z3093 u52 52),(R Z6478 u92 92),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z703,Z4032,Z7622,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2496,Z5829,Z2496,Z2496⟩,⟨(R u63 Z3232 63),Z6674,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z7124,(R u1 Z40 1)⟩,⟨Z938,(R (R Z4299 u22 22) u86 86),Z7836,Z938⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5173 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2738 113),Z6146,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3637,Z7263,Z284⟩,⟨Z1192,(R Z4656 u106 106),Z1192,Z1192⟩,⟨Z2154,(R (R (R Z5390 u22 22) u86 86) u106 106),Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6346,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3816,(R (R Z7501 u88 88) u92 92),(R u15 Z517 15)⟩,⟨Z1412,Z4836,Z1412,Z1412⟩,⟨Z2342,Z5647,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6535,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z722,(R (R Z4096 u76 76) u106 106),(R (R Z7667 u92 92) u104 104),Z722⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z4989 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2527 113),(R Z5849 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z6903 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7147,Z88⟩,⟨Z971,Z4352,Z971,Z971⟩,⟨(R Z2027 u104 104),(R (R (R Z5201 u22 22) u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2787 102),Z6195,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3682,(R Z7309 u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z4698,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,(R (R Z5407 u22 22) u86 86),Z2229,Z2229⟩,⟨(R u90 Z2998 90),(R Z6379 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z589 u4 4),Z3854,(R Z7526 u88 88),(R Z589 u4 4)⟩,⟨Z1473,(R Z4883 u106 106),Z1473,Z1473⟩,⟨(R Z2369 u38 38),(R Z5725 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3186,(R Z6575 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z745 79),Z4138,(R Z7713 u104 104),(R u79 Z745 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5033 u76 76),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),Z5891,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z6992,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3547,Z7186,(R (R u68 Z190 68) u100 100)⟩,⟨Z1063,Z4456,Z1063,Z1063⟩,⟨Z2087,(R (R Z5319 u22 22) u86 86),Z2087,Z2087⟩,⟨(R u127 Z2846 127),Z6231,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,Z7357,(R u1 Z408 1)⟩,⟨(R u90 Z1332 90),(R (R Z4744 u76 76) u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2252,Z5440,Z2252,Z2252⟩,⟨Z3042,Z6431,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z659 79),Z3882,(R Z7552 u88 88),(R u79 Z659 79)⟩,⟨Z1510,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5748,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R Z6631 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4189 u22 22) u86 86),(R Z7753 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1820 36),(R (R Z5057 u22 22) u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2609 49),(R Z6054 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7109 u92 92),(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R (R Z4282 u22 22) u86 86),(R Z7802 u104 104),(R Z887 u22 22)⟩,⟨(R u102 Z1955 102),Z5134,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6110,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3602,(R Z7241 u104 104),(R u65 Z239 65)⟩,⟨Z1171,Z4550,Z1171,Z1171⟩,⟨Z2142,(R (R Z5359 u22 22) u86 86),Z2142,Z2142⟩,⟨(R u49 Z2917 49),Z6298,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z472,Z3761,(R Z7454 u104 104),Z472⟩,⟨(R Z1388 u92 92),(R (R Z4793 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z5605,Z2300,Z2300⟩,⟨(R Z3097 u52 52),(R Z6491 u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z708,Z4048,(R (R Z7645 u92 92) u104 104),Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),Z5833,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3237 63),Z6685,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7129,(R u1 Z44 1)⟩,⟨Z948,(R (R Z4303 u22 22) u86 86),Z948,Z948⟩,⟨Z1977,Z5178,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6154,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3644,(R Z7273 u104 104),(R Z294 u86 86)⟩,⟨Z1202,(R Z4668 u106 106),Z1202,Z1202⟩,⟨Z2158,(R (R Z5395 u22 22) u86 86),Z2158,Z2158⟩,⟨Z2966,(R (R Z6355 u88 88) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z3827,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),Z4851,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2347,(R Z5656 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6546,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4106 u76 76),(R Z7673 u92 92),(R u15 Z728 15)⟩,⟨Z1659,(R Z5004 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z5856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6944,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3512,(R Z7157 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z995 u4 4) u52 52),Z4359,(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R u36 Z2036 36),(R (R Z5205 u22 22) u86 86),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 Z2796 102),Z6203,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3690,(R Z7314 u88 88),(R u79 Z344 79)⟩,⟨Z1273,Z4710,Z1273,Z1273⟩,⟨Z2238,(R (R Z5411 u22 22) u86 86),Z2238,Z2238⟩,⟨(R u90 Z3009 90),(R Z6387 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z619 15),Z3863,(R Z7531 u88 88),(R u15 Z619 15)⟩,⟨Z1481,(R Z4887 u106 106),Z1481,Z1481⟩,⟨Z2377,Z5729,Z2377,Z2377⟩,⟨Z3196,Z6583,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),Z4158,(R Z7734 u104 104),(R u79 Z751 79)⟩,⟨(R u36 Z1772 36),(R (R Z5037 u76 76) u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2551 49),Z5931,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),(R Z7017 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3557,Z7200,Z194⟩,⟨(R Z1071 u86 86),Z4468,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2105,(R (R Z5323 u22 22) u86 86),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z6246 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3726,(R (R Z7399 u88 88) u92 92),(R u1 Z423 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z4749 u76 76),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u36 Z2256 36),Z5456,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3051 127),(R Z6450 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,Z3958,(R Z7557 u88 88),Z676⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4917 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R Z6639 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z787 79),Z4196,Z7759,(R u79 Z787 79)⟩,⟨(R (R u36 (R Z1842 u4 4) 36) u52 52),(R (R Z5077 u22 22) u86 86),(R (R u36 (R Z1842 u4 4) 36) u52 52),(R (R u36 (R Z1842 u4 4) 36) u52 52)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6066,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3324,(R Z7075 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7116 u92 92),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),(R (R (R Z4287 u22 22) u86 86) u106 106),Z7814,(R Z913 u86 86)⟩,⟨(R u102 Z1959 102),Z5144,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2700,Z6126,Z2700,Z2700⟩⟩,⟨⟨Z258,Z3616,(R Z7250 u104 104),Z258⟩,⟨(R Z1179 u88 88),Z4632,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R (R Z5365 u22 22) u86 86),Z2146,Z2146⟩,⟨(R u49 Z2932 49),Z6310,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3765,Z7478,(R Z483 u26 26)⟩,⟨Z1393,(R (R Z4797 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2318,Z5628,Z2318,Z2318⟩,⟨Z3109,(R Z6507 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z714,(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7651 u92 92),Z714⟩,⟨Z1606,(R Z4963 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R Z5838 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z6698,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,Z7133,(R u68 (R u65 Z64 65) 68)⟩,⟨Z952,(R (R Z4310 u22 22) u86 86),Z952,Z952⟩,⟨Z2001,Z5187,Z2001,Z2001⟩,⟨Z2764,Z6167,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3654,Z7285,(R u15 Z308 15)⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2211,(R (R (R Z5399 u22 22) u86 86) u106 106),Z2211,Z2211⟩,⟨Z2982,(R Z6363 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z557 79),Z3831,(R (R Z7510 u88 88) u92 92),(R u79 Z557 79)⟩,⟨Z1455,Z4857,Z1455,Z1455⟩,⟨Z2352,(R Z5688 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6552,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4116 u76 76),(R Z7680 u92 92),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5008 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z5863,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R (R Z6952 u88 88) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,Z7163,(R u65 Z127 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4426,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2040,Z5245,Z2040,Z2040⟩,⟨(R u63 Z2814 63),Z6211,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z369,Z3701,(R Z7332 u92 92),Z369⟩,⟨Z1287,Z4720,Z1287,Z1287⟩,⟨(R u36 Z2244 36),(R (R Z5415 u22 22) u86 86),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3023 63),(R Z6399 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3873,(R Z7537 u88 88),(R u15 Z634 15)⟩,⟨Z1494,Z4891,Z1494,Z1494⟩,⟨Z2384,(R Z5736 u106 106),Z2384,Z2384⟩,⟨Z3200,Z6597,Z3200,Z3200⟩⟩,⟨⟨Z758,Z4168,Z7739,Z758⟩,⟨Z1791,(R Z5045 u76 76),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6030,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨(R u127 Z3296 127),Z7042,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3572,(R (R Z7208 u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1129,Z4494,Z1129,Z1129⟩,⟨Z2121,(R (R Z5340 u22 22) u86 86),Z2121,Z2121⟩,⟨Z2875,Z6258,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3738,(R Z7405 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 Z1340 90) u92 92),Z4760,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u36 Z2260 36),Z5462,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3062 127),(R Z6459 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,(R (R Z3987 u22 22) u86 86),(R Z7563 u88 88),Z690⟩,⟨(R u90 Z1533 90),(R Z4926 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2465,(R Z5821 u106 106),Z2465,Z2465⟩,⟨Z3222,Z6654,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4253 u22 22) u86 86),Z7768,(R u79 Z794 79)⟩,⟨Z1891,(R (R Z5083 u22 22) u86 86),Z1891,Z1891⟩,⟨(R u113 Z2634 113),Z6078,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z7085 u88 88),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38703 ok38703)
