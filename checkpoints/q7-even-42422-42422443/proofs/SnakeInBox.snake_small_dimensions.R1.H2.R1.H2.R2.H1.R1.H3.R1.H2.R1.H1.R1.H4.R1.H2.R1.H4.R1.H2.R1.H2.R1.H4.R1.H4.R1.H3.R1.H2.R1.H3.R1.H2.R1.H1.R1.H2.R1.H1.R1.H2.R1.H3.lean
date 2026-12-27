import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s10786 : Store4 := (node (node (node (node (node (lf 2617319431) (lf 958547) (lf 12482723864) (lf 120952453562388)) (node (lf 1564827) (lf 6912794663) (lf 98967589650476) (lf 1564827)) (node (lf 105564794618000) (lf 2023663) (lf 136354072559706) (lf 105564794618000)) (node (lf 68723570860061) (lf 3490127) (lf 120952453234696) (lf 68723570860061))) (node (node (lf 11745239183) (lf 8120885273) (lf 98961147199512) (lf 93462515236900)) (node (lf 12953329809) (lf 1974385) (lf 138550143057966) (lf 12953329809)) (node (lf 64324987412501) (lf 17249018097) (lf 95662612480046) (lf 64324987412501)) (node (lf 1564859) (lf 3539313) (lf 120952453562376) (lf 1564859))) (node (node (lf 14362787991) (lf 6241869901) (lf 136347495530520) (lf 93465736970282)) (node (lf 102266259734699) (lf 17181909238) (lf 12482838586) (lf 102266259734699)) (node (lf 101717107957911) (lf 3490065) (lf 117653516157000) (lf 101717107957911)) (node (lf 14362984647) (lf 94567664025616) (lf 93461307228172) (lf 14362984647))) (node (node (lf 85837127663781805736280076) (lf 123709890977949) (lf 119857237147676) (lf 111058459885642)) (node (lf 11142328850567594852366) (lf 114852675792889672121417788) (lf 15033172040) (lf 11142328850567594852366)) (node (lf 136352328261814) (lf 3391803) (lf 105015708942356) (lf 136352328261814)) (node (lf 1695823) (lf 79169938063376) (lf 108858899480588) (lf 1695823)))) (node (node (node (lf 1188989885118226438) (lf 5839151175) (lf 14362001432) (lf 108858631045140)) (node (lf 2214830097) (lf 7315742795) (lf 117659287601196) (lf 2214830097)) (node (lf 1466419) (lf 8658067569) (lf 138554572243056) (lf 1466419)) (node (lf 35738221912093) (lf 3408225) (lf 4026826760) (lf 35738221912093))) (node (node (lf 1224988445433233416) (lf 991305) (lf 105557948629016) (lf 97864319909924)) (node (lf 319523) (lf 1657395039200706664) (lf 12080185396) (lf 319523)) (node (lf 31339638464533) (lf 17248952513) (lf 927840484519903284) (lf 31339638464533)) (node (lf 11806208975238779568160) (lf 3219847) (lf 945864778902454280) (lf 11806208975238779568160))) (node (node (lf 6107144219) (lf 51133398229021) (lf 1117015860944044056) (lf 909828286778523704)) (node (lf 1417261) (lf 17181909176) (lf 131953878499386) (lf 1417261)) (node (lf 9076653868811560468630) (lf 3490077) (lf 1117005965339246664) (lf 9076653868811560468630)) (node (lf 4899528713) (lf 9664266256) (lf 6979616780) (lf 4899528713))) (node (node (lf 120957017759898) (lf 794719) (lf 138548935098396) (lf 120957017759898)) (node (lf 16040452267) (lf 16980590812) (lf 13825065036) (lf 16040452267)) (node (lf 138001260109995) (lf 3440961) (lf 1342275592) (lf 138001260109995)) (node (lf 13893197967) (lf 1116971880478736400) (lf 101158828146708) (lf 13893197967)))) (node (node (node (lf 42333143965709) (lf 794711) (lf 16643981336) (lf 111057654333460)) (node (lf 4362346521) (lf 68726792233005) (lf 138550008840236) (lf 4362346521)) (node (lf 12483723443) (lf 8658034753) (lf 1080958476085690412) (lf 12483723443)) (node (lf 68723570810925) (lf 3211625) (lf 909828284765110280) (lf 68723570810925))) (node (node (lf 1187983) (lf 8120967193) (lf 117653516124184) (lf 6979813412)) (node (lf 10847144912192639614982) (lf 8389566517) (lf 131953475846196) (lf 10847144912192639614982)) (node (lf 64325524299813) (lf 3211529) (lf 864793387868880954) (lf 64325524299813)) (node (lf 11806492703664705568800) (lf 3383707) (lf 115455969345544) (lf 11806492703664705568800))) (node (node (lf 14698373275) (lf 6510321693) (lf 95667980976156) (lf 101162318364728)) (node (lf 33538124898317) (lf 8255135803) (lf 12885524544) (lf 33538124898317)) (node (lf 66524279136281) (lf 3227941) (lf 1117024657037197384) (lf 66524279136281)) (node (lf 99740291179273090748661770) (lf 123154966773776) (lf 891806189405683724) (lf 99740291179273090748661770))) (node (node (lf 270351) (lf 1827035) (lf 837755297430192156) (lf 270351)) (node (lf 16174669997) (lf 974959) (lf 16107044940) (lf 16174669997)) (node (lf 1126004372998013082) (lf 3547567) (lf 4026630152) (lf 1126004372998013082)) (node (lf 16174932113) (lf 864776894657298456) (lf 97860561813524) (lf 16174932113)))) (node (node (node (lf 9887797121271134789642) (lf 6510272585) (lf 963864884028997656) (lf 115455969345556)) (node (lf 6510092321) (lf 7584210991) (lf 11677564974) (lf 6510092321)) (node (lf 33538661834773) (lf 17249050873) (lf 9150593961442522431532) (lf 33538661834773)) (node (lf 516155) (lf 3408241) (lf 101162317971464) (lf 516155))) (node (node (lf 3556974613) (lf 121510733439179) (lf 136347495497752) (lf 7248609316)) (node (lf 1400875) (lf 2039929) (lf 123157516910646) (lf 1400875)) (node (lf 1482930) (lf 3326221) (lf 1008911876090298432) (lf 1482930)) (node (lf 614467) (lf 79169669234704) (lf 4026695692) (lf 614467))) (node (node (lf 51129237020685) (lf 6241755165) (lf 105563585773596) (lf 111057654333500)) (node (lf 59927477723173) (lf 138555311210682) (lf 138551351017536) (lf 59927477723173)) (node (lf 136902151184567) (lf 3506479) (lf 9150593984532266614870) (lf 136902151184567)) (node (lf 59928551710733) (lf 774698305577123856) (lf 101162854842380) (lf 59928551710733))) (node (node (lf 1319063) (lf 17248821469) (lf 85767007830044) (lf 1319063)) (node (lf 12953428113) (lf 2105567) (lf 138552290541646) (lf 12953428113)) (node (lf 68723839311931) (lf 3391821) (lf 6979420168) (lf 68723839311931)) (node (lf 16107815056) (lf 11543085080) (lf 101162854842388) (lf 16107815056))))) (node (node (node (node (lf 4764803079) (lf 679957) (lf 12885426200) (lf 6979813396)) (node (lf 1826971) (lf 66528037642313) (lf 105564659515436) (lf 1826971)) (node (lf 131954281660588) (lf 2023647) (lf 131956428636256) (lf 131954281660588)) (node (lf 35738221977645) (lf 3391835) (lf 7784792072) (lf 35738221977645))) (node (node (lf 13892722831) (lf 794697) (lf 864793387331960856) (lf 891806189405683748)) (node (lf 15100813457) (lf 1657386792662171752) (lf 100067638165556) (lf 15100813457)) (node (lf 33538930286629) (lf 17249018081) (lf 927837185985019950) (lf 33538930286629)) (node (lf 1564855) (lf 3252619) (lf 6979813384) (lf 1564855))) (node (node (lf 1677893641) (lf 8389369947) (lf 138546787221528) (lf 97864319991858)) (node (lf 11678351531) (lf 140754200477880) (lf 12482871354) (lf 11678351531)) (node (lf 135802102669491) (lf 3522833) (lf 131948912148552) (lf 135802102669491)) (node (lf 1687751) (lf 98965710602256) (lf 101158828146700) (lf 1687751))) (node (node (lf 85837127663780156267462668) (lf 139103322218653) (lf 123155772080156) (lf 115455969525842)) (node (lf 11142328850567594819598) (lf 140754468946140) (lf 16107044936) (lf 11142328850567594819598)) (node (lf 136352328261812) (lf 3350935) (lf 105015708942372) (lf 136352328261812)) (node (lf 12322920488879339945998) (lf 927820693310603280) (lf 7248609292) (lf 12322920488879339945998)))) (node (node (node (lf 1188989885655097350) (lf 135804116164807) (lf 14630469656) (lf 108858899480596)) (node (lf 4362346525) (lf 68727060930637) (lf 123156845821996) (lf 4362346525)) (node (lf 102816619602099) (lf 8658067553) (lf 138555109113976) (lf 102816619602099)) (node (lf 68723839311917) (lf 3473761) (lf 111055640756232) (lf 68723839311917))) (node (node (lf 1224996691971784716) (lf 598041) (lf 1135012667535654936) (lf 101159096746020)) (node (lf 160531650748450) (lf 1974511) (lf 12080218164) (lf 160531650748450)) (node (lf 64325255864357) (lf 17248821441) (lf 981883680853655604) (lf 64325255864357)) (node (lf 11806492703664705601592) (lf 3391869) (lf 108858899480584) (lf 11806492703664705601592))) (node (node (lf 6107389979) (lf 68725718605853) (lf 1117024657037197336) (lf 909828287583830072)) (node (lf 33538124898341) (lf 2056315) (lf 136351925076026) (lf 33538124898341)) (node (lf 1515577) (lf 3490079) (lf 1008923970718318664) (lf 1515577)) (node (lf 57729259986953) (lf 9664299024) (lf 7248052236) (lf 57729259986953))) (node (node (lf 14765236378) (lf 778331) (lf 774704902646890524) (lf 14765236378)) (node (lf 8781505959233624260750) (lf 17181941980) (lf 14362001484) (lf 8781505959233624260750)) (node (lf 138001260044443) (lf 3473729) (lf 2416017416) (lf 138001260044443)) (node (lf 16040714439) (lf 1134986279256653840) (lf 4026826772) (lf 16040714439)))) (node (node (node (lf 42334217707533) (lf 712777) (lf 16912449560) (lf 111057922768916)) (node (lf 6509830169) (lf 13429734148749316948012) (lf 98967723868206) (lf 6509830169)) (node (lf 12483739827) (lf 8657969249) (lf 1116987273641525292) (lf 12483739827)) (node (lf 68723570810909) (lf 3244397) (lf 945857082320945160) (lf 68723570810909))) (node (node (lf 1319057) (lf 8120770585) (lf 119852807815192) (lf 7248248868)) (node (lf 12215238823) (lf 16712130775) (lf 136351522422836) (lf 12215238823)) (node (lf 64325524299797) (lf 3293449) (lf 9150449853951027707962) (lf 64325524299797)) (node (lf 17248559289) (lf 702640708586242064) (lf 115456506216456) (lf 17248559289))) (node (node (lf 119859250954395) (lf 68725987057741) (lf 98966515908636) (lf 101162855235640)) (node (lf 59927477723179) (lf 16980599003) (lf 123158187999296) (lf 59927477723179)) (node (lf 66524816023577) (lf 3309861) (lf 1135039055815114824) (lf 66524816023577)) (node (lf 99740291233316286277107722) (lf 131951059927056) (lf 93465736462348) (lf 99740291233316286277107722))) (node (node (lf 221199) (lf 1827031) (lf 9150422815860589019164) (lf 221199)) (node (lf 12953444497) (lf 2105595) (lf 16643981388) (lf 12953444497)) (node (lf 35738222026805) (lf 3162439) (lf 108856348868616) (lf 35738222026805)) (node (lf 16175079569) (lf 85767007469592) (lf 97864319909908) (lf 16175079569)))) (node (node (node (lf 3154255887) (lf 6510272537) (lf 1008900880973791256) (lf 7785480212)) (node (lf 10805813393) (lf 7449731119) (lf 113261375242286) (lf 10805813393)) (node (lf 64325524299827) (lf 17249050865) (lf 9150666019036560490540) (lf 64325524299827)) (node (lf 516151) (lf 3457393) (lf 101162854842376) (lf 516151))) (node (node (lf 3557007381) (lf 138003542139091) (lf 138546787188760) (lf 828755797172748330)) (node (lf 32438747504683) (lf 8121131113) (lf 136351656640566) (lf 32438747504683)) (node (lf 1507509) (lf 3375377) (lf 1135012667535720512) (lf 1507509)) (node (lf 1630279) (lf 85771570872336) (lf 115454224007180) (lf 1630279))) (node (node (lf 51131384569877) (lf 8389369885) (lf 10469572636) (lf 7248609340)) (node (lf 59926403915789) (lf 68727329366077) (lf 622664) (lf 59926403915789)) (node (lf 136902151184565) (lf 3424565) (lf 9298276037806919712880) (lf 136902151184565)) (node (lf 59929625468941) (lf 783705504831881232) (lf 6979813388) (lf 59929625468941))) (node (node (lf 1319055) (lf 15101304993) (lf 1134992876326420508) (lf 1319055)) (node (lf 16174817453) (lf 2105535) (lf 123159664394326) (lf 16174817453)) (node (lf 33539064504365) (lf 3490125) (lf 7247855624) (lf 33539064504365)) (node (lf 14631485651) (lf 11677319192) (lf 108856349261844) (lf 14631485651))))) (node (node (node (node (lf 4765048839) (lf 7852417045) (lf 589848) (lf 7248248852)) (node (lf 8191210140627507527822) (lf 1621357445551800392) (lf 11543314476) (lf 8191210140627507527822)) (node (lf 131954281660560) (lf 2023615) (lf 136354475212896) (lf 131954281660560)) (node (lf 35738221977629) (lf 3490139) (lf 93461307228168) (lf 35738221977629))) (node (node (lf 13892968591) (lf 991329) (lf 102259413696536) (lf 93465736462372)) (node (lf 15101075617) (lf 1657395039200723052) (lf 102266661453876) (lf 15101075617)) (node (lf 33538930286613) (lf 17249018049) (lf 837768491569725492) (lf 33538930286613)) (node (lf 1564847) (lf 3449251) (lf 7248248840) (lf 1564847))) (node (node (lf 3825410057) (lf 6241869853) (lf 1008923970718318616) (lf 101162318004280)) (node (lf 12483657899) (lf 16712122552) (lf 113262180548666) (lf 12483657899)) (node (lf 9076653869361651925142) (lf 3391773) (lf 136347495530568) (lf 9076653869361651925142)) (node (lf 1753287) (lf 102264245534736) (lf 4026826764) (lf 1753287))) (node (node (lf 85837127663781805736230924) (lf 138553297944732) (lf 131951865233436) (lf 120953527664732)) (node (lf 11745452199) (lf 17181942010) (lf 16643981384) (lf 11745452199)) (node (lf 94905178124558541550600218) (lf 3375425) (lf 105014501474342) (lf 94905178124558541550600218)) (node (lf 12322920488879339913230) (lf 963849490866438160) (lf 7785480204) (lf 12322920488879339913230)))) (node (node (node (lf 5033271307) (lf 1108007568553951382) (lf 15033171992) (lf 108859436351508)) (node (lf 6509830173) (lf 68727060930605) (lf 131952938975276) (lf 6509830173)) (node (lf 102266796671155) (lf 8658067521) (lf 810742495758942252) (lf 102266796671155)) (node (lf 68723839311901) (lf 3490145) (lf 7248052232) (lf 68723839311901))) (node (node (lf 1224996691971784712) (lf 991257) (lf 5100863512) (lf 101162317971492)) (node (lf 1315079681447600162) (lf 2105585) (lf 113261777895476) (lf 1315079681447600162)) (node (lf 64325255864341) (lf 3187075) (lf 1008905279020531764) (lf 64325255864341)) (node (lf 96718788228421268288241696) (lf 3416479) (lf 945866977925742600) (lf 96718788228421268288241696))) (node (node (lf 12550643867) (lf 6510321741) (lf 1135039055815114776) (lf 945857084602859576)) (node (lf 24741897609229) (lf 8389615707) (lf 138550948364346) (lf 24741897609229)) (node (lf 35737953558553) (lf 3178789) (lf 1117010363385823304) (lf 35737953558553)) (node (lf 7047028745) (lf 117657408552976) (lf 828755793682972684) (lf 7047028745))) (node (node (lf 14765260957) (lf 778319) (lf 810733699665920028) (lf 14765260957)) (node (lf 12953444525) (lf 1056879) (lf 14630469708) (lf 12953444525)) (node (lf 855786745484361882) (lf 3506497) (lf 93461307031560) (lf 855786745484361882)) (node (lf 16175079631) (lf 10469212184) (lf 7248052244) (lf 16175079631)))) (node (node (node (lf 42334217805837) (lf 991319) (lf 810742494416699416) (lf 111058459639828)) (node (lf 4362346513) (lf 13429788191944845393964) (lf 102266258800686) (lf 4362346513)) (node (lf 1482805) (lf 8657969217) (lf 1135001672419442732) (lf 1482805)) (node (lf 68723570745373) (lf 3342701) (lf 990893079265738760) (lf 68723570745373))) (node (node (lf 29139004497941) (lf 104576584825608357357961242) (lf 123151745351704) (lf 7785119780)) (node (lf 1425575) (lf 16712130743) (lf 138550545711156) (lf 1425575)) (node (lf 64324987297813) (lf 3244301) (lf 1116994970222919738) (lf 64324987297813)) (node (lf 1153027620231119008) (lf 9663873040) (lf 120953527566344) (lf 1153027620231119008))) (node (node (lf 1286173) (lf 68725987057693) (lf 100066027552796) (lf 101162855268408)) (node (lf 59926403964941) (lf 16980598971) (lf 131954281152576) (lf 59926403964941)) (node (lf 106115288719541) (lf 3309863) (lf 1117024657037197388) (lf 106115288719541)) (node (lf 1687755) (lf 136349106503696) (lf 101159096745996) (lf 1687755))) (node (node (lf 86441664369572614215221262) (lf 1843297) (lf 864776895194464284) (lf 86441664369572614215221262)) (node (lf 16174817455) (lf 2105591) (lf 16912449612) (lf 16174817455)) (node (lf 35738222026797) (lf 3293511) (lf 115454223941640) (lf 35738222026797)) (node (lf 16107962574) (lf 1116978477548142616) (lf 101159096746004) (lf 16107962574)))) (node (node (node (lf 5301739535) (lf 8120885321) (lf 1116987273641295896) (lf 7785512980)) (node (lf 12953329821) (lf 16175194319) (lf 123156980039726) (lf 12953329821)) (node (lf 29140480991253) (lf 17249050849) (lf 9298276000423524368428) (lf 29140480991253)) (node (lf 516143) (lf 3482023) (lf 108856349261832) (lf 516143))) (node (node (lf 3691192343) (lf 121510733373595) (lf 123151745384472) (lf 93465736609834)) (node (lf 102816082665643) (lf 8121131065) (lf 138550679928886) (lf 102816082665643)) (node (lf 1499191) (lf 3408145) (lf 9298276011418640646208) (lf 1499191)) (node (lf 98531217785703672605851654) (lf 7084252365015470014480) (lf 6979485708) (lf 98531217785703672605851654))) (node (node (lf 51131384569869) (lf 68725718491165) (lf 10469605404) (lf 108858899759174)) (node (lf 59927477723149) (lf 114852675792889672658419804) (lf 13825065032) (lf 59927477723149)) (node (lf 105565532897460) (lf 3424567) (lf 105015708942344) (lf 105565532897460)) (node (lf 12249124504285601153036) (lf 810727102596153360) (lf 7248248844) (lf 12249124504285601153036))) (node (node (lf 1269911) (lf 1153045214564941984) (lf 1134992876326453276) (lf 1269911)) (node (lf 16174653585) (lf 2056439) (lf 136353804124246) (lf 16174653585)) (node (lf 33539064504349) (lf 3359055) (lf 4026695688) (lf 33539064504349)) (node (lf 1753299) (lf 12080021528) (lf 111055640952852) (lf 1753299))))) (node (node (node (node (lf 40133852274697) (lf 958485) (lf 622616) (lf 7785119764)) (node (lf 2214830105) (lf 1621361843598311496) (lf 11543347244) (lf 2214830105)) (node (lf 131954281644176) (lf 9445859000902036996286) (lf 138553498501216) (lf 131954281644176)) (node (lf 68723839311925) (lf 3318163) (lf 101158828146696) (lf 68723839311925))) (node (node (lf 1187857) (lf 794649) (lf 1135009369000722456) (lf 97860561813540)) (node (lf 303139) (lf 1657395039200723048) (lf 105565196386356) (lf 303139)) (node (lf 64325524332597) (lf 17248952545) (lf 864790089333997620) (lf 64325524332597)) (node (lf 1581121) (lf 3187075) (lf 7785119752) (lf 1581121))) (node (node (lf 3959660571) (lf 68725718605901) (lf 1117010363385823256) (lf 101162854875192)) (node (lf 12483674283) (lf 140754200477880) (lf 119859250413626) (lf 12483674283)) (node (lf 9076653869361651826838) (lf 3473693) (lf 138546787221576) (lf 9076653869361651826838)) (node (lf 7047028807) (lf 105562780467216) (lf 108856349065228) (lf 7047028807))) (node (node (lf 10738704538) (lf 138553499295900) (lf 136349911810076) (lf 7785513064)) (node (lf 11745452175) (lf 140754468946140) (lf 16912449608) (lf 11745452175)) (node (lf 102816351084699) (lf 3408193) (lf 105015709335608) (lf 102816351084699)) (node (lf 13893198023) (lf 981863889644355600) (lf 97859890610196) (lf 13893198023)))) (node (node (node (lf 24740957921293) (lf 1108007568553853078) (lf 16107044888) (lf 945866977925742612)) (node (lf 2214797329) (lf 62129722466349) (lf 136350985551916) (lf 2214797329)) (node (lf 12215287987) (lf 8658034801) (lf 94563100852268) (lf 12215287987)) (node (lf 33538661785629) (lf 3514795) (lf 93465736462344) (lf 33538661785629))) (node (node (lf 1224996691971768328) (lf 8120967241) (lf 113254932742168) (lf 101162854842404)) (node (lf 1368103) (lf 8389599349) (lf 119858847760436) (lf 1368103)) (node (lf 33538661720085) (lf 3219847) (lf 1135006070465953844) (lf 33538661720085)) (node (lf 11806492703664705601568) (lf 3539325) (lf 111057654333448) (lf 11806492703664705601568))) (node (node (lf 14698127515) (lf 8389402717) (lf 94568469331996) (lf 990893080876646456)) (node (lf 59926403964965) (lf 8389615675) (lf 12885491776) (lf 59926403964965)) (node (lf 66524816023607) (lf 3195173) (lf 1117015860944044104) (lf 66524816023607)) (node (lf 50033081294923) (lf 119856431841296) (lf 93462515236876) (lf 50033081294923))) (node (node (lf 270363) (lf 1843423) (lf 8855247889082935050268) (lf 270363)) (node (lf 11745468561) (lf 1007727) (lf 15033172044) (lf 11745468561)) (node (lf 1126004372998078618) (lf 3522881) (lf 101158827950088) (lf 1126004372998078618)) (node (lf 15101190289) (lf 837755296490422296) (lf 7784923156) (lf 15101190289)))) (node (node (node (lf 9887797121270329483274) (lf 712729) (lf 94562832187416) (lf 115455700910100)) (node (lf 6509830161) (lf 7584211023) (lf 11677532206) (lf 6509830161)) (node (lf 33538661834789) (lf 8657838145) (lf 1008900880974053420) (lf 33538661834789)) (node (lf 532543) (lf 3375473) (lf 101162049536008) (lf 532543))) (node (node (lf 1946361877) (lf 104576584825608357357895706) (lf 131948912115736) (lf 108858899480612)) (node (lf 1491111) (lf 16577650871) (lf 105565330604086) (lf 1491111)) (node (lf 93091568025198314593337364) (lf 3293453) (lf 9298276008120105762874) (lf 93091568025198314593337364)) (node (lf 581699) (lf 864770297587499024) (lf 7248609288) (lf 581699))) (node (node (lf 33537050976269) (lf 8389369933) (lf 102265050841116) (lf 108858631045180)) (node (lf 33538124849165) (lf 16846119099) (lf 136352327729216) (lf 33538124849165)) (node (lf 136901614297269) (lf 3359023) (lf 1135043453861691468) (lf 136901614297269)) (node (lf 1786059) (lf 138548129792016) (lf 101162317971468) (lf 1786059))) (node (node (lf 1319067) (lf 12987084341976450695200) (lf 9150449837458353291292) (lf 1319067)) (node (lf 16174669969) (lf 2105583) (lf 136353267253326) (lf 16174669969)) (node (lf 35738222026781) (lf 3162443) (lf 120952453169160) (lf 35738222026781)) (node (lf 15034073232) (lf 1134992876326060056) (lf 101162049536020) (lf 15034073232)))) (node (node (node (lf 5301985295) (lf 5839069209) (lf 98960878764056) (lf 828755793682972708)) (node (lf 15100813469) (lf 16040714415) (lf 136351119769646) (lf 15100813469)) (node (lf 64324987412517) (lf 17249050817) (lf 810743595270570030) (lf 64324987412517)) (node (lf 1581247) (lf 3506545) (lf 115454224334856) (lf 1581247))) (node (node (lf 14429905047) (lf 1810525) (lf 131948912148504) (lf 891806191956049962)) (node (lf 102266259734699) (lf 8121032761) (lf 105565599039546) (lf 102266259734699)) (node (lf 93696104730989123407757334) (lf 3457297) (lf 113254932774984) (lf 93696104730989123407757334)) (node (lf 98531217821732469624815622) (lf 702640711539064848) (lf 7784792076) (lf 98531217821732469624815622))) (node (node (lf 85837127663781805736280084) (lf 139103322218715) (lf 113260167282716) (lf 108859436630086)) (node (lf 1417386) (lf 114852675792889672658288700) (lf 14362001480) (lf 1417386)) (node (lf 136351858475188) (lf 3359035) (lf 105014500835348) (lf 136351858475188)) (node (lf 1495254456089550860) (lf 837748700360425488) (lf 108858631045132) (lf 1495254456089550860))) (node (node (lf 1269903) (lf 7047274567) (lf 9298275991627431346204) (lf 1269903)) (node (lf 16174817425) (lf 2056431) (lf 123159932829786) (lf 16174817425)) (node (lf 68723570860077) (lf 3408207) (lf 115454224007176) (lf 68723570860077)) (node (lf 1786067) (lf 12214255640) (lf 115454224334868) (lf 1786067))))))
set_option maxRecDepth 524288 in
private def p10786 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1600280a88553096c15442e185160b82136c091010e0ef2005c26d00151236116848c8a0b05f429843f580760fd210ac431042a10e2223c22b0452084c22344fd841e054210cc505043213f2246c2270456153a20ec04700e90896112841d044e146220cc2130831105e20b85130456107220bc22d0452105a20dc2830919089611682250835077e12b81de88d700442354149807e0522237c037007211ba17bc2f706020b02244c10b02710de6116822b0aa10bae12c81de83a716dc2d781d90af1002605581cb000600220a3c03f028d01be1bc836680cb0bac0e9406380c601bc03243918222052201ac4a9080a00d422d4375851a0a3c2a34371844e0dc21aac35506ea0e4210dc48b07f2086c2444491809a05ba241c09b00cd0c5e26c819508b109fe248844f031a120a0cbc17f032d05460a88316833b068413f4075833a01d20f1c01f03c509de045827680d3027c034420f856e083a2acc0bd02e10ece045809501220eca1fac03907e90c5e33484490cd2085c2ac4077862e01da2c7c0a5065609f211ec23d03ad159618c82c088f302741c94423881a084420443ad803e0eb21a3c1b1068e0daa1c7c38f05bd0e2e18e826307150bb612e801101120c240c682ed08f105c616b805102e10e6e0c6818108450b2618682cd07350a4e19082c684ff0c6c1644203819a163a100c203040106e614481d903720a4c00bc00d03b2005a100c66f04fe08042c1427f8ce6159413f82010bde185406d81d5015607841a6832d037a079c306427f8bda184c13f81d5069a078419681bd03ce182a2b2c565040218722b2c565040217ba2b2c1d90512003406d80ab069a0d4c1a88373066e0ddc0dc8017052715941494673840216fa13fc0ab01ae18120dcc00d051206e20dec27f0396000c0de467185aa0b92143c27f03960a1a0dcc1d9037119be10182010c3519b604584788cd7010c0054667862206c22d0c0db01550a1613f82848abf068c0cf81608167157c0d181a501650cc60d1819f00b909b619880aa80eb09b400f80748acb078401382a103f1157e2b2855e8b0300341a98337003115de0f381d48acb081c2b24199802e06641a8451d857612ca09fc1cb04fe000c09f44c98346067c0ae444d85320a92170c2cf05c10e8e1c281b08717027c13e42bd8716194415e866687170aec15f865486e30894111843886bf0a0c28542d1899214241d18464848f0a3c145851c82eb0a3c2264165861a0b34123839a8133068402680848097026405d817505a2012c1b8816506be0d9a0e8c089061200440e8426981120d041a482688337066c1c5802a8ad302f40b844bb806a021c02f408d811a066a107c03f041d08d6024823480d3013c130806888f306bc03083b186920db21d0c01d0055074614581d0872b011c0c083a086730ce41ca4295861a062c14a42e7863a0b5417341e3839e0a6c0f143ad853603821d5c32f069d0e9e169825f05cd0e960ca85dc83a3006c14c81d084ef063413b430b803600aa0cdc2550616066a1d1c04707430b3c0b2439d861a0e6e0d782e1071f0df41b34295812a004c14a438d800e00b2176c0730529079600f81e4816302bc0584295835e0e14015426b84d600aa13bc30d035d08de024824b059a08da056c0ad0529065e1678197053202ec1cb8357066a09dc07042a9806e017a151c2a905da0a8a1c3c315035d0e161a0836c86e30c5c0d7434787060a9a1a1c36f074109de039816484e3066c138839e81c70a6c071426b867e0d1a134c38d00c1074601582a506860e820dfc01d0059065e18483a680ef065c03b41b7834212ea02ec05d08f106b60cb81ac8363065c0d840e1833a03820cdc26904ed04fe0db81be8163066c09f40a9815202c2071c19d01c506e60dc81d08357065c0d541a9832e06a20dec1b7037908de135823683c709b40f1436f86e20dba1a1c371068501d61c7807486930e3c1a4437b871e0dea1c0c38f07010d8e1c7838486830e3c1a0433986c60ce219bc387066d0e0e1ce839a86b70e941ad437d875a0eaa1bcc3ad07050d861d6837886bf0eb41b0434b87620df219ac3b106bd06661d1833480eb0d2c03a41658332059211ac26b0469079613681e483a706e40e94391836e0e42075c1a501d5051e0d181468293068c0a4416d834205b2107c273041d05160d1814484fb09bc13e420d84e608321aec3a506b912ee05e816c896f0134033444585aa044a1ffc04700bd05461168225042a111202ec05d0806053c1ff405d82a6054425b405980b212ec02d805d0ad112ee2c080570aed01662be857100b2168223cc479082105be0d0816e88f3135c0a684ba86670e1c1994171834205c21d4c3e108f2003c28741b5833e0cac05281b4874f0a6414682a4835b0c340d642db85b60a521abc3b106ad0d161d683448727067c0da438d80e600aa03bc269013201dc13b836d04e30e3c1c64077813206c2036c27103420b5c183406b80d601dc0364391850200140df400980120cc61a783a906610b2616a8306858b0b2417a82c4815b0ddc1a840a7814e036c056437787460e4a175c377074e0d32106c2b7007e0832174c2e905e60baa1bac38706e90dce1d38376865b0cb41b9432f865e0e421c5c38b067f0e7419f41af832e06ba073c0e7018d19a611382250422111a055c0a70155) (ReplayFast.packedGroup 6 0x70c107844681cb173c10a404b81aa06d408080cb0096039402e8153028e111a14fc01500260eea012c29f004a03aa0c0c39d0525033621f828d0885012e0258181019a18b2111c107020200c4075404b8302012c1d541a5844e088c202419f833e069408040d581aa08ac111840c873b0acc139412d825a18aa0c0c5d50c56036c3224103873a14cc0c0853c81a7034c29d819308e90406080804102050fbe289865a8233139c26781790981034e0c3818508f5032e06980ca807700ec01c83f2822f046408b439d815211da03cc07d00f1084e115821308110c160b1815d06460bee15a82c085870c1417d82c2848f091c26d4307860e05721cdc43509dd0a4614884d486eb0a0c26542ef85de0e721a7c323058107ce0f984d885e70bf417982c0865f075c1b780c6862710040bc8412858f0e4c23242918506135a128c30d0a9501e603c8066828b05640a242398472075a05ac2b70169080e09781310bf1064602384ba830706440c141f38522104a0c8c4bf031a05dc266418388d2153c22c40a783b2029a07ec24d01f905ee2368527031a14ba07ec24f04a211f2020c04101fa07cc0b3c48b044e0fe2089c5a3038e167207fc2270a2d03de089813881ab101411384e081a30944126845c81970c4c06580d101ae1892066c0d70bad012e06c80db0ba901060b380f701aa01040f980ff05560c8410e80c9019a07c4189819105aa0b4c025817b030614c20f8c20301a607342a64167819203dc06140cd856a055c1634041808203fc06a815d0589010602080d503e61714108404183e2010410181c903860332020c0d501ee00c401980c9018206842e2813902ce010404241c18b8a070206ac1f30891033e2c280cf01aa1232067c5c3019e173218dc32507ed0c6618d82e4862f0acc020430786320872148c14d097905d61488174860707340e38572847716dc0e385aa8417005400983be83170b540c4c31905c904d618b8189031611a2096c647026a17d2090c12d0c6901961448064819b048410585e1019a18fa105c0cf01b617420b5c16b018d029e00680a68243171c31b80d50c45012e28685270a56147c292804b0a59045e08b81210bd507ae105823b03d60a1217cc09d096d0b7616e85110a1e0a2c28a42dd86ea150c1488552843b087416e419d843a067204cc21d01310a1610e8306810b087404242738846089c27d419986461702053c199014d09be1a7832f0509087617c826f04e60c0c160815084230874108822708610e4e1418466864b0e6c1f7817907e105161928393028910f6111822b087905be02882d7021e05ba0cdc00f03350d56184828b08990d16145834280c30d140304269802209a2130c297051e11ca090c6350242189a08dc253023500161aa8004810709842c740818102020a2e9c095036109c60ab82708553021c15443a7863a0e9a2e5c36d0351156e1c081e48a9700741d144d3803a134a28dc09508fd13c600e829489a70c441d1438f81ca040a0d5c30d071e06aa1a3c315068d0e4e03c83928407152c1014479863619c2017c0490492062401743ff812211fa1bfc32908f10b7e0c083fe84fb0c8c13e42af831a13c2140c30d0745077605c80de80bf022c024805e839f0b3418682de8107020c18340058502001208ec1e3039e0dfc1b081dc822f047408b411380ce013408940e3855e038a138c10b0289046e1458270823304640988116823304642f7811b0bcd046608c81330c5108c62778407046213ca25cc2b3056e057a18fc31f0ce1053e269814f09710e1618c82e505fa1592121c4850782001c1fc4149856e052208fc24307b1047608f8131026a17c208bc117023a04bc32141178c0e045c2f94071870a00a2017c0150cd900a60148071005d13c61868049049619b2170c30905c111be19280a10725032e2e580cb0ba50eae06e85c2848f13cc14184f08413091c28d82910ab5051615a81448033015c00c413f841204fa143c0ab07560a1a122c46f081d08d612282348b9f07fc10643af82aa06d21b7c05105ae05ba0d7c3af06de06ba2e2c3210b830acc160446b865a04fa16ec1a3056a0c1a121c01308d506561e1800707f901860448195001e0182071c2cd04860b7200fc01f01c50e8e04a83a300590b8e18c82e2854f0c3c1534391874600aa0c8c1910a4e062c29741918306064429d40b5807e02d41c8454f82f2115a25fc45909b2060425f426d811e09b20f2c29b03c9051e15b814683d707ac0e1448d81b6187a189c48d01a7034c189454d8c7215342f140d381ba034c06c85c086270c4c2e280cf0b9d0c4e06d854e80a7059c0294271862609c41524153899e13940a9840486870d0c23f44fb842e13ea20cc22b083116be267807709c1161631685d7019a18ea2a7c0d501ba18822a5c54b0a9d15b6268807709dd152e06a80db0b0913ae26784850312116a239c38706870d0c2394435842213aa10ec54b042e10d210cc219043a08bc27d455189ca08b4202454f8ada033c2b5454d819a1902101c57b04061632056c0db015914de216822d0a89085622382148a3302440a9847e8a27176c06d8630891b177431e80cd0c650a9e14182a6842b085411682170a9911261b8848d086a08a4224447f862a06c2239c31505490ef60898138815302a40bc818d08e502a623f81770a6d)) (q (ReplayFast.packedGroup 6 0x3ce05e810681bb12a42738187099d02ee0aa80b4816702cc16040b985560152059c2b3038902ae18185df039215e2054c57b0ad603642b8402985b214da013c01507860ff40478027096203d40a180fb0926120400d8029095a0a6c185833b06ae0d2c07081e3017202ec2578171094900a601381ed0961009e1c584b5002a0f0c145802706aa124c0768481002600a419e836103bd009e00a83c307fa0e7c1a08029090203b4249801b004e12a2014c01507860ff40098029000e12a2006c5ad0b6616c42bf8575001a167a050c095072102160be8190800300040f44075800207aa02ac001050900ee0008084804f023c1c640178b5e139c26d825309c1002e02a803700761082004c6030bd60024302857d004e18042dc85a100160d342fe832d0aee005c2fd82a1025a06f2013c5b90bd615f430280db0b420d341a98351065a0dcc19b8377037201d42fe40178afa17ac30285770bf6044c06d85b88013180c05080c9004e18142f5857d001202ac2fd83530aee0cdc2fe80170b71028605080270c0a15f42dc81d90bfa15dc2fd86030bd6036c00440a1890e16e430280db0bd501d62bb82390bf604fc2ff400181420b0c05080b3033e032419885630ace15842ae80ab00020d4c1998074814313240d081a307790206040826d024901e62da81cd0cc901d60e6866a809f03ec121400d83b2003200cc55f009d003606e8289001a0b6c19c8018806301ec03c401581520054018846e809315ac168858c806303cc0508015024600c40ac810f01f2045c24083fd095a032c251803d092602e403c83ad08a60d64043817b00ea1294024816f095d02a60c980158aa203e405480f30246070c11e811d0aa206cc0fa82a7073e0e5c1cc838106ae0df400a817f032e0eb40fb80bb08ba0be4261419788be0e2c17c84f9032e13120fbc3ad03c602e405d81f708ae020c26341f785f205c4230417f81e6114424c838b05f2128424a817f02e900562a881c3036604740fa80150466101a00ac551038603cc091823d036604740fa82a7073e0dec147801505d507d6079849f09e607d41478467054600540fb839e823b15440e181b3024603cc07c804104c2091c141828f09ee127c0fa811d072507d61c582f90a16065c265411d848e098400a811d0a0207d41d6835903ef0dec17541f5817202ec0b884ca83c3052c02541cb8bc6035c31c41c38082070c1bc8436838701041148379089506ce09180a68327056c237412383de112407c804b02b606cc0f7827309720b0208ac2250566086a05fc0ad022a081c05f41158aee197a05fc5770c1102b605681d9017d02b630882070cc1022608a83f6801f003c227812307810206043808901160eda032c08109b212d40c284688007000c2c1400b83b200342d080650512076406d80e9049602b2001c61d0b7e186c2f780db01560d341a9835106e60cdc1bb800303861832001c1cb0326000c00580ab050e0d34110846a838715dc0dc861483270364303417b810e10720bac25705c1050e02083c3002603ec24040e586020bf417a80e4823b092408e413381de012a096c1e103f1044e05581cb04dd02060408193031a129a040c453030e1162038c0710a35019e04080668203001c1e540e98b0202aa072c21d062d029e05381f4819b0a5c1a240a7808207da027c0a702ea120c02780e501d2055406640e982aa0404241804f00d6098c13c84170272032c0a180e902f50396053809b01ed03360ff8408814f11240538155019a0c7c1de40cd82ea010406684db05ba139c242845b002a0e92066c1ef0386033420b40a987e6123a053c161014e0e9c07240a782ea05840f781150296010409c810b025a010401380a9022615dc0538261026602e4065417581de037c07c81610912031a05fc5bd040e179203cc0bf00f20262066c04102ea033411982090aae0a342aa417585aa08ea066c04102ea010406642d5839a0b1e0e4865c831f0acc2b2417b82f60a12056c0ad0b4105ce16a831d05c905ae0c784a880ff01fc163818502e502060b58080825b116c26e84e3099e13ac242812d09b50b4606e8588858f141423a418f890a063c22d429181ba1722130c48f08361212101c4e30516139a0d6c1c7039a08042d4413385220b1c1af808b035a0d9419a82d1072a0dd2089c113039a072432b40a78cb2196c31880a70bb504b604582608257140c277828b0a0d04a61e583d305160f5a093c06d02860dba092c3b307e103f607e83250a0d029e06d80a68247004424341218252048c09281210bd5049609381250bdd04a609682030c5e04cc2f441238252048c0958606854b0c3c152407f8a4a149c0bb846c80f701fc03d806682e705cc238423d85320a5c24d41e9847a07a2211c17903550d7e1af85088207040c12d825909e9040e234825708b902a6081822d015110260b0820d02a11006008802887ef043c08b43a982d2031a192c25b08c5082e27a825b08b9066e04b819a823f0ea4105811e85b308ac114844083d307a4042429f87ae0f1c0bc83c482f705a416c400f853e117400783ca81a7034c0bd431b89be085c20243138626100a081c325063610ac0bb8426815302a4081404b858a012a1f9c23307f10aee32482bb0c95012e20b82c500950eae1d5855087ab0f5411683b4875708ac1148410873b) (ReplayFast.packedGroup 6 0x165411c809c80b308fc0ed8058810f139c22d82ed099d002e005845c810b0ab405c4005800a057a040c0ad058e16da00ac0150259009600a802480630054018407f802a04a203cc015053d01d600a83d480df0054080406d802a090a033c0150781018600a83cc80a300541e5404f802a0eea020c015078d00fe00a83c4807300541f0402f802a0f42016c015076900ae00a83d6804700541e740098012081c2d3401f802a041a00ec0df07520cba00dc01b0276006c18f8086803703ec07a831f06320bcc025815f01760852002c01f03da00740da8159000a022c2a44005803a007c0da81590a6e101400a83c9003a007c0da815901ea07b409e801b011e023424b8023000a00540158013009d008e047802d000b0cec1ab834b0009007600e84ce804300541e4845b09c20184242401f803e0784010401f81f6007a010c01d099e008c010837f02a2083419480f5055602ec09381fe804700840ac837e8043007c07d801f0892056419480150042090c06780f50556087406081690289008600f844902b2005408f856e803f007421482270a71007602084e1034e005400e8081003e052c0f6802f004601e4010833f06d606a433380d302ae0232010c02108b5008e01781ed034e005400e8081003e052c011815708b600e40d4836d068200fc0108100807f10040374039831601fa011c01d08b6007c0a581ed005e008c00e80d10071008e00a8101004614fa01cc01f034e00bc00a801d0102052c01c80f302ee14d4116842480730c9c1738075042900be0f681a7002a0074040801f02960efc1f083e3007200fc1f483110cce0db41c083a707ce00bc0f18120807f0ee40a581a7056a055c1ee818503520db41a482ab023a067416983df07ce0924042403987c20ee41df832707d609dc12e836d007e0d241f38039056a055c1ee808507be0aac0364039877208b41f4401d8082138400f814b002a0c9c0f6838b013e017403c8039011a0c44273801d07460a5412180df055603c40288066803b01740f6801d09b900e600f814b03da0e2c02e807902ae00e203cc015020201a629f82510a8d00e604a838b034e00e421d841f030e0ac412b8069022d00e61c58039061a139a01cc1ed00720054096854b0a5100e61c584e7030e02540d8836906b6095c01c82b1026e04d40d5810905961244260405d802a0f2200fc041034e04f400a805d0572054c27081ed01320ee41f180910cce007c03c83da803f0d941ab8015003e02bc110814707c9026600a831103da069c15c815301320e8c0808311034e0ae40a983a3002a02840098243012a199c1b2835706da0e04078840509ba125c002c221000902660f6801d011708b4217407981e2012a037c1bf0a7d008601084dc80bb023414982b500a30adc10a4041808209d41b8818f0421010613a8449056a01040a582928083139c12780768057006c015403f81160abc037818d03b20b22019c01503f1008e2698544804300441d0401b803600742914019820a0056010801500ba0bcc17b8033023a05740a58019014e008c0208273007e014404d8099016a04440778149002e0e3c0f88166806700cc02e802102ae03dc028c0210296005400c805d04e6063c00b804104ce03f403c80510ad901760bd802080a305bc145812b00ee1362010c019058a112200cc019014600540f78051073a017200cc041003205bc01080a301ae165c14180510119035e0e681c9017e194200cc0a3003200540f78041080e13440b784e901ae1262051c55100a30084162400583ca001400f402182f60664109831a803303bc025817b0032028c02080ef002a0084099822304fa0c8c17982c101ca031401d84b700a206241324133814604cc0be827d02f505f6099827902f60bec05b417b802a05ea00cc01502660c1417b801882f700640b14171851601ca0b5c413030e0ff20aac50d0456105208bc43b0866048c21440e18036174c0708364821b040c2d740f384d2172a04ec2010b25021e0aa83bc80c7006c1404031890a136c26783c909ce13c426e402782b6009a012c0f30049003e0b78027008207b42c780fb001e018c0b5803080c707b40e080aa806308fc1e4840508b600d426e84db010e004400e8062804f05bc07d8027013a03d40b380310195009e04e84b7004e06d40ac810d022d009e01384aa80c30954030416f89c608ac20740e186ae07740704143857a04fe162808c826b0b3c2114103820604d41c5823f049a090427f82d305c6112209ac2570263104c11584e68207040c068c25901a2118c12083a708c101be13b806f046d016e0ec805a81130bec044408d89ca08ac208407385de11ca030c19b011a01cc0308388825f103c2088283080904b60ca84a8824b09dc0c683b10551036e026810b036d035e14c809107fe0d1c1b681c70ab502a61628028809302a402480db01ae1692031c26b00c5048e18681af039d036610184da80d70fbc0e580d905210166035805908b9040626d8101080d04861ec80f107b5000e0978131000504761838162822704d413f40e98826103c145840680eb083c106807503fd016e06d80e88087043c021864f0c8e016c2ec806b08ba076c32a40438b36194c32a810f039a010c162842d087208043268239057607642ec410f8006048409d85f7058a147207cc0f50185))) (q (q (ReplayFast.packedGroup 5 0x102a014c097012600b2013c00f004e1274000808d045a0fea013c22707f5007e13b836d06c60d240c6825b059a048c02f82050469006e201822b099d005600a82b907550056046802500020352009c40700420fe400a82b9051e00b4009801f0bc5005604681a5000a0004206400d809a15a406d80bd05fe01ec05b80ea801312a411583fc800306d42c7800902b60294195820103320d3c07281fd0112000400a800c8017006c0b9800b02720e1401482e904be09ec1c58005004e037a014c00b063a0ebc09c844505c9009e013805301ce050401d401b8276002e174825f063a0e2c014800b006a08040eb81ff003606b4040401b806a006c0dd80b3005e0a0c05f8662805300a4174825f0402075c0ff860f0b76076430c402985d2097c2038029033207ec100857f0c2e085c0e68540805f0fd42594027818e03b40b0402581920012001c00300490086001816e803f000c097401d8006036200dc0030489006600180e8802f000c03f400f80060062004c0030065001600f8003805e000c0a583ab02b600240f6800501e20e140078017092e137426784e705360c34070401787561714109400f801e0eaa002c3ab000a003e02e802d043e17140304005875600240f68005001e17140e080ab00261062007c003005e0eac0ad800903da0e140184009875617141394005801208c40048005080e03fc001802f02b61344004806f029603c41c2843d0a8e00e40318520801301bc2038003005e052c0f6802902b613441c2822b00d200e2002c06f0091000e0018407008203ec03780490456143a001c02f00820a8400d8003009201ac0e6800f0009000e02080fb002e01b400e80090006055200dc04101f60ca400d81150582089200dc04101f600bc00d82a1009201ac0e6800509ce009c0104041805e05740b1832105f500be054802f021e081c021402f805e010402281cd0809010600b80ad028500be00b81d3057e04fa00ec05b0b19005e00b81d503da012c07d801d0152010402b81e703020864046820f045e053a00ec1d5002e012c07d81ed0152040c2d782c502a5005e0178017056607540f68272802f00bc00b80f10642075414e801d00a9005e01781d5064207b400b8115058101060e681c9017e0162017c1d503ce00bc07d81ed011500be0ea81ed044a005e06580c9018603d402081d5019203140eb82d703da15dc042807701160acc23c8017005e0e6a045c4fd02c101de054802f0219010606481e0805f032408181f103aa15dc0f680f9005e004c055402f808201dc017405b8ad607642c54059839215dc32e40578b32161c004856f021e015c02d859100b2) (ReplayFast.packedGroup 4 0x1e012801b002602440018005090e1174010838706da0d240078007006e017c16f84ed0ab2130a003c01b0026024400180050016082a002c021020605c2001c00f000a004c00d8091001600840328183022602f400c8007031a117422a828b029a00f41a1847f019a0bc41b4845f06ba02c40014007800a002c03281830226003c05e8019001a006c009802108d213d40f9801100e2001c2734017820609a2006c02500ce002c015801300360244010800f001a0e1c1b3837d002e00fc0ba8050802f00ac2ac8051002e0594011400d8016006c00e800f004a019c0158187001a01e200ec00f0026006c005802b009e02440128067024a007c023801c800b001403a400d801a002200ec0230ab200fa002c029000a02340108013003608cc00584e70a320dac1c18091062a007426d844d0206009c0398119001a0372014c02100260234119800b010e136a00cc10b04e201f40b6400b801600c200ac0150909004e06a8013003203b401440198026002c00d8019062605ac2098021005a101c1768032803300b404a841300420064203810300e500ce1f6802f801a003a014c02f005200c61c2844880530084017840d0052009c14c84130236101a017c407005a0004005802700420064209808d05320a940e8830907320fb41be808301c6)) (q (ReplayFast.packedGroup 1 0x136a001c01b000e061c00481790006002c00a802f0981002e1158012800f002c0984003801a004c00d809100160084001838706da001c234801709e9) (ReplayFast.packedGroup 0 0xc06a80010755000e009801b0122001c00180050456))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10786 : (runProg 5 (evenMask 217) (s10786,get4 s10786 0) p10786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u114 := (R (R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102) u106 106)
  have u66 := (R (R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102) u106 106)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have good : Claims4 f s10786 := ⟨⟨⟨⟨⟨(R u1 Z91 1),(R u44 (R u42 Z2139 42) 44),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z7124 u74 74) u94 94)⟩,⟨(R u79 Z749 79),(R u49 Z2610 49),(R (R Z5194 u20 20) u84 84),(R u79 Z749 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R u127 Z3257 127),(R (R Z5305 u20 20) u84 84),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z1510,Z3686,(R (R Z6744 u68 68) u74 74),Z1510⟩⟩,⟨⟨(R u79 Z334 79),(R u44 Z2252 44),(R (R Z4970 u76 76) u102 102),(R (R Z7191 u82 82) u94 94)⟩,⟨(R u79 Z792 79),Z2859,(R (R Z5221 u20 20) u84 84),(R u79 Z792 79)⟩,⟨Z1298,(R u127 Z3295 127),(R (R Z5464 u100 100) u102 102),Z1298⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3832,(R (R Z6835 u68 68) u94 94),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u42 Z2353 42),(R (R Z5027 u76 76) u102 102),(R (R Z7486 u116 116) u118 118)⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z5248 u20 20) u84 84) u100 100),(R (R Z1071 u81 81) u117 117)⟩,⟨Z1370,Z3397,(R (R Z5755 u100 100) u102 102),Z1370⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R Z4768 u20 20) u84 84),(R (R Z6902 u70 70) u82 82),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩⟩,⟨⟨Z695,Z2378,(R (R Z5068 u20 20) u84 84),(R (R Z7816 u116 116) u122 122)⟩,⟨(R Z1153 u24 24),Z3201,(R (R (R Z5273 u20 20) u84 84) u100 100),(R Z1153 u24 24)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3591,(R Z6122 u74 74),(R (R Z1445 u76 76) u84 84)⟩,⟨Z1977,(R (R Z4859 u100 100) u102 102),(R (R Z7007 u70 70) u118 118),Z1977⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R u44 Z2191 44),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z7142 u74 74) u116 116)⟩,⟨(R u15 Z760 15),(R u49 Z2706 49),(R (R Z5202 u20 20) u84 84),(R u15 Z760 15)⟩,⟨Z1235,(R u63 Z3266 63),(R (R Z5311 u20 20) u84 84),Z1235⟩,⟨Z1514,Z3759,(R (R (R Z6753 u68 68) u82 82) u94 94),Z1514⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u44 (R u42 Z2256 42) 44),(R (R Z5002 u76 76) u100 100),(R (R Z7226 u82 82) u122 122)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2885 u24 24) u40 40),(R (R (R Z5225 u20 20) u84 84) u100 100),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1302,(R u127 Z3299 127),(R Z5543 u100 100),Z1302⟩,⟨(R Z1627 u24 24),Z3868,(R Z6850 u68 68),(R Z1627 u24 24)⟩⟩,⟨⟨(R u15 Z622 15),Z2357,(R Z5052 u76 76),(R Z7664 u116 116)⟩,⟨Z1076,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z5255 u20 20) u84 84),Z1076⟩,⟨Z1393,Z3456,(R Z5766 u100 100),Z1393⟩,⟨(R u44 Z1827 44),(R (R (R Z4774 u20 20) u84 84) u100 100),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u44 Z1827 44)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R u63 (R u15 Z2411 15) 63),(R (R Z5072 u20 20) u84 84),(R (R Z721 u70 70) u94 94)⟩,⟨(R u88 Z1159 88),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u88 Z1159 88)⟩,⟨Z1491,Z3616,(R (R (R Z6713 u68 68) u70 70) u74 74),Z1491⟩,⟨(R u104 Z2007 104),(R Z4866 u100 100),(R (R Z7041 u74 74) u82 82),(R u104 Z2007 104)⟩⟩⟩,⟨⟨⟨Z262,(R u44 (R u42 Z2243 42) 44),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z7149 u74 74) u116 116)⟩,⟨(R u15 Z764 15),Z2773,(R (R Z5207 u20 20) u84 84),(R u15 Z764 15)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),(R u63 Z3271 63),(R Z5379 u100 100),(R (R (R Z1286 u73 73) u81 81) u121 121)⟩,⟨Z1518,Z3794,(R Z6821 u68 68),Z1518⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R u44 Z2261 44),(R (R Z5015 u76 76) u100 100),(R (R (R Z7245 u82 82) u94 94) u116 116)⟩,⟨(R Z941 u20 20),(R u42 Z2984 42),(R (R Z5232 u20 20) u84 84),(R Z941 u20 20)⟩,⟨Z1306,Z3352,(R Z5653 u100 100),Z1306⟩,⟨(R Z1631 u24 24),Z3881,(R (R Z6872 u68 68) u118 118),(R Z1631 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),(R u42 Z2361 42),(R (R Z5058 u20 20) u84 84),(R (R Z7685 u116 116) u118 118)⟩,⟨Z1084,(R u63 Z3140 63),(R (R (R Z5259 u20 20) u84 84) u102 102),Z1084⟩,⟨Z1404,Z3491,(R Z5786 u100 100),Z1404⟩,⟨Z1894,(R (R Z4780 u20 20) u84 84),(R Z6937 u70 70),Z1894⟩⟩,⟨⟨(R u15 Z728 15),(R u127 (R u79 Z2443 79) 127),(R Z5128 u100 100),(R u15 Z728 15)⟩,⟨(R u88 Z1212 88),(R u63 Z3241 63),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u88 Z1212 88)⟩,⟨(R Z1497 u94 94),Z3620,(R (R (R Z6720 u68 68) u70 70) u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2066 104),(R Z4910 u76 76),(R (R Z7096 u74 74) u94 94),(R u104 Z2066 104)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R u44 Z2247 44),(R Z4946 u76 76),(R (R Z7161 u74 74) u118 118)⟩,⟨(R u15 Z768 15),(R u63 Z2815 63),(R (R (R Z5213 u20 20) u84 84) u102 102),(R u15 Z768 15)⟩,⟨Z1294,(R u127 Z3291 127),Z5413,Z1294⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3827,(R (R Z6827 u68 68) u118 118),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u42 Z475 42),Z2326,(R (R Z5019 u76 76) u100 100),(R (R (R Z7290 u82 82) u116 116) u118 118)⟩,⟨Z1023,Z3071,(R (R Z5243 u20 20) u84 84),Z1023⟩,⟨(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),Z3380,(R Z5713 u100 100),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4741 u76 76) u100 100),(R (R (R Z6890 u70 70) u74 74) u94 94),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨Z689,(R u42 Z2366 42),(R (R Z5062 u20 20) u84 84),(R (R Z7709 u94 94) u116 116)⟩,⟨Z1094,(R (R Z3175 u117 117) u121 121),(R (R Z5267 u20 20) u84 84),Z1094⟩,⟨Z1427,Z3542,Z5858,Z1427⟩,⟨Z1934,(R Z4789 u100 100),(R (R Z6981 u70 70) u122 122),Z1934⟩⟩,⟨⟨(R u79 Z743 79),(R u104 Z2494 104),(R (R Z5148 u100 100) u102 102),(R u79 Z743 79)⟩,⟨(R u88 Z1222 88),(R u127 Z3251 127),(R (R Z5291 u20 20) u84 84),(R u88 Z1222 88)⟩,⟨Z1504,Z3672,(R (R (R Z6728 u68 68) u70 70) u116 116),Z1504⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z4921 u20 20) u76 76) u84 84),(R (R Z7117 u74 74) u122 122),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u44 (R u42 Z2140 42) 44),(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R (R Z7125 u74 74) u94 94) u116 116)⟩,⟨(R u79 Z750 79),Z2664,(R (R Z5197 u20 20) u84 84),(R u79 Z750 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R u127 Z3258 127),(R (R Z5307 u20 20) u84 84),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z1511,Z3735,(R (R (R Z6747 u68 68) u74 74) u122 122),Z1511⟩⟩,⟨⟨(R u79 Z335 79),(R u44 (R u42 Z2253 42) 44),(R Z4991 u76 76),(R Z7193 u82 82)⟩,⟨(R u79 Z793 79),(R (R Z2882 u24 24) u40 40),(R (R Z5222 u20 20) u84 84),(R u79 Z793 79)⟩,⟨Z1299,(R u127 Z3296 127),(R Z5465 u100 100),Z1299⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3854,(R (R (R Z6836 u68 68) u94 94) u116 116),(R u127 (R u79 Z1598 79) 127)⟩⟩,⟨⟨(R u44 Z580 44),(R u42 Z2354 42),(R (R Z5028 u76 76) u102 102),(R (R Z7587 u94 94) u122 122)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R Z3119 u116 116) u122 122),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,⟨Z1371,Z3399,(R (R Z5758 u100 100) u102 102),Z1371⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z4770 u20 20) u84 84),(R (R Z6905 u70 70) u82 82),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩⟩,⟨⟨Z696,Z2390,(R (R Z5069 u20 20) u84 84),(R (R Z7840 u116 116) u118 118)⟩,⟨(R Z1154 u24 24),(R (R Z3224 u118 118) u122 122),(R (R (R Z5274 u20 20) u84 84) u100 100),(R Z1154 u24 24)⟩,⟨(R (R Z1446 u76 76) u84 84),Z3613,(R Z6186 u82 82),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2001 u40 40),(R Z4860 u100 100),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2001 u40 40)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z2229,(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z7143 u74 74) u118 118)⟩,⟨(R u15 Z761 15),Z2767,(R (R Z5204 u20 20) u84 84),(R u15 Z761 15)⟩,⟨Z1262,(R u63 Z3267 63),(R (R Z5312 u20 20) u84 84),Z1262⟩,⟨Z1515,Z3761,(R (R Z6756 u68 68) u82 82),Z1515⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u44 (R u42 Z2257 42) 44),(R Z5011 u76 76),(R (R Z7227 u82 82) u94 94)⟩,⟨(R (R (R Z887 u2 2) u20 20) u50 50),(R u104 (R u88 Z2895 88) 104),(R (R (R Z5226 u20 20) u84 84) u102 102),(R (R (R Z887 u2 2) u20 20) u50 50)⟩,⟨Z1303,(R u127 Z3300 127),(R Z5546 u100 100),Z1303⟩,⟨(R Z1628 u24 24),Z3874,(R (R Z6854 u68 68) u118 118),(R Z1628 u24 24)⟩⟩,⟨⟨(R u15 Z634 15),Z2358,(R Z5054 u76 76),(R Z7666 u122 122)⟩,⟨Z1081,Z3124,(R (R Z5256 u20 20) u84 84),Z1081⟩,⟨Z1394,Z3465,(R Z5775 u100 100),Z1394⟩,⟨Z1828,(R (R (R Z4775 u20 20) u84 84) u102 102),(R (R (R Z6915 u70 70) u82 82) u118 118),Z1828⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R u63 (R u15 Z2417 15) 63),(R Z5078 u100 100),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨Z1181,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z5279 u20 20) u84 84) u102 102),Z1181⟩,⟨Z1493,Z3617,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1493⟩,⟨(R u104 Z2009 104),(R Z4867 u100 100),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u104 Z2009 104)⟩⟩⟩,⟨⟨⟨Z263,(R u44 (R u42 Z2244 42) 44),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R Z7150 u74 74) u118 118)⟩,⟨(R u15 Z765 15),(R Z2776 u50 50),(R (R Z5208 u20 20) u84 84),(R u15 Z765 15)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R u63 Z3272 63),(R Z5380 u100 100),(R (R (R Z1287 u73 73) u81 81) u121 121)⟩,⟨Z1519,Z3813,(R Z6823 u68 68),Z1519⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R u44 Z2262 44),(R (R Z5016 u76 76) u100 100),(R (R (R Z7246 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R u127 Z3050 127),(R (R Z5233 u20 20) u84 84),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨Z1307,Z3357,Z5661,Z1307⟩,⟨(R u88 Z1650 88),(R Z4733 u76 76),(R (R Z6873 u68 68) u122 122),(R u88 Z1650 88)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2362,(R (R Z5059 u20 20) u84 84),(R (R Z7686 u116 116) u122 122)⟩,⟨Z1085,(R u127 Z3153 127),(R (R Z5264 u20 20) u84 84),Z1085⟩,⟨Z1413,Z3495,(R Z5787 u100 100),Z1413⟩,⟨Z1896,(R (R Z4781 u20 20) u84 84),(R (R Z6944 u70 70) u118 118),Z1896⟩⟩,⟨⟨(R u15 Z732 15),(R u127 (R u79 Z2446 79) 127),Z5136,(R u15 Z732 15)⟩,⟨(R u88 Z1216 88),(R u127 Z3248 127),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u88 Z1216 88)⟩,⟨Z1501,Z3642,(R (R Z6722 u68 68) u70 70),Z1501⟩,⟨(R u104 Z2076 104),(R (R Z4912 u76 76) u102 102),(R (R Z7106 u74 74) u122 122),(R u104 Z2076 104)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R u44 Z2249 44),(R Z4948 u76 76),(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨(R u79 Z786 79),(R u63 Z2826 63),(R (R Z5214 u20 20) u84 84),(R u79 Z786 79)⟩,⟨Z1295,(R u127 Z3292 127),Z5415,Z1295⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3829,(R (R Z6828 u68 68) u122 122),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u42 Z478 42),Z2327,(R (R Z5020 u76 76) u100 100),(R Z7432 u118 118)⟩,⟨Z1025,(R u44 Z3085 44),(R (R Z5245 u20 20) u84 84),Z1025⟩,⟨(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),Z3392,(R Z5716 u100 100),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122)⟩,⟨Z1765,(R (R Z4751 u20 20) u84 84),(R (R Z6895 u70 70) u74 74),Z1765⟩⟩,⟨⟨Z690,(R u42 Z2367 42),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R (R Z7730 u94 94) u116 116) u118 118)⟩,⟨Z1095,Z3195,(R (R (R (R Z5268 u20 20) u84 84) u100 100) u102 102),Z1095⟩,⟨Z1433,Z3566,Z5872,Z1433⟩,⟨Z1944,(R Z4803 u100 100),(R (R (R Z6989 u70 70) u94 94) u116 116),Z1944⟩⟩,⟨⟨(R u79 Z744 79),(R u104 Z2495 104),(R Z5156 u100 100),(R u79 Z744 79)⟩,⟨(R u88 Z1223 88),(R u127 Z3252 127),(R (R Z5299 u20 20) u84 84),(R u88 Z1223 88)⟩,⟨Z1505,Z3677,(R (R (R Z6729 u68 68) u70 70) u118 118),Z1505⟩,⟨(R (R (R Z2131 u73 73) u97 97) u106 106),(R (R (R Z4922 u20 20) u76 76) u84 84),(R (R Z7119 u74 74) u94 94),(R (R (R Z2131 u73 73) u97 97) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u42 Z2146 42),(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),(R (R (R Z7126 u74 74) u94 94) u118 118)⟩,⟨(R u79 Z757 79),(R (R Z2670 u20 20) u50 50),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u79 Z757 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R u127 Z3259 127),(R (R Z5308 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1512,Z3739,(R (R Z6749 u68 68) u82 82),Z1512⟩⟩,⟨⟨(R u79 Z346 79),(R u44 (R u42 Z2254 42) 44),(R (R Z4992 u76 76) u100 100),(R (R Z7200 u82 82) u118 118)⟩,⟨(R u79 Z794 79),(R (R Z2883 u24 24) u40 40),(R (R Z5223 u20 20) u84 84),(R u79 Z794 79)⟩,⟨Z1300,(R u127 Z3297 127),(R Z5522 u100 100),Z1300⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3861,(R (R (R Z6837 u68 68) u94 94) u118 118),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨(R u44 Z585 44),(R u42 Z2355 42),(R Z5043 u76 76),(R (R Z7641 u94 94) u118 118)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5250 u20 20) u84 84),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,⟨Z1390,Z3452,(R (R Z5759 u100 100) u102 102),Z1390⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R Z4772 u20 20) u84 84),(R (R (R Z6906 u70 70) u82 82) u94 94),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩⟩,⟨⟨Z697,(R (R Z2399 u102 102) u106 106),(R (R Z5070 u20 20) u84 84),(R (R Z7849 u116 116) u118 118)⟩,⟨(R u88 Z1156 88),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u88 Z1156 88)⟩,⟨Z1471,Z3614,(R Z6290 u122 122),Z1471⟩,⟨(R Z2002 u40 40),(R Z4862 u100 100),(R (R (R Z7035 u70 70) u116 116) u122 122),(R Z2002 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z2238 u108 108),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z7144 u74 74) u122 122)⟩,⟨(R u15 Z762 15),Z2768,(R (R Z5205 u20 20) u84 84),(R u15 Z762 15)⟩,⟨(R (R Z1283 u81 81) u121 121),(R u63 Z3268 63),(R Z5330 u100 100),(R (R Z1283 u81 81) u121 121)⟩,⟨Z1516,Z3762,(R (R (R Z6762 u68 68) u82 82) u118 118),Z1516⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u44 (R u42 Z2258 42) 44),(R (R (R Z5012 u76 76) u100 100) u102 102),(R (R Z7236 u82 82) u118 118)⟩,⟨(R (R Z889 u2 2) u50 50),(R u104 (R u88 Z2905 88) 104),(R (R Z5227 u20 20) u84 84),(R (R Z889 u2 2) u50 50)⟩,⟨Z1304,Z3318,(R Z5547 u100 100),Z1304⟩,⟨Z1629,Z3875,(R Z6857 u68 68),Z1629⟩⟩,⟨⟨(R u79 Z647 79),(R u42 Z2359 42),(R Z5055 u76 76),(R Z7677 u122 122)⟩,⟨Z1082,(R u63 Z3127 63),(R (R Z5257 u20 20) u84 84),Z1082⟩,⟨Z1400,Z3488,(R Z5777 u100 100),Z1400⟩,⟨(R u44 Z1838 44),(R (R Z4778 u20 20) u84 84),(R Z6934 u70 70),(R u44 Z1838 44)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R u63 (R u15 Z2421 15) 63),(R Z5105 u100 100),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u88 Z1210 88),(R u63 Z3234 63),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u88 Z1210 88)⟩,⟨(R Z1494 u94 94),Z3618,(R (R Z6716 u68 68) u70 70),(R Z1494 u94 94)⟩,⟨(R u104 Z2064 104),(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u104 Z2064 104)⟩⟩⟩,⟨⟨⟨Z267,(R u44 (R u42 Z2245 42) 44),(R Z4938 u76 76),(R (R Z7151 u74 74) u122 122)⟩,⟨(R u15 Z766 15),(R Z2778 u50 50),(R (R Z5210 u20 20) u84 84),(R u15 Z766 15)⟩,⟨Z1288,(R u63 Z3273 63),(R Z5381 u100 100),Z1288⟩,⟨Z1520,Z3817,(R Z6825 u68 68),Z1520⟩⟩,⟨⟨Z471,Z2318,(R (R Z5017 u76 76) u100 100),(R (R (R Z7247 u82 82) u94 94) u122 122)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R u127 Z3051 127),(R (R Z5234 u20 20) u84 84),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,⟨Z1308,Z3375,(R Z5670 u100 100),Z1308⟩,⟨(R Z1655 u94 94),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z6879 u68 68) u118 118),(R Z1655 u94 94)⟩⟩,⟨⟨Z671,Z2364,(R (R Z5060 u20 20) u84 84),(R (R Z7687 u118 118) u122 122)⟩,⟨Z1086,(R u127 Z3154 127),(R (R Z5265 u20 20) u84 84),Z1086⟩,⟨Z1421,Z3505,(R Z5814 u102 102),Z1421⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),(R (R Z4782 u20 20) u84 84),(R (R Z6971 u70 70) u94 94),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117)⟩⟩,⟨⟨(R u15 Z741 15),Z2454,(R Z5138 u100 100),(R u15 Z741 15)⟩,⟨(R u88 Z1217 88),(R u127 Z3249 127),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u88 Z1217 88)⟩,⟨Z1502,Z3649,(R (R Z6725 u68 68) u70 70),Z1502⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z4919 u76 76),(R (R Z7107 u74 74) u94 94),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R u44 Z2250 44),(R Z4950 u76 76),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨(R u79 Z787 79),(R u127 Z2840 127),(R (R Z5218 u20 20) u84 84),(R u79 Z787 79)⟩,⟨Z1296,(R u127 Z3293 127),Z5417,Z1296⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3830,(R (R Z6830 u68 68) u94 94),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u15 Z518 15),Z2330,(R (R Z5025 u76 76) u102 102),(R (R Z7442 u94 94) u118 118)⟩,⟨Z1051,(R u44 Z3087 44),(R (R Z5246 u20 20) u84 84),Z1051⟩,⟨Z1341,Z3393,Z5752,Z1341⟩,⟨Z1788,Z4757,(R (R (R Z6898 u70 70) u74 74) u116 116),Z1788⟩⟩,⟨⟨Z691,Z2368,(R (R (R Z5064 u20 20) u84 84) u102 102),(R (R Z7794 u116 116) u118 118)⟩,⟨Z1096,Z3198,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1096⟩,⟨(R (R Z1441 u76 76) u84 84),Z3575,(R Z5982 u68 68),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z1948 u40 40),(R Z4816 u100 100),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z1948 u40 40)⟩⟩,⟨⟨(R u79 Z747 79),(R Z2503 u108 108),(R Z5164 u102 102),(R u79 Z747 79)⟩,⟨(R u88 Z1224 88),(R u127 Z3253 127),(R (R Z5301 u20 20) u84 84),(R u88 Z1224 88)⟩,⟨Z1506,Z3680,(R (R (R Z6737 u68 68) u74 74) u94 94),Z1506⟩,⟨(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7120 u74 74) u94 94),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u44 (R u42 Z2152 42) 44),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R (R (R Z7127 u74 74) u94 94) u122 122)⟩,⟨(R u15 Z759 15),(R (R Z2671 u20 20) u50 50),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u15 Z759 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R u127 Z3263 127),(R (R Z5309 u20 20) u84 84),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z1513,Z3756,(R (R Z6752 u68 68) u82 82),Z1513⟩⟩,⟨⟨Z353,(R u44 (R u42 Z2255 42) 44),(R Z5001 u76 76),(R (R Z7216 u82 82) u94 94)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z2884 u24 24) u40 40),(R (R Z5224 u20 20) u84 84),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1301,(R u127 Z3298 127),(R Z5532 u100 100),Z1301⟩,⟨Z1606,Z3866,(R (R (R Z6838 u68 68) u94 94) u122 122),Z1606⟩⟩,⟨⟨(R u15 Z621 15),Z2356,(R Z5045 u76 76),(R (R Z7642 u94 94) u122 122)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R Z3122 u108 108) u116 116),(R (R Z5253 u20 20) u84 84),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,⟨Z1392,Z3455,(R (R Z5760 u100 100) u102 102),Z1392⟩,⟨(R u44 Z1826 44),(R (R Z4773 u20 20) u84 84),(R (R Z6908 u70 70) u82 82),(R u44 Z1826 44)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z5071 u20 20) u84 84),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩,⟨(R u88 Z1158 88),(R (R Z3227 u94 94) u118 118),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u88 Z1158 88)⟩,⟨Z1490,Z3615,(R Z6482 u116 116),Z1490⟩,⟨(R u104 Z2004 104),(R Z4863 u100 100),(R (R Z7040 u74 74) u82 82),(R u104 Z2004 104)⟩⟩⟩,⟨⟨⟨Z261,(R Z2240 u108 108),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z7146 u74 74)⟩,⟨(R u15 Z763 15),Z2769,(R (R Z5206 u20 20) u84 84),(R u15 Z763 15)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),(R u63 Z3269 63),(R (R Z5373 u100 100) u102 102),(R (R (R Z1285 u73 73) u81 81) u121 121)⟩,⟨Z1517,Z3763,(R (R Z6791 u68 68) u118 118),Z1517⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u44 Z2259 44),(R (R Z5013 u76 76) u100 100),(R (R Z7237 u82 82) u122 122)⟩,⟨Z917,(R u42 Z2977 42),(R (R Z5230 u20 20) u84 84),Z917⟩,⟨Z1305,Z3320,(R Z5550 u100 100),Z1305⟩,⟨(R Z1630 u24 24),Z3879,(R (R Z6860 u68 68) u116 116),(R Z1630 u24 24)⟩⟩,⟨⟨(R u79 Z648 79),(R u42 Z2360 42),(R (R Z5057 u20 20) u84 84),(R Z7684 u122 122)⟩,⟨Z1083,(R u63 Z3128 63),(R (R (R Z5258 u20 20) u84 84) u100 100),Z1083⟩,⟨Z1401,Z3489,(R Z5784 u100 100),Z1401⟩,⟨Z1873,(R (R Z4779 u20 20) u84 84),(R (R Z6935 u70 70) u94 94),Z1873⟩⟩,⟨⟨(R u15 Z726 15),(R u127 (R u79 Z2437 79) 127),Z5112,(R u15 Z726 15)⟩,⟨(R u88 Z1211 88),(R u63 Z3238 63),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u88 Z1211 88)⟩,⟨(R Z1496 u94 94),Z3619,(R (R Z6719 u68 68) u70 70),(R Z1496 u94 94)⟩,⟨(R u104 Z2065 104),(R Z4909 u76 76),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u104 Z2065 104)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R u44 (R u42 Z2246 42) 44),(R (R Z4942 u76 76) u100 100),(R (R Z7160 u74 74) u116 116)⟩,⟨(R u15 Z767 15),(R u63 Z2814 63),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u15 Z767 15)⟩,⟨Z1293,(R u63 Z3274 63),(R Z5386 u102 102),Z1293⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3826,(R (R Z6826 u68 68) u116 116),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨(R u42 Z472 42),Z2319,(R (R Z5018 u76 76) u100 100),(R (R Z7263 u82 82) u118 118)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u127 Z3063 127),(R (R Z5236 u20 20) u84 84),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨Z1311,Z3378,Z5707,Z1311⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4740 u76 76),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z688,(R u42 Z2365 42),(R (R Z5061 u20 20) u84 84),(R (R Z7702 u94 94) u116 116)⟩,⟨Z1093,(R u127 Z3166 127),(R (R Z5266 u20 20) u84 84),Z1093⟩,⟨Z1424,Z3536,(R Z5816 u102 102),Z1424⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),(R (R Z4783 u20 20) u84 84),(R (R Z6980 u70 70) u118 118),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117)⟩⟩,⟨⟨(R u79 Z742 79),(R Z2478 u40 40),Z5146,(R u79 Z742 79)⟩,⟨(R u88 Z1218 88),(R u127 Z3250 127),(R (R Z5290 u20 20) u84 84),(R u88 Z1218 88)⟩,⟨Z1503,Z3661,(R (R Z6727 u68 68) u70 70),Z1503⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z4920 u76 76),(R (R Z7115 u74 74) u116 116),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u44 Z2251 44),(R (R Z4969 u76 76) u100 100),(R Z7190 u82 82)⟩,⟨(R u79 Z788 79),(R u127 Z2852 127),(R (R Z5220 u20 20) u84 84),(R u79 Z788 79)⟩,⟨Z1297,(R u127 Z3294 127),(R Z5421 u100 100),Z1297⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3831,(R (R Z6833 u68 68) u94 94),(R u127 (R u79 Z1589 79) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z2348,(R (R Z5026 u76 76) u102 102),(R Z7459 u118 118)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u44 Z3091 44),(R (R Z5247 u20 20) u84 84),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1366,Z3395,(R (R Z5753 u100 100) u102 102),Z1366⟩,⟨Z1789,(R Z4758 u100 100),(R (R (R Z6900 u70 70) u74 74) u122 122),Z1789⟩⟩,⟨⟨Z694,Z2377,(R (R Z5065 u20 20) u84 84),(R (R Z7795 u116 116) u122 122)⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z3200,(R (R (R Z5271 u20 20) u84 84) u100 100),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R (R Z1444 u76 76) u84 84),Z3589,(R Z6106 u74 74),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z4839 u100 100),(R (R Z7006 u70 70) u116 116),(R (R Z1950 u34 34) u40 40)⟩⟩,⟨⟨(R u79 Z748 79),(R u49 Z2597 49),Z5192,(R u79 Z748 79)⟩,⟨(R u88 Z1228 88),(R u127 Z3254 127),(R (R Z5303 u20 20) u84 84),(R u88 Z1228 88)⟩,⟨Z1509,Z3682,(R (R Z6742 u68 68) u74 74),Z1509⟩,⟨(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z7122 u74 74) u94 94),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10786 ok10786)
