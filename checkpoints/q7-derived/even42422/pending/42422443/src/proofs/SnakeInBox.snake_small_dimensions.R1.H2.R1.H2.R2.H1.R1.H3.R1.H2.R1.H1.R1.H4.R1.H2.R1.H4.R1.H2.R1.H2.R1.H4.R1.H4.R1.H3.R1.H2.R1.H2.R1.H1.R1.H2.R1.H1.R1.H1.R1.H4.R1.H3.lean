import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954870334661230632) (lf 909828284765110320) (lf 90117)) (node (lf 1089971177395601554) (lf 117659019165736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 882810539452432392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 972875385174114312) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 981886984287633466) (lf 8707773031077955321912) (lf 14161191059)) (node (lf 1548349) (lf 954863182198259756) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 134155384815652) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 882786895388868628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 6442811416) (lf 1062968272603676742) (lf 1826977)) (node (lf 1035945575865442498) (lf 9298023799943902789678) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792429613) (lf 118760075051058) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277113) (lf 118758664650788) (lf 3277113) (lf 3277113))) (node (node (lf 11342766217) (lf 131948911886364) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 7084387493895012302902) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 122610043715664) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539313) (lf 8707628905994274553894) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483200005) (lf 116559171977260) (lf 936856480001851440) (lf 2483200005)) (node (lf 135801968320663) (lf 864783493874843688) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 860278798225293332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 7674728314962298044424) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 981901280086278228) (lf 7305793462074738245692) (lf 1237015)) (node (lf 138551351550138) (lf 954876376337989676) (lf 138551351550138) (lf 138551351550138)) (node (lf 2007269) (lf 1098983323579875366) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 16107044888) (lf 1098997070293794896) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 113261912113206) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 122610043519032) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 846777889042399268) (lf 3260741) (lf 3260741))) (node (node (lf 33538124898341) (lf 786460) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 8855365002464456196160) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 129756869156972) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3391869) (lf 972885282792177702) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7305658333200028598407) (lf 1080971124630487086) (lf 990907372917112880) (lf 7305658333200028598407)) (node (lf 66524279021593) (lf 981877084186689576) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853205) (lf 1004418175557320724) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527037) (lf 990910674404868104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345582600) (lf 131952334995552) (lf 1062968271932588092) (lf 10330428900450345582600)) (node (lf 35737953509409) (lf 1135024762163740716) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503777959) (lf 1004423674591936554) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 8117459186528457113620) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 116554675683352) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712325) (lf 116561118134336) (lf 1712325) (lf 1712325)) (node (lf 62129722499121) (lf 1004413780731969604) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342675) (lf 990895278289027108) (lf 3342675) (lf 3342675))) (node (node (lf 131403384971431) (lf 1135020364117164060) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 981897974907617358) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 765686706262540296) (lf 16577781943) (lf 16577781943)) (node (lf 131952334995480) (lf 936842186350526506) (lf 131952334995480) (lf 131952334995480)))) (node (node (node (lf 11745222791) (lf 16107462768) (lf 8707709980683172020280) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 1080959575597105196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 103358321360932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 990873288056274964) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875818004) (lf 11274616856) (lf 9002947964452679057476) (lf 10478164982626875818004)) (node (lf 614467) (lf 11677728814) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 14967046192) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 9003001981259928535060) (lf 3244331) (lf 3244331))) (node (node (lf 8486322021408760414342) (lf 954855485616750620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 14227865684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 1004418178912763974) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 118761215098916) (lf 3162467) (lf 3162467))) (node (node (lf 62126769446953) (lf 963862685005742120) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 1117024657037197408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018101) (lf 9002758780282980319240) (lf 17249018101) (lf 17249018101)) (node (lf 119857706909724) (lf 8707746001783609655338) (lf 119857706909724) (lf 119857706909724))))) (node (node (node (node (lf 155659) (lf 1135014319756378152) (lf 990893079265738800) (lf 155659)) (node (lf 31339772796967) (lf 136350717116456) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 945860934235734024) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846315739) (lf 972878683709046792) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 8707800052675719594040) (lf 14161240211)) (node (lf 33539064438813) (lf 1116992771199516716) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1004400584578973734) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 945837291111579668) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 11677319192) (lf 972891882277961802) (lf 1826971)) (node (lf 8486466157489704943750) (lf 954858784957300782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 1098983324385181746) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506491) (lf 101158828245028) (lf 3506491) (lf 3506491))) (node (node (lf 32438747504683) (lf 819750793317302300) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 8855301946572114755638) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 1062963874087403600) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3309941) (lf 936839987327270950) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617319431) (lf 131952334995500) (lf 1062957271447273520) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 7896134297435675148328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 860285395295158292) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8707745983091911983112) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 7674737350748855124028) (lf 12282159251)) (node (lf 1564735) (lf 1080977167783411756) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 860285396771553322) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7674692292762348781588) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 100062001020952) (lf 1062968273408983122) (lf 319523)) (node (lf 14698537163) (lf 12214599734) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 1099000916973879352) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 936849882931986468) (lf 3342663) (lf 3342663))) (node (node (lf 59926672416805) (lf 864793387331960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158293) (lf 954868680561950784) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 1062972122370768988) (lf 8121147479) (lf 8121147479)) (node (lf 3383707) (lf 972886382303821862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11342520455) (lf 13087752250) (lf 129756868476976) (lf 11342520455)) (node (lf 136901614297257) (lf 1134999473396383784) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944788) (lf 1098983322371915796) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872513900345131196) (lf 9003001974662858768392) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 7453376426261984362564) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 131948912312364) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712081637) (lf 105015306240048) (lf 16712081637) (lf 16712081637)) (node (lf 3178789) (lf 9002920916466635718676) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553314) (lf 119853210615832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1941701) (lf 131954281152576) (lf 1941701) (lf 1941701)) (node (lf 111225898279995991998988336) (lf 945863686705791044) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359067) (lf 945863679390810148) (lf 3359067) (lf 3359067))) (node (node (lf 1071961176664260774) (lf 1135026961187029020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237781) (lf 1135020364117311566) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926621122617) (lf 936823494652755976) (lf 70926621122617) (lf 70926621122617)) (node (lf 13086588956) (lf 6936804527508742930474) (lf 13086588956) (lf 13086588956)))) (node (node (node (lf 1712271) (lf 16644595832) (lf 7748515317645549535288) (lf 1712271)) (node (lf 103916399583387) (lf 12482723884) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 122608700391460) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 6789149498030877360148) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020239958036) (lf 954855485616750616) (lf 1062968272469459012) (lf 10478164998020239958036)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 129757338239024) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 846767993437601828) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 1080956277062172700) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965263) (lf 14362083414) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 1062972120894373958) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 118761349333028) (lf 3342691) (lf 3342691))) (node (node (lf 11216124835161333678120) (lf 1134999473395957800) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104422856248672278) (lf 860268901815189512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 7674611221371986198536) (lf 16712114361) (lf 16712114361)) (node (lf 131952334995484) (lf 972891880130478122) (lf 131952334995484) (lf 131952334995484))))) (node (node (node (node (lf 1335431) (lf 1597484) (lf 891816085010481200) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 819747497601056808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 990896930509520904) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 7453331357280361742344) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 105564055797824) (lf 8707809059874974351416) (lf 46731190542357)) (node (lf 68723839311917) (lf 927847081589604396) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1004410480183771174) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 1098959680723877908) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 1080959575597105176) (lf 990910678834053194) (lf 1564815)) (node (lf 5436383241) (lf 981880382721572910) (lf 5436383241) (lf 5436383241)) (node (lf 16175177963) (lf 891817741928415288) (lf 16175177963) (lf 16175177963)) (node (lf 3408193) (lf 114354578391076) (lf 3408193) (lf 3408193))) (node (node (lf 129205167055019) (lf 1080959575597105180) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 954863183003811894) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 118761350226002) (lf 136905641320661) (lf 136905641320661)) (node (lf 3408249) (lf 7305739406784581795878) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 1062958370958917680) (lf 10134560903)) (node (lf 35737953558553) (lf 9150512894450206359592) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 882810540257738772) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 8707754990291166740488) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 1135024762163740739) (lf 8117477222917199183932) (lf 14429905047)) (node (lf 516143) (lf 981901273039798316) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 1004410480452206634) (lf 1958119) (lf 1958119)) (node (lf 3375385) (lf 7674728321559367811092) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 927847081589604376) (lf 1099008065946943596) (lf 1400995)) (node (lf 14027415749) (lf 105565599039546) (lf 14027415749) (lf 14027415749)) (node (lf 16040943823) (lf 1004418178241675324) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 1062950674377408548) (lf 3162443) (lf 3162443))) (node (node (lf 26941189349415) (lf 954868679756480540) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 1080969471202164800) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 6789068426640514777096) (lf 7986667575) (lf 7986667575)) (node (lf 107213658325016) (lf 8117504232420335550502) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 5033517067) (lf 14228676692) (lf 1099008059235991600) (lf 5033517067)) (node (lf 136352328261814) (lf 11677319212) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 105014769303588) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 81367081975828) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698111123) (lf 229400) (lf 8117459212916736180292) (lf 14698111123)) (node (lf 141300197728417) (lf 1135039055815114796) (lf 141300197728417) (lf 141300197728417)) (node (lf 136355549855972) (lf 122608163455024) (lf 136355549855972) (lf 136355549855972)) (node (lf 3309861) (lf 8707800032884510294036) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 136347495694360) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 117661569302606) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194321) (lf 990899682979577924) (lf 16175194321) (lf 16175194321)) (node (lf 3318163) (lf 1098986069003108388) (lf 3318163) (lf 3318163))) (node (node (lf 35737416622125) (lf 1135039055815114780) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1080980466318442580) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623416) (lf 1098953083654012936) (lf 1693423836756623416) (lf 1693423836756623416)) (node (lf 1597468) (lf 7305757423382114566186) (lf 1597468) (lf 1597468)))) (node (node (node (lf 114359947870344) (lf 927848737836482614) (lf 9002893914660080746552) (lf 114359947870344)) (node (lf 138001260109995) (lf 14362001452) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 114362027737124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 9002758786880050085908) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 1134999473395925016) (lf 7748542346939895201862) (lf 221207)) (node (lf 15369674949) (lf 9297978763947629002798) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 1004403883919212594) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1062940778772611108) (lf 3162419) (lf 3162419))) (node (node (lf 31338833174537) (lf 360476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712335) (lf 136354072559706) (lf 1712335) (lf 1712335)) (node (lf 16443662515) (lf 122610043666506) (lf 16443662515) (lf 16443662515)) (node (lf 3342701) (lf 120960775323684) (lf 3342701) (lf 3342701))) (node (node (lf 11289920813158002606098) (lf 783718700582027304) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748119) (lf 1004393985495842824) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711884985) (lf 846751500763267080) (lf 16711884985) (lf 16711884985)) (node (lf 92369915838504) (lf 990910676686569514) (lf 92369915838504) (lf 92369915838504))))) (node (node (node (node (lf 106663500726406) (lf 105564055535660) (lf 990895278289027120) (lf 106663500726406)) (node (lf 135802102669491) (lf 7600923341861002149928) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1098983321566609416) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 8117414143935113560072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14228299922) (lf 981897981551394894) (lf 1098997068683182136) (lf 14228299922)) (node (lf 11658900734477227884572) (lf 105559559241772) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564549) (lf 118760074952742) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 7674674278363839266836) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830105) (lf 13825064984) (lf 8117513262709334491216) (lf 2214830105)) (node (lf 180325276237832) (lf 9150666020136072118318) (lf 180325276237832) (lf 180325276237832)) (node (lf 16980517101) (lf 936853738202202168) (lf 16980517101) (lf 16980517101)) (node (lf 3522881) (lf 134148203610148) (lf 3522881) (lf 3522881))) (node (node (lf 1053944579064422562) (lf 12885426204) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 7600923351756606799930) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 1062972121699680338) (lf 136905641205973) (lf 136905641205973)) (node (lf 3539321) (lf 8117414160427787976742) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 990906273405468720) (lf 13355835527)) (node (lf 66524279136281) (lf 9298113868637915480104) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 1004413777510744084) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 9002947931467330224136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 1080983768276009050) (lf 8707800054874742849596) (lf 31337759285257)) (node (lf 1564847) (lf 1135023662652096556) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1004418177033715754) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 9002893894868871446548) (lf 3490073) (lf 3490073))) (node (node (lf 88255274378863047984037892) (lf 1135012667535654936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810635) (lf 131953878499386) (lf 1810635) (lf 1810635)) (node (lf 16040714415) (lf 1062954528037240892) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 909830483788398628) (lf 3457359) (lf 3457359))) (node (node (lf 61026049810471) (lf 1135012667535654940) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530389) (lf 9298239982621621616704) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 972858892499451912) (lf 16712130743) (lf 16712130743)) (node (lf 1597464) (lf 828755793683021866) (lf 1597464) (lf 1597464)))) (node (node (node (lf 5301985295) (lf 1335392) (lf 1062968271261499442) (lf 5301985295)) (node (lf 1531963) (lf 927837185984806956) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 105015306240036) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 909808493555646484) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 131948911755288) (lf 972888583340376132) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 105564793733166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355549855912) (lf 122608834625584) (lf 136355549855912) (lf 136355549855912)) (node (lf 3227943) (lf 9002956945263654748180) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 92361929850908) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 136353267253326) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837136) (lf 1098986074036666436) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3473761) (lf 936859778536783908) (lf 3473761) (lf 3473761))) (node (node (lf 62126769446959) (lf 819747494782402600) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 1080983764853325914) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554745) (lf 7674593206973476683784) (lf 136905775554745) (lf 136905775554745)) (node (lf 113260637044764) (lf 8707709972986590625834) (lf 113260637044764) (lf 113260637044764)))) (node (node (node (lf 5570453523) (lf 1080971125167358006) (lf 8707755016679445807160) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 16643981356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 14967046180) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 105557411594264) (lf 9002947965552190685254) (lf 1319067)) (node (lf 6912925767) (lf 8043645202929371578414) (lf 6912925767) (lf 6912925767)) (node (lf 1941613) (lf 1004413779524010034) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 882798990016725028) (lf 3326259) (lf 3326259))) (node (node (lf 31339370061833) (lf 116553870049308) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618231379) (lf 16912449632) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 1098999263142838308) (lf 3441009) (lf 3441009))) (node (node (lf 133602945163411) (lf 100066832859176) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 860285394489851912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615723) (lf 118756382998536) (lf 8389615723) (lf 8389615723)) (node (lf 13087604776) (lf 118759201587248) (lf 13087604776) (lf 13087604776)))))) (node (node (node (node (node (lf 155653) (lf 963877533915988008) (lf 936849882931986480) (lf 155653)) (node (lf 1089973376418857106) (lf 119858042454056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136903762043093) (lf 1004410478170505224) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599019) (lf 6936804508817045258248) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 981891933633462330) (lf 9002920936257845018680) (lf 12013723795)) (node (lf 35738222026797) (lf 963870381587218476) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 105014500917286) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 891794094777827348) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 131948911886360) (lf 1098997069622706246) (lf 1269911)) (node (lf 963883583311200390) (lf 927837187193028654) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 990896933328093234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 990885382684229668) (lf 3359035) (lf 3359035))) (node (node (lf 12416524425) (lf 136347495268380) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 7600923349557583544374) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 990906280049344592) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 828753594659766310) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630683653) (lf 116561319460908) (lf 945863679390810160) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 8855301938875533361192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1004393986301149204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 7748515291257270468616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 116554675683363) (lf 7674728343549600366652) (lf 3691192343)) (node (lf 138551351550138) (lf 963883575726948396) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876165) (lf 1099000915765919782) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 16643981336) (lf 8707854109065387671632) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 116560447045686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1062954527768805432) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 882806686598234148) (lf 3293509) (lf 3293509))) (node (node (lf 59926403964965) (lf 16107044892) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 9150512907644345892928) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 129757339123820) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3416479) (lf 8117450189224807006246) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1062964968028782640) (lf 1122313)) (node (lf 11511308769138242404392) (lf 9298140890235679752232) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 139103053766869) (lf 118760074805268) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 1062968268442927112) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 131954482479200) (lf 1098997068951617596) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 119853210615852) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081639) (lf 1062954526829281322) (lf 16712081639) (lf 16712081639)) (node (lf 3359007) (lf 9002902902068126203924) (lf 3359007) (lf 3359007))) (node (node (lf 56628540153895) (lf 1080980466318344216) (lf 56628540153895) (lf 56628540153895)) (node (lf 1810641) (lf 117660629778496) (lf 1810641) (lf 1810641)) (node (lf 13577380161132323242064) (lf 936856480001851455) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359063) (lf 1062952873400696868) (lf 3359063) (lf 3359063))) (node (node (lf 131403384971407) (lf 1080980466318344220) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319253) (lf 8855419053356566134862) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 74770012209160) (lf 16577650871) (lf 16577650871)) (node (lf 92369915805724) (lf 118758664699946) (lf 92369915805724) (lf 92369915805724)))) (node (node (node (lf 13892706439) (lf 16107044931) (lf 9002857885863061717048) (lf 13892706439)) (node (lf 103916399648939) (lf 1116988373152940076) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 105015977410596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105591) (lf 1062930883167944724) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 819747494782369816) (lf 972892981386952772) (lf 85837127663781805736280084)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 120959097602096) (lf 8255266859) (lf 8255266859)) (node (lf 3359023) (lf 9003074038853966594068) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 963862685005709340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 131955623329876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 122610043633734) (lf 7852679219) (lf 7852679219)) (node (lf 3228003) (lf 990906273405468708) (lf 3228003) (lf 3228003))) (node (node (lf 11215908654132681343016) (lf 92365419544616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002018649834291348) (lf 1135039055815114848) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956283609) (lf 765686706665242632) (lf 141303956283609) (lf 141303956283609)) (node (lf 119859854393372) (lf 7674737340853250474026) (lf 119859854393372) (lf 119859854393372))))) (node (node (node (node (lf 548883) (lf 95668450738220) (lf 1062950674377408560) (lf 548883)) (node (lf 30239992635415) (lf 138549740404776) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006221012) (lf 1004418174752014344) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846315707) (lf 8707691939896383438856) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 927847087293972544) (lf 9002947957855609290808) (lf 14161436819)) (node (lf 68723570860077) (lf 1135007169977434156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 860288695038050342) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 118757188304916) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 837765192095219736) (lf 8117504252211544850506) (lf 1237135)) (node (lf 5436399685) (lf 8855392014166615818286) (lf 5436399685) (lf 5436399685)) (node (lf 13429788191944845590572) (lf 1099000916571226162) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277117) (lf 103358119936036) (lf 3277117) (lf 3277117))) (node (node (lf 90068884532267570048622626) (lf 864786790262095900) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133604958691475) (lf 9150449851752004452406) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 1062963868517261392) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3342709) (lf 118758396264486) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764803079) (lf 131954482479148) (lf 1098986069003108400) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 8043708250025619996712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 1004400583371014164) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 9002893888271801679880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 1135023667417153620) (lf 972886383780216892) (lf 14429642899)) (node (lf 532543) (lf 1117005965339246636) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 860288695306485802) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 972880883537641492) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1080963973643681816) (lf 1098997070428012626) (lf 352291)) (node (lf 15772278987) (lf 131953610063926) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 882810542942093372) (lf 16175194343) (lf 16175194343)) (node (lf 3375433) (lf 945857082320945188) (lf 3375433) (lf 3375433))) (node (node (lf 59927477755949) (lf 102261024309276) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045637) (lf 8855392024062220468288) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1098999268176199772) (lf 8121147447) (lf 8121147447)) (node (lf 3506559) (lf 8707755006783841157158) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11275411590) (lf 13087801408) (lf 134154915053616) (lf 11275411590)) (node (lf 136902151184553) (lf 9150666016837537234984) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 9003074032256896827400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127819) (lf 92361661317144) (lf 7674737355146901635140) (lf 6107127819)) (node (lf 96718788228421268019740704) (lf 136347495694380) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175112361) (lf 122607492284464) (lf 16175112361) (lf 16175112361)) (node (lf 3195173) (lf 7748569341049868779540) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 1080983764853276696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941725) (lf 136352327729216) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323012656) (lf 1004418178778546244) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3391835) (lf 118760409694244) (lf 3391835) (lf 3391835))) (node (node (lf 1071961176664260750) (lf 131948912312348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 9150666037728258162766) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836756623476) (lf 118756382900232) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 95668450738204) (lf 7674674290458467172394) (lf 95668450738204) (lf 95668450738204)))) (node (node (node (lf 1319049) (lf 16912769148) (lf 972885284000137272) (lf 1319049)) (node (lf 138001394393259) (lf 12885426220) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 6936723450620822208532) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 92365419511832) (lf 1098997069488488516) (lf 270363)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 134153237332016) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 936839987327189028) (lf 3178801) (lf 3178801))) (node (node (lf 22542605918217) (lf 1116985074618007580) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 136353804124246) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691)) (node (lf 3424615) (lf 990907372917112868) (lf 3424615) (lf 3424615))) (node (node (lf 11216124835161333661736) (lf 95668786282536) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12618104422856248573974) (lf 1004384089891045384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641107641) (lf 972870987127537672) (lf 136905641107641) (lf 136905641107641)) (node (lf 131954482479132) (lf 8117504234619358806058) (lf 131954482479132) (lf 131954482479132))))) (node (node (node (node (lf 1597575) (lf 100066497314860) (lf 936852081955274800) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 9150404808059149271080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1004423672310235144) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 7674692286165279014920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 1080969474624847936) (lf 9002956965054864048184) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 954868679756480556) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1004411579695415334) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 7231952420594004721684) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 1135002771930857496) (lf 1062968272872112202) (lf 1826959)) (node (lf 180325276237892) (lf 8855419035764380090414) (lf 180325276237892) (lf 180325276237892)) (node (lf 16980484331) (lf 1004411580903374904) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 14495907876) (lf 3440961) (lf 3440961))) (node (node (lf 102266259726498) (lf 1135002771930857500) (lf 102266259726498) (lf 102266259726498)) (node (lf 8929206034056162730178) (lf 8855392018564662329398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 122610043732050) (lf 139104664576213) (lf 139104664576213)) (node (lf 3424633) (lf 7674674288259443916838) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 878301994572759086) (lf 936859778536783920) (lf 11208302727)) (node (lf 66524816023607) (lf 9298086847040151207976) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 1004410478975811604) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 972888579313844232) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 963870385950048390) (lf 1135024766928781398) (lf 8707773033276978577468) (lf 963870385950048390)) (node (lf 1581247) (lf 116554675683372) (lf 1581247) (lf 1581247)) (node (lf 2023655) (lf 909832139498405930) (lf 2023655) (lf 2023655)) (node (lf 3408153) (lf 7748515297854340235284) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 105559559241752) (lf 1466531) (lf 1466531)) (node (lf 1712331) (lf 113262180548666) (lf 1712331) (lf 1712331)) (node (lf 16040943791) (lf 118760075132988) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 1098979471933243428) (lf 3244363) (lf 3244363))) (node (node (lf 26941189316623) (lf 105559559241756) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237843) (lf 1116998268757999680) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130803) (lf 6936642379230459625480) (lf 16712130803) (lf 16712130803)) (node (lf 10939105304) (lf 8707800042780114944038) (lf 10939105304) (lf 10939105304)))) (node (node (node (lf 1171471) (lf 14362894422) (lf 8117414167024857743410) (lf 1171471)) (node (lf 136351858475176) (lf 819750793317302316) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 122606955348004) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 828743699055018004) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 105557411463192) (lf 8707755023276515573828) (lf 14698373275)) (node (lf 869299194305118368) (lf 1135043453861691436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117024664420122792) (lf 107764957872176) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3326245) (lf 9002947938064399990804) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 138546787385368) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 119860592590926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952557) (lf 1004423676336767044) (lf 17248952557) (lf 17248952557)) (node (lf 3375457) (lf 936857579513495588) (lf 3375457) (lf 3375457))) (node (node (lf 62125695688749) (lf 1135043453861691420) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330671253) (lf 1135023662652194900) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756607032) (lf 747672308155727880) (lf 1693423836756607032) (lf 1693423836756607032)) (node (lf 107214597963804) (lf 7674692304856976687146) (lf 107214597963804) (lf 107214597963804)))) (node (node (node (lf 1204243) (lf 981891933365026870) (lf 7453376419664914595896) (lf 1204243)) (node (lf 138001260109979) (lf 14630469676) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 122609505796132) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 6936741465019331723284) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 95660598984728) (lf 972888583474593862) (lf 221199)) (node (lf 125358554259650) (lf 7084387489496965791790) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187)) (node (lf 3195187) (lf 93461709930532) (lf 3195187) (lf 3195187))) (node (node (lf 31339370061861) (lf 100059182366748) (lf 31339370061861) (lf 31339370061861)) (node (lf 16174948559) (lf 138553095848026) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 1004423676739420234) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 129756868476964) (lf 3285391) (lf 3285391))) (node (node (lf 11289920815357025861650) (lf 8855220874082240544808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 860280996443275272) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 882780298319101960) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 107213658357800) (lf 1062968270724628522) (lf 107213658357800) (lf 107213658357800))))) (node (node (node (node (lf 1409359877) (lf 107215269134380) (lf 1062952873400696880) (lf 1409359877)) (node (lf 101717107859607) (lf 7822284270745919422504) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1099000913752653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 8707709954294892953608) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14228299922) (lf 113262784675918) (lf 8707854095871248138296) (lf 14228299922)) (node (lf 139101174472891) (lf 1080969471201902636) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 122610043371558) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 7748461254658811691028) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 14227767320) (lf 8707809073069113884752) (lf 4362346525)) (node (lf 180325276221448) (lf 9298276001523035996206) (lf 180325276221448) (lf 180325276221448)) (node (lf 16980484325) (lf 1004417078461595704) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 828760191729549348) (lf 3547567) (lf 3547567))) (node (node (lf 26941055131685) (lf 13825064988) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056095482002) (lf 864793389479493690) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 1098993770618060882) (lf 139104664461525) (lf 139104664461525)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 927848737299611694) (lf 1062963868517138480) (lf 11208417415)) (node (lf 35737953443865) (lf 8043744278822639026216) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 936853735786283028) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 972892977360420872) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330320810210796666888) (lf 1080983770423492698) (lf 9002947960054632546364) (lf 10330320810210796666888)) (node (lf 1581121) (lf 981902372551442476) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 118760074985514) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389))) (node (node (lf 10773348921001831055364) (lf 113256140750872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941707) (lf 136351925076026) (lf 1941707) (lf 1941707)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 936852081955274788) (lf 3162451) (lf 3162451))) (node (node (lf 91277957943850287122169870) (lf 981897974504865820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 9298276011418640646208) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 8117233999950018412552) (lf 16577880279) (lf 16577880279)) (node (lf 105564055535640) (lf 846770192460939306) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 1171591) (lf 786499) (lf 7231970454783723536440) (lf 1171591)) (node (lf 33539064487979) (lf 954858784151683116) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 122607492284452) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007727) (lf 936830091722522644) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521685) (lf 136347495137304) (lf 9002920942854914785348) (lf 51129505521685)) (node (lf 1597507) (lf 113261375242286) (lf 1597507) (lf 1597507)) (node (lf 136355549839528) (lf 114362027737136) (lf 136355549839528) (lf 136355549839528)) (node (lf 3260711) (lf 990910675210174484) (lf 3260711) (lf 3260711))) (node (node (lf 6715398561535624495238) (lf 11274616860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 138552290541646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 118760812396580) (lf 3490145) (lf 3490145))) (node (node (lf 35737416605737) (lf 864783491727196200) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 1135026961187078234) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130777) (lf 972868788104249352) (lf 16712130777) (lf 16712130777)) (node (lf 113262784528412) (lf 7453367404769078444074) (lf 113262784528412) (lf 113262784528412)))) (node (node (node (lf 10134659219) (lf 864793393975787578) (lf 7674755362948341383224) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 16912449580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 122610311200804) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 9002776801278559600660) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 113254932512792) (lf 972892981521170502) (lf 1319063)) (node (lf 5839052807) (lf 864786792409727022) (lf 5839052807) (lf 5839052807)) (node (lf 62129722712109) (lf 936853737799548978) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359031) (lf 891806189405683748) (lf 3359031) (lf 3359031))) (node (node (lf 10920724719606218145800) (lf 117653515894812) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 102157552558725185994768402) (lf 136355548954736) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 945870283775557712) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 1099008059235991588) (lf 3457393) (lf 3457393))) (node (node (lf 133603213598867) (lf 105564391079976) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 1004400582565707784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 990866690986606600) (lf 8389615707) (lf 8389615707)) (node (lf 878301994170105896) (lf 846777889042399280) (lf 878301994170105896) (lf 878301994170105896)))))) (node (node (node (node (node (lf 286725) (lf 107213658783784) (lf 945857082320945200) (lf 286725)) (node (lf 8929061901273685835922) (lf 11275075624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006221012) (lf 1004411577682149384) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 102265520914490) (lf 972891881070002232) (lf 14161207443)) (node (lf 35738222026781) (lf 100062001020972) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 122606686961702) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 909808493555744788) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 136347495268376) (lf 8707854103567829532742) (lf 1269903)) (node (lf 1035941177349128326) (lf 8855364992568851546158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630956) (lf 1062954527366152242) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1062942977795899428) (lf 3391803) (lf 3391803))) (node (node (lf 101166412513416) (lf 138546786959388) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 7896071254737473241142) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 1004423677142073424) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3228021) (lf 846767993437683750) (lf 3228021) (lf 3228021)))) (node (node (node (lf 4630814725) (lf 117660831105068) (lf 118760409694256) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 9150449844055423057960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 860280997248581652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 972885280778911752) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 116554675683395) (lf 972885284268572732) (lf 5838675991)) (node (lf 16912982202) (lf 981897974504865836) (lf 16912982202) (lf 16912982202)) (node (lf 16443613413) (lf 105014769352746) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7231970434992514236436) (lf 3318163) (lf 3318163))) (node (node (lf 1581217) (lf 16912449560) (lf 9003002014245277368400) (lf 1581217)) (node (lf 12175328519691862294538) (lf 117659958689846) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 1062972119954849848) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 891813885987192868) (lf 3342661) (lf 3342661))) (node (node (lf 59927477723179) (lf 16643981340) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 9298086860234290741312) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 134154915668084) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3539325) (lf 8707745999584586399782) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2751668233) (lf 13087719478) (lf 1098993765584617520) (lf 2751668233)) (node (lf 106115288719529) (lf 1080956277062631464) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 122610043224084) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 1098997065461956616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378259) (lf 136352529055840) (lf 8707854098070271393852) (lf 1946378259)) (node (lf 96718788228421268288241712) (lf 1080983764853276716) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175128745) (lf 1098983323848310826) (lf 16175128745) (lf 16175128745)) (node (lf 3490079) (lf 7674755343157132083220) (lf 3490079) (lf 3490079))) (node (node (lf 56628540203047) (lf 1080981565829988376) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941713) (lf 119859653066816) (lf 1941713) (lf 1941713)) (node (lf 13577380161132323242032) (lf 936856487451033668) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3408215) (lf 1098981670956531748) (lf 3408215) (lf 3408215))) (node (node (lf 131403384938639) (lf 1135023662652096540) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237829) (lf 9298140911126400680014) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 828737101985251336) (lf 2039929) (lf 2039929)) (node (lf 107213658325020) (lf 990885382684278826) (lf 107213658325020) (lf 107213658325020)))) (node (node (node (lf 13892968591) (lf 16107724912) (lf 7305793459875714990136) (lf 13892968591)) (node (lf 103916399648923) (lf 1135002771930857516) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 103360468844580) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583))) (node (node (lf 10478164998020239958042) (lf 864783491727163416) (lf 8117513256112264724548) (lf 10478164998020239958042)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 122610311200816) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 91262686642212) (lf 3408175) (lf 3408175))) (node (node (lf 1384489) (lf 981877083783626780) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 990900782491205702) (lf 7986896947) (lf 7986896947)) (node (lf 3260771) (lf 1062963868517138468) (lf 3260771) (lf 3260771))) (node (node (lf 91882494649641645491191848) (lf 1080956277062205480) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 12818571312) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 6936741458422261956616) (lf 141303956283577) (lf 141303956283577)) (node (lf 10939531292) (lf 8707755008982864412714) (lf 10939531292) (lf 10939531292))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214061027372) (lf 1098979471933243440) (lf 77978150488493595035746308)) (node (lf 65424633258023) (lf 7084369471799921393704) (lf 65424633258023) (lf 65424633258023)) (node (lf 16644776150) (lf 118760074706952) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 7231970428395444469768) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 981890282822516800) (lf 972892980581646392) (lf 1220629)) (node (lf 68723570860061) (lf 102261024309292) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 990873288056373268) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 864786790262095896) (lf 8707800062571324244042) (lf 1564823)) (node (lf 4765294601) (lf 963865984212058158) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 882810542673657912) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 107756703318052) (lf 3350935) (lf 3350935))) (node (node (lf 90068884478223274941366282) (lf 927837185984806940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 927841585239539766) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 1098992671106433104) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3252619) (lf 990883183661023270) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 136350381572140) (lf 936857579513495600) (lf 4765048839)) (node (lf 1515577) (lf 927833888658145320) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1004403881905946644) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 7674737322161552801800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 117660831187030) (lf 8707755018878469062716) (lf 12282159239)) (node (lf 516155) (lf 1135020364117164076) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 860290894329774122) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 8707709960891962720276) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1116992771199516696) (lf 9003002015344788996178) (lf 417827)) (node (lf 129207314800843) (lf 136351656640566) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 909832140706365500) (lf 16175194319) (lf 16175194319)) (node (lf 3424585) (lf 118759604289572) (lf 3424585) (lf 3424585))) (node (node (lf 59927477723173) (lf 1135009369000722460) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 8855419045659984740416) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1099008064269221996) (lf 7986798679) (lf 7986798679)) (node (lf 3539327) (lf 7674755353052736733222) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5033287691) (lf 13825761358) (lf 1062970465587003440) (lf 5033287691)) (node (lf 105565532897448) (lf 9298239969427482083368) (lf 105565532897448) (lf 105565532897448)) (node (lf 794719) (lf 105014500835364) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 747678904554389524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 2953019416) (lf 7748524331441874059332) (lf 6107389979)) (node (lf 106115557171361) (lf 138546787385388) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711983273) (lf 105015708942384) (lf 16711983273) (lf 16711983273)) (node (lf 3227941) (lf 972891878654083092) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 1135026961187029016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472298791108) (lf 138551351017536) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577380161132188794928) (lf 118760410701892) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3490139) (lf 990899676335603748) (lf 3490139) (lf 3490139))) (node (node (lf 1071961176664227982) (lf 138546787385372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 8855419056655101018196) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710259515448) (lf 990866690986508296) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 107214061027356) (lf 8707691958588081111082) (lf 107214061027356) (lf 107214061027356)))) (node (node (node (lf 1712265) (lf 16913031292) (lf 8117450199120411656248) (lf 1712265)) (node (lf 138001394393243) (lf 13825065004) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 122608834625572) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7674593213570546450452) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1080956277062172696) (lf 9003002007648207601732) (lf 270359)) (node (lf 1613893) (lf 819750796135940142) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 134155384815664) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 118758396182564) (lf 3211569) (lf 3211569))) (node (node (lf 31339370061863) (lf 1134999473395925020) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096337) (lf 14630518874) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147)) (node (lf 3178861) (lf 1062964968028782628) (lf 3178861) (lf 3178861))) (node (node (lf 1466419) (lf 7084333443002902364200) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 105012487553032) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018073) (lf 8707628889501600137224) (lf 17249018073) (lf 17249018073)) (node (lf 138549404860444) (lf 8707800044979138199594) (lf 138549404860444) (lf 138549404860444))))) (node (node (node (node (lf 1335443) (lf 107214597963820) (lf 945859281344233520) (lf 1335443)) (node (lf 101717107957927) (lf 9297978760649094119464) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1062954524547579912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7748479262460251439112) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 954876383787122766) (lf 990910677626093624) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 963875879145439276) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 945860936248999974) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 7305739396888977145876) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 12214255640) (lf 1098997069891141706) (lf 8191210140627507527822)) (node (lf 1477224662940811272) (lf 1080959575597514798) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 139104396091621) (lf 909832140437930040) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 120952453464100) (lf 3473729) (lf 3473729))) (node (node (lf 128654538793122) (lf 12214255644) (lf 128654538793122) (lf 128654538793122)) (node (lf 8043744303020015894674) (lf 1080963973644025910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 990907379560972370) (lf 139104933028069) (lf 139104933028069)) (node (lf 3449251) (lf 972878685722312742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 945870276460675120) (lf 13355786375)) (node (lf 31339772715033) (lf 954855486422417448) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 891817739512496148) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 972891877848776712) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759301653) (lf 119857706958938) (lf 972891881338437692) (lf 31337759301653)) (node (lf 1564859) (lf 1080980466318344236) (lf 1564859) (lf 1564859)) (node (lf 1892551) (lf 1004413778987139114) (lf 1892551) (lf 1892551)) (node (lf 3424537) (lf 972885281584218132) (lf 3424537) (lf 3424537))) (node (node (lf 10773096719422698307588) (lf 1080969471201902616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 116560715481146) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 122610043551804) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 882808885621522468) (lf 3359055) (lf 3359055))) (node (node (lf 61026184060967) (lf 1080969471201902620) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530437) (lf 1135012667535917120) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791)) (node (lf 13086588952) (lf 9002947947960004640806) (lf 13086588952) (lf 13086588952)))) (node (node (node (lf 3154239499) (lf 14631329882) (lf 972886383109128242) (lf 3154239499)) (node (lf 1116998273120780456) (lf 837765192095219756) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 12818186276) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 846758097832935444) (lf 1056887) (lf 1056887))) (node (node (lf 119859250946194) (lf 119852807454744) (lf 9002902928456405270596) (lf 119859250946194)) (node (lf 1153027620231151800) (lf 100067235512366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131956832239784) (lf 122608700391472) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162407) (lf 972892978165727252) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 1117024657037197336) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 13825212494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177937) (lf 1062957277017636932) (lf 16175177937) (lf 16175177937)) (node (lf 3408225) (lf 118760543928356) (lf 3408225) (lf 3408225))) (node (node (lf 35737416622121) (lf 783718697226567720) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 9298140915524447191126) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 6789149491433807593480) (lf 16712130805) (lf 16712130805)) (node (lf 102265520603164) (lf 972880885014036522) (lf 102265520603164) (lf 102265520603164)))) (node (node (node (lf 3422724115) (lf 107214598307894) (lf 7674737348549831868472) (lf 3422724115)) (node (lf 138001260044443) (lf 786476) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 122609640030244) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 7674611227969055965204) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 360472) (lf 972891882009526342) (lf 188431)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1004410480989077554) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 828755793682972708) (lf 3227955) (lf 3227955))) (node (node (lf 26940786647049) (lf 105557411594268) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974481) (lf 16107044960) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 1062972121162809418) (lf 16577880243) (lf 16577880243)) (node (lf 3375473) (lf 134154915053604) (lf 3375473) (lf 3375473))) (node (node (lf 102816619585683) (lf 9150368779262130241576) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 105012487651336) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 891787497708060680) (lf 2056315) (lf 2056315)) (node (lf 878297596123529256) (lf 846774590507466800) (lf 878297596123529256) (lf 878297596123529256))))) (node (node (node (node (lf 2483101701) (lf 113260637044780) (lf 1098981670956531760) (lf 2483101701)) (node (lf 135802102669479) (lf 7896071247040891846696) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 105013292859412) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889492541) (lf 9002857859474782650376) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14228299922) (lf 1080977173353726030) (lf 9003002001051137835064) (lf 14228299922)) (node (lf 12886450362) (lf 1116998268757737516) (lf 12886450362) (lf 12886450362)) (node (lf 6778560549) (lf 990896932522786854) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 972878684514353172) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830173) (lf 14630469656) (lf 990910679236706384) (lf 6509830173)) (node (lf 1663051) (lf 102266795671606) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1004418177973239864) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178821) (lf 846774590507466788) (lf 3178821) (lf 3178821))) (node (node (lf 33538393350187) (lf 14227767324) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 9298023806540972556346) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 1099000918718709842) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3219847) (lf 7453367402570055188518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 95668451147822) (lf 1098992666072973360) (lf 13355901063)) (node (lf 66524816023593) (lf 963862685677174824) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 1004417076045676564) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 8117513223126915891208) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598996) (lf 1135026963804553306) (lf 8707809062073997606972) (lf 10330428900450345598996)) (node (lf 35738222010417) (lf 117654187327532) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781959) (lf 122610043404330) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7748524305053594992660) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 1080977167783411736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832771269) (lf 138550948364346) (lf 14832771269) (lf 14832771269)) (node (lf 1974385) (lf 1004411581708681284) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 945859281344233508) (lf 3277139) (lf 3277139))) (node (node (lf 91277957943850287122137102) (lf 113256140750876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 8855392031758801862734) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247)) (node (lf 10939531288) (lf 882798990016774186) (lf 10939531288) (lf 10939531288)))) (node (node (node (lf 1433743) (lf 1597536) (lf 7674692312553558081592) (lf 1433743)) (node (lf 32439015923739) (lf 963865983540641836) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944728738600452128) (lf 105015708942372) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974959) (lf 945837291111481364) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 138546786828312) (lf 972891881875308612) (lf 51131384569877)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 115461539381296) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1062968269248233492) (lf 3424553) (lf 3424553))) (node (node (lf 8486322024707362447522) (lf 864783491727163420) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 117661971955796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986913395) (lf 936857586962661446) (lf 7986913395) (lf 7986913395)) (node (lf 3514795) (lf 1062960569982205988) (lf 3514795) (lf 3514795))) (node (node (lf 62125695672361) (lf 927833887449907240) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 9150666044325327929434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 8117315064743311228936) (lf 16712130745) (lf 16712130745)) (node (lf 116561319460892) (lf 7674728333653995716650) (lf 116561319460892) (lf 116561319460892)))) (node (node (node (lf 10403094675) (lf 927848738104918074) (lf 972888582535069752) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 864791188308672556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 129755190755364) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 828743699055116308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 116553870049304) (lf 9002956972751445442630) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 8855301942174068244526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478765) (lf 945860937054306354) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424567) (lf 936842186350477348) (lf 3424567) (lf 3424567))) (node (node (lf 101716168335497) (lf 119852807585820) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 138554572243056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1004418179583852624) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3482023) (lf 6936741474914936373286) (lf 3482023) (lf 3482023))) (node (node (lf 837769598262853778) (lf 113260972589096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 860288693024784392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 1062924286098276360) (lf 8389615675) (lf 8389615675)) (node (lf 864783498371137576) (lf 882806686598234160) (lf 864783498371137576) (lf 864783498371137576)))))) (node (node (node (node (node (lf 90119) (lf 1080971124227833896) (lf 118759604289584) (lf 90119)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 1004413776705437704) (lf 14564376788) (lf 14564376788)) (node (lf 16980598971) (lf 7674674271766769500168) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1080966176089964602) (lf 8117504242315940200504) (lf 12013756563)) (node (lf 68723839311931) (lf 1080963973643681836) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 860285396503117862) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 936830091722620948) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 138546786959384) (lf 9003074066341757288518) (lf 1564827)) (node (lf 1035945575395639430) (lf 9298086850338686091310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 1062972119552196658) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473723) (lf 1098971775351734308) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 11677319196) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 864791190456238134) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681428) (lf 1062963868517138495) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3277173) (lf 891803990382477350) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1105927) (lf 10939531308) (lf 990899676335603760) (lf 1105927)) (node (lf 9076653869361651925142) (lf 9298023796645367906344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 105013292957716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 8117450172732132589576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 116561319559252) (lf 8707746011679214305340) (lf 5838921751)) (node (lf 16913006781) (lf 113256140750892) (lf 16913006781) (lf 16913006781)) (node (lf 16443547845) (lf 122606955397162) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7305757411287486660628) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 864791188308672536) (lf 9003074071839315427408) (lf 303139)) (node (lf 99740291233317385788735498) (lf 119858981978166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1098983324787834936) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 909828284765110308) (lf 3260743) (lf 3260743))) (node (node (lf 33538393350181) (lf 16912449564) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 8043735284817523802176) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 134155385634932) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3359103) (lf 9002893904764476096550) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740061028098481635332) (lf 12483584058) (lf 120960775323696) (lf 9740061028098481635332)) (node (lf 136902151184567) (lf 1116985074618466344) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353237) (lf 1062972117538930708) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 8707854069482969071624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 138549404860512) (lf 9003074060844199149628) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1135026961187029036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711999657) (lf 1099000916034355242) (lf 16711999657) (lf 16711999657)) (node (lf 3522847) (lf 972888580119150612) (lf 3522847) (lf 3522847))) (node (node (lf 88858040197222780681601030) (lf 1135024762163740696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810629) (lf 12885688384) (lf 1810629) (lf 1810629)) (node (lf 13577312605488510795824) (lf 936856481008582724) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424599) (lf 936856480001851428) (lf 3424599) (lf 3424599))) (node (node (lf 855780147877691534) (lf 119853210615836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 1117005965339394126) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528440393785) (lf 846751500763168776) (lf 66528440393785) (lf 66528440393785)) (node (lf 10939105308) (lf 1062942977795948586) (lf 10939105308) (lf 10939105308)))) (node (node (node (lf 1171593) (lf 16644333688) (lf 7674728341350577111096) (lf 1171593)) (node (lf 138001394393267) (lf 12214255660) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 747678905225494548) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020038606868) (lf 927833887449874456) (lf 9002956971651933814852) (lf 10478164998020038606868)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 129755190755376) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 828753594659684388) (lf 3440943) (lf 3440943))) (node (node (lf 26940786663461) (lf 92365419511836) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223439) (lf 138552693194836) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 1004423676470984774) (lf 8255332403) (lf 8255332403)) (node (lf 3309923) (lf 1098992666072973348) (lf 3309923) (lf 3309923))) (node (node (lf 11216124826914795126824) (lf 1116985074618040360) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12617996332616565440534) (lf 107764958093380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114393) (lf 7231889363602151653384) (lf 16712114393) (lf 16712114393)) (node (lf 13087014940) (lf 7674755355251759988778) (lf 13087014940) (lf 13087014940))))) (node (node (node (node (lf 1204359) (lf 1335340) (lf 882808885621522480) (lf 1204359)) (node (lf 93694038668630720082395158) (lf 7600878305864728363048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644776148) (lf 122610043125768) (lf 16644776148) (lf 16644776148)) (node (lf 16846250171) (lf 7305757404690416893960) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 981891934036115520) (lf 8117513249515194957880) (lf 15944596496403)) (node (lf 35738221912093) (lf 1080966172666970156) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 882810541465698342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 1062930883168043028) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 95663954444312) (lf 9002956974950468698186) (lf 1826967)) (node (lf 5436399625) (lf 9298122879135705120814) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091627) (lf 1004410481391730744) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 108856349163556) (lf 3375425) (lf 3375425))) (node (node (lf 90068884532266470469812234) (lf 95663954444316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 8855364996966898057270) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 1099000918584492112) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375481) (lf 7231952430489609371686) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 118760543928368) (lf 9597689991)) (node (lf 35737953558569) (lf 8855364989270316662824) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 860290892853379092) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 972886380290555912) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 1080981571400237142) (lf 7674755365147364638780) (lf 14429642887)) (node (lf 516151) (lf 963886874261880876) (lf 516151) (lf 516151)) (node (lf 13208400242012120989734) (lf 882810541734133802) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326229) (lf 7305793440084505690132) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1080966172666970136) (lf 1062970472834891868) (lf 1368227)) (node (lf 1053962173398212802) (lf 138550679928886) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 945860937725395004) (lf 16175194287) (lf 16175194287)) (node (lf 3457353) (lf 990893079265738788) (lf 3457353) (lf 3457353))) (node (node (lf 1433647) (lf 927847081589604380) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 9298140903429819285568) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 1099008066416705644) (lf 7986798647) (lf 7986798647)) (node (lf 10938974232) (lf 972891879862042662) (lf 10938974232) (lf 10938974232)))) (node (node (node (lf 2885902347) (lf 13826023502) (lf 1098999263142838320) (lf 2885902347)) (node (lf 1116998273120780456) (lf 9298275998224501112872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778331) (lf 122606686879780) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 765693303332306964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627475) (lf 95660598853656) (lf 972886384317087812) (lf 12550627475)) (node (lf 141300197728441) (lf 1117024657037197356) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712081577) (lf 105015977410608) (lf 16712081577) (lf 16712081577)) (node (lf 3260709) (lf 8117504222524730900500) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 131948912312344) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 116562057658446) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 122610043617348) (lf 16175194349) (lf 16175194349)) (node (lf 3277149) (lf 1062957271447273508) (lf 3277149) (lf 3277149))) (node (node (lf 26941189365801) (lf 1117024657037197340) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 9298140914424935563348) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693419988264583224) (lf 1062924286098178056) (lf 1693419988264583224) (lf 1693419988264583224)) (node (lf 1335324) (lf 7231970447087142141994) (lf 1335324) (lf 1335324)))) (node (node (node (lf 1712289) (lf 864791194952532022) (lf 8707746009480191049784) (lf 1712289)) (node (lf 102816351084699) (lf 14227767340) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 122609103093796) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 972868788909555732) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1116985074618007576) (lf 9003074065242245660740) (lf 270351)) (node (lf 11953940565910645915652) (lf 8855256906177794457646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 990883183660941348) (lf 3244337) (lf 3244337))) (node (node (lf 26940786663433) (lf 95660598984732) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948559) (lf 131956025983066) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 118760813355082) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 1098993765584617508) (lf 3244397) (lf 3244397))) (node (node (lf 11289668611578869858322) (lf 7600842277067709333544) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415315) (lf 122604673597448) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249018041) (lf 828737101985349640) (lf 17249018041) (lf 17249018041)) (node (lf 138551552344092) (lf 9002947950159027896362) (lf 138551552344092) (lf 138551552344092))))) (node (node (node (node (lf 1597587) (lf 102265520603180) (lf 118759872757808) (lf 1597587)) (node (lf 101717107957911) (lf 837761896110571560) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1062972116733624328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 972880882732335112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220754) (lf 963883583041880142) (lf 1062968271664152632) (lf 1220754)) (node (lf 11658900736126696767532) (lf 981890277923356716) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693605) (lf 1004418176765280294) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 7453313349478921994260) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 12885426200) (lf 972892982192259152) (lf 1318945)) (node (lf 180324605132808) (lf 1135002771931267118) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175177957) (lf 1004413779926663224) (lf 16175177957) (lf 16175177957)) (node (lf 3506497) (lf 129749620228132) (lf 3506497) (lf 3506497))) (node (node (lf 128655344099490) (lf 12482723868) (lf 128655344099490) (lf 128655344099490)) (node (lf 8929188018558074372242) (lf 9150666024534118629430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1062964973599031378) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506553) (lf 8707691956389057855526) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208351879) (lf 864786790463569966) (lf 118761215098928) (lf 11208351879)) (node (lf 66524279136297) (lf 8855392010868080934952) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 1004411578487455764) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 8707800026287440527368) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338296188949) (lf 119859854442586) (lf 8117504244514963456060) (lf 31338296188949)) (node (lf 1564855) (lf 1117009263874179116) (lf 1564855) (lf 1564855)) (node (lf 1892519) (lf 945860936517435434) (lf 1892519) (lf 1892519)) (node (lf 3473689) (lf 8117450179329202356244) (lf 3473689) (lf 3473689))) (node (node (lf 10773348923201055662114) (lf 1116998268757737496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663173) (lf 12483035194) (lf 1663173) (lf 1663173)) (node (lf 16040911023) (lf 990896933999181884) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 891816085010481188) (lf 3440975) (lf 3440975))) (node (node (lf 25841409253391) (lf 1116998268757737500) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771155) (lf 9150666030031676768320) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130775) (lf 7674512142180183867400) (lf 16712130775) (lf 16712130775)) (node (lf 107214061027352) (lf 990910676418134054) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 5301723143) (lf 786467) (lf 8707800049377184710706) (lf 5301723143)) (node (lf 136352328261800) (lf 864786790262095916) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 14965669924) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 891794094777729044) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069845) (lf 6442680344) (lf 7674755369545411149892) (lf 51129237069845)) (node (lf 1153027620231151776) (lf 102266258800686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136354878750888) (lf 108864469516336) (lf 136354878750888) (lf 136354878750888)) (node (lf 3211559) (lf 8117513229723985657876) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 1135039055815114776) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 131955220676686) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952529) (lf 1062972120760156228) (lf 17248952529) (lf 17248952529)) (node (lf 3440993) (lf 1062958370958917668) (lf 3440993) (lf 3440993))) (node (node (lf 62125695688745) (lf 11274649640) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1135024762163822678) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554777) (lf 6936723444023752441864) (lf 136905775554777) (lf 136905775554777)) (node (lf 105564055535644) (lf 8117414162626811232298) (lf 105564055535644) (lf 105564055535644)))) (node (node (node (lf 5570207763) (lf 1080963977066709046) (lf 972886383511781432) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 16107044908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 14497079332) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 972870987932844052) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 100059182366744) (lf 8707800060372300988486) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 7822284274044454305838) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 1004411580500721714) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 846770192460890148) (lf 3277107) (lf 3277107))) (node (node (lf 31338833158153) (lf 113254932512796) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 16643981408) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1098989372571549770) (lf 16846315731) (lf 16846315731)) (node (lf 3408241) (lf 1062970465587003428) (lf 3408241) (lf 3408241))) (node (node (lf 133603213631667) (lf 9297942731852075089960) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 122604673695752) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 936823494652854280) (lf 8389615731) (lf 8389615731)) (node (lf 11275624488) (lf 936846584397054000) (lf 11275624488) (lf 11275624488))))) (node (node (node (node (lf 4630585349) (lf 113262784528428) (lf 891820483057057840) (lf 4630585349)) (node (lf 135801968418983) (lf 8043645199630836695080) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 122605478903828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7453367386077380771848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1736853) (lf 1135020368882270286) (lf 9003074058645175894072) (lf 1736853)) (node (lf 138551351550138) (lf 1135012667535654956) (lf 138551351550138) (lf 138551351550138)) (node (lf 1941733) (lf 1062972118746890278) (lf 1941733) (lf 1941733)) (node (lf 17248952513) (lf 8117396136133673811988) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 786456) (lf 1062968273274765392) (lf 4362346521)) (node (lf 58829979607051) (lf 105565330604086) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 118760075100216) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 118759201587236) (lf 3227973) (lf 3227973))) (node (node (lf 59926672416811) (lf 14630469660) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995625029) (lf 927847082797678656) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 120960776134748) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375485) (lf 7674728331454972461094) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 107214061436974) (lf 118761349333040) (lf 13356032135)) (node (lf 66524816023577) (lf 9298122875837170237480) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 945860935041040404) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 9002956938666584981512) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598984) (lf 1135026965952036954) (lf 990910677894529084) (lf 10330428900450345598984)) (node (lf 35738221944865) (lf 1117010363385823276) (lf 35738221944865) (lf 35738221944865)) (node (lf 16577781927) (lf 990896932791222314) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 972886381095862292) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1135020364117164056) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 113262583201856) (lf 15906513093) (lf 15906513093)) (node (lf 70926084186161) (lf 909834889686761540) (lf 70926084186161) (lf 70926084186161)) (node (lf 3293523) (lf 118759872757796) (lf 3293523) (lf 3293523))) (node (node (lf 96218744414351) (lf 1080977167783411740) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 9298122896727891165262) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 747672307484622856) (lf 16577781975) (lf 16577781975)) (node (lf 13087014936) (lf 891806189405732906) (lf 13087014936) (lf 13087014936)))) (node (node (node (lf 1695887) (lf 16107044899) (lf 8117414170323392626744) (lf 1695887)) (node (lf 67623924949035) (lf 95663954444332) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 122607894986788) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 118757188206612) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478020867438799962132) (lf 92361929850904) (lf 8707800059272789360708) (lf 10478020867438799962132)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 14497079344) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1098997066267262996) (lf 3162411) (lf 3162411))) (node (node (lf 8486285992611741450374) (lf 927833887449874460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 119860995244116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 945864786217418822) (lf 8255348851) (lf 8255348851)) (node (lf 3539297) (lf 945870276460675108) (lf 3539297) (lf 3539297))) (node (node (lf 62126769446957) (lf 954855485616783400) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 9298239996915272777818) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 8707610875103090622472) (lf 136905775325369) (lf 136905775325369)) (node (lf 117660831105052) (lf 972885283060613162) (lf 117660831105052) (lf 117660831105052)))) (node (node (node (lf 12013707411) (lf 954870335869190202) (lf 8117477220718175928376) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 927841584031383596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 846758097833033748) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 117653515894808) (lf 990910678565617734) (lf 1564833)) (node (lf 118211393151111) (lf 9150449847353957941294) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 1004418177570586674) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 945849385739436068) (lf 3522871) (lf 3522871))) (node (node (lf 12416524455) (lf 6442811420) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020455122562727954) (lf 138555109113976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 118761216008272) (lf 2007157) (lf 2007157)) (node (lf 3506545) (lf 7674611237864660615206) (lf 3506545) (lf 3506545))) (node (node (lf 1089973376620322978) (lf 116559507521576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 1004403881100640264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1098953083654111240) (lf 8255135803) (lf 8255135803)) (node (lf 927848736896958504) (lf 891813885987192880) (lf 927848736896958504) (lf 927848736896958504)))))))
set_option maxRecDepth 524288 in
private def p31238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae40e4436388b20d8a0c9c131032506560988194883f115420f432f85d20cba1aec45906b90d6e22c835a86c311641b04225856e0892114c2b7045108ae15b822a84ff0ad413f4279856a09e213bc2b504ed0586097816082bb04bc0ae4163825e058a0cbc131032d07f609981fc840304cc100439b85d60e6a1cac2eb0729056e097815a860f0b9c183440188ae10021ffc45707fd0ff622b83fc84470adc1114227856e089a102c133040907fe09981fe840704cc101419982620662184c2e706110c16173830486030b9c180430385ce0c0a1ccc2eb07310fe622b83f887f7115c1fd42d585660b52169c2b305a544ee296913a884f1154213442388aa108a210c4550841109622a8424a43f0b9c90f439385d60e4a8f5c13123d5467e099919ea30b0adc8c2450d825e1432919c4a10b3d48c6038803702bd1af6226845f0eaa1e8c35e922f818e0392916c0bd24571d5c35ac7950d69072e0ad81610976072a914c0810139489e23f859e8dbb1e5436e46fd8f2a1bf2912c5890e461e22911c6ad0f1148862878515091d071633e81c50229487e01f84c1061148760308018a4371204009815ea4331134349845ea4171a4c21c809111c6470490550e3a1c60ea41d28eb4a1c73b541d890e2872f0bac1cb5217851e10e45095215857201748b4520b82360a1406380e28e8b0ea487240ed8d16114490583790e921d2c3d487a30ea61d1422f80ed07d1484e24f84d6a4231a2c21c88e3241f0474906c75f01c61b0638d86c09427048c509520b819a17fc1bc8414a413181c13c4463889a118a903c4b709ad249e2958529091d23963ab87938f2a1e4a471c44d023a10e422f4237846e249c472823311c5249e11f8239141908de1208237047a249a902c4b709a544b677090ed074e44b2496c6630cd6191a1cbc57b072d23be49688eea40740ac74883a720890e5e045839697171a5c8d084bf091d284e226869308be46ac164493785d213dc247427b856a09ea496c92d047608c4509492d944a08d45c548ef925a23bc1178936a40302041cc51ff897e47f601981608727115422b8392897f12fc25d867c83e304b40f851fb85d602041cb51f98c0e09ea8d0c697234147de17583968d4f1d4435351f5845202b402551f385ce12d418251f1a1aa436c1a890e0a3df04bc25b815c84fb0ad413e51ed856a181c13e51eb89ee065a0e6c2b9039947a629b8533091d479e8f391e9163e08fc59651e9846208e45a551e7924624541198916a3cb0ad42b6857104fd478e0958051031d478624a82ee8e471d4439146ad8ea21ab239ec49b024e1cf439d87730f361b3c3c1813b048216228efc64323bb0f1c2d046af8e1a1aba71ece3d1c920e94713461388fa11fc309513d898244f28edc49f096e46f23bbc7a10f461dda8ecc69905ad475e34382c6a3ab049416b51538926454a8e9c0050d91474624f8f4ea39f1bc435451cda37a1a5433e51cb8bba17bc33e51c980a20632378c79b0de143be8e4849b092e43ba8e4cf4f09263d428e3c08b073508461578210a34f0aac8d351c585ce00e40328308a387085489e41f9803245040fc82268dc71ea437151c18eaa46fe3d186bca37b180c300848ea37704948dcc05d00e146de7888f8902d637da0afc12f02bd44f6097913c85b30acc34e824705b146d615982d8a36712842f484d2a363032420b51af8a4a075c2a5435f88b201941af51ad8c120e1c21151ab8e2e1d6e3ae875aa353049403851a782460b2a8d2c07b0031468e15a860f234314a433e519f8af6022c10051978ad6123c2da85a2a32311c48cb850aa30f14bc2ac46a58922128c796906b024e0094352813d1e5a127c8c346a58da21a9439184a320d6128416e8f2d004a4264248918305de3a741ce91910139467619b906aa3371dbc36651998e861ea435851978eda1e6c3b051958c3e0ebc2c5519389be141a8c8c2dd23060bbc74e83a5010242328c7c031005e01ac8c6c2690229462e38f876f8f1a1dba8c4c6210b15461e84b81a9200d1a8e35187870b1546162e180b1044d460e24c802307620bba8c0c5530a9e19f28bfc3a900ee02528bec49b027945ee08e80f708be1b0c3d48752a2f31b3c355c7730d5545de2ea85e10cf945d605285a922e702fc2e891718d721d743cb516f86de45b62968558a2d703f407d81cd0ce608a28b4c52f0399459e15780a30b56084c2e891658df61ea43c751638c0a108a8b0c4d122bf176c2f6867c8a1b12dc0bf821b00760582284c50d08ce14228aec07b012d456e26f850a80f701f403d8114a2b31bc43cd878286bf14e41af51578572072a328c4590a720d8a327c64f0cc2194289cc1332271455622c835e8e631e6c39846df86920d047b240058f361b7a000c005000213840c651538c42142a7edc4e109be3f6a8a8c6a30e791bde35186f68daf1b5c3ce86f2a29f1cc43cd876ca29b1e7436b514b8942128c7a841c78572071a8a4c3cd05e51b563cd86d485e70b9417946e18f1a1b828a3c081228b0ee404e5143815602bc00c5141815a02a400c42d785660b5a89fc49f0ab144f601f8160a27711541b7832906bd0b2615582c88b4f012400c45a18b4e11dc2d0513980fe15c4100513787560e7c8495135842a094209cc12702713bce01b803b022906960d281ab035a3bca899c123058d) (ReplayFast.packedGroup 6 0x6c40ca8feca503182c940528580b601c2940c0cf03f609fa93cc6b50179495e0698424a49718ac3d2c6c10f4948e606685ff04c12e2e4d28b8b2496146434b8b7710d2219c91c8429087210bc5b28b710c0a49bc92f892724870dd42ac523996ee04745c5924b0a3249e434b92390502490c9288b4b053629e41ba903b230e15640d1852903323f02921d24b17161a5c5bb8a0924ae490c4915279a4962e2c34b925516ed49be21484390c8e164c5b24b8b854e4a045bb8b7f134a10ec93c924b0d3e29e49378b8b207149be5bb8b7f2502269408e868508761184925869f247229e43a986e324f249ec5ac926f250a2b9402c85270316068c1a5903aa50b1a7c1a59186a50700cc0af5281a4f2492c34f8b7724ff49ec93ec36716b149ee296805f22de0cec8aa527986ea492a93bc4b702bd49be9258a79171728245c581cf240e2b94297913e8d6703a435980baa4972ddc937867f16f6282414089a5023a492c5a581e124d61c5c3ad9276a4e30e0420f524b96ee269408e926f0cfe2dec504869916fe10ec1b6846124e20a043aa87590ed61dcc315865b24961522937ca0916f6492c14089a524de2d2c08d869124d61c5c3ad8b7724ef0db4231527586521092939d19b0a1549be4d2926f16f60a04939829b16762ddc93a8429087210bc5b28b710c0a497c26d5275823a1a3c063925d08c149ce5bd8b7f0d060a044d2926f16ee10ec08e846124d249c627f8a78a4df2dec936c36d16ed195e06986110849153604880e28a8f153432b8546a4d7046c93352698eaa1d643b587730c56196c2a152678d220b22932c05300ba2b9429281890315498e02e9156a4c31a4c164525f8a36166c32352579412492c5bd837524ad49768e080e4a4ab0db41b38b7b16b214648b7524180ba4902928c693059246ac2305239924626945bb811d141249542148439085e2d945b8925d247144ee02f913aa47348e492b92510a322dec1b68f10a4a348e430292510c8e0f2c789525d86ca0dd41b88b7b16b21a3c925925b8a464966924854aa4ab2ddc50489a5023a48e492192551e2a495e504924b16f614642ac866d0a56191c25084d6a4ab0d941ba837108ba2dec5ac87590d1e492c29192538ee6152a921c11d0c8a490c91a845d0d1e0d9c5bd916f16b1490e08e82810eaa1d7c8df871924862d2c14d8b3b018e038c048844716c9490e3499242a4a348e4302886910ce191c1a6859b0b260ca47888b5906d62dec4938558a49f4704230524d8a460bdc1aa47818e321e02925c1dd14f11ace8df86b2a4931dfc23152478d721c5a922c2f70631490e11d871a8eff1d6c3bf5239a4720a9a920c52f22ad48e691c917ca47f14e48ab41bd8a4e06f291ec4a3096a135a91cc22d247148ee21d8b76a47328244918045134a04645bf828116ee1a1421d92350eae1d5435a91bf017e03c407252378bf610528ffd2350c5647d63b58754a2f714b489d917b22a9478639186c4a3b71d943a951d78792027a8e4c02f006204528d8c0f70ecd46862968360a32b1da42385189893e48128bec125236945ee5b8831d0bf61d428b5cf0d09323c628b3c43b246944ce1d28e809717073c0ee8ae5242a2dea477c08b0af6080a04ec00f01391af608e86bc8f5b04bc5c541c5857207120fcc2b703f11eae226917a839704bc0e540ed8b5203b23d4c2b723e91e9e09791fe8f47438c875445f8d16117a3d0c49323291e7624d91888f3708e48b347958c06468211bc23711dd1e3609791da8f0f0aac8eb477d85ba47823bdc4e523911d7634f85588ea3113c8d8474d81fe45aa165c02122f907be09681ee826b049c09a41bb85560b2a0c5c2b1037504ae095818a831f04ac0c7418d82560632193c2e1064d1186226846084270abc109414d825205320a4c1290291052e094814a828f04a40a341bd856206f2191c2e10645083e157820e8277049c09d4137824e04da09ec127027907ce09681f28e370aac89942c785560b1a162c2ab05890b0e15582c285df0b74177437d85c60df217ec2df05f90dee171837a882f113c20b435388a60d4a361c71b0d851c6638d87188dff1c6c37f40f78eba03da35fc75d0d7d1c363ae874c8d731d7435c46d38e1a1b4a37cc70d0df11cfe3a8873e8ee71df43bd47398efa1ce2397c77d0e5d1ba63be86e8895f1e5425747478f2a1d1a396c7950e591dae3d187a08e971e8c3a547058f461c123b2c7a90ec91a863d486a08e931ea43a447438f521d0a39ac7a90e691c0e3d487028df71ea437d47698ee61e1a3a7c7730e9d1c2e3b9870a8e031dcc38047338f1a1cca377c78d0ddd1bb63ce86ec8ec31e6c3b0400d8f36003239dc79b0e75197e3d6865e8ecf1eac32f47658f4e197a257c76b095d11c63b284708ec71d8c23847618ec211c2363c76908e11b163b3847081ef1b1407b46c38d8e03da350c6c301ed0036350800c84c30ab41304415889e10521f4c45107d10f9e22883e687d711441f5435588a60d52192c2e106490c86170832086ff0b8c1bf5235889a117a22dc44d08b51176226845ca433048c90c5209856a48228b1c45522c547f609791fc926f04c449b51f9856a47e2900c2eb2401474625191d0a38713048e151a78d26469a8f1c4e523c5471e2bd91c6a3070b748c151ad88aa46b28b4c2b922d1452625191488393)) (q (ReplayFast.packedGroup 6 0x108a977c6950b2e17ca976c05b00314bae2e0822aa5d316c40538212a5cf049496fc24b25bd4a1e14a8189250d4b9621d80e4a5c702942d483e8a5c33d0c70d8175203528e621d8a38a5bf1a748da4b4b851a2d2a37fc46325aa1bfc3af52dd87fe0edc20052db808a37e28d2c13123492f2e1b68bca937f0db41b389bea5b30db45ef52d7823a0324217925da4ba48d2044c23901114b5611c80a30b56084a4bec97d158e10bc4c2497d885a10ec4be52d381621002968c42d11b94b3e09080bea59b16a42e652cb81460294541408981464b22042c089010a0452964c68b10cf048443352c782fe135a962c6610c16183c89f848ea4fb0654298927c978f0da45e34bcb86ce2f2a961c53900ca0d8282dc0a720b548e6141818924711c4613082c90e0a1c42960c4ed0329136e2b885a289b3136423984daa57f01840ab81cca57b0e041fe52a3a54603440fe51eb8a7247aa951d19f254607fa95cc4f5032d4ad62fd862aa54715e421152938152088a936c1f524391ce639c8758a3eb10dc09091f4a4c301fc0fe524b81620ffa8fad23523ea18a291fcdfd061a40c2915d21d039947ae03281cca0b716c41084b8b86be47ac4914b7f801e025a5bdcb8b0e6d2dde068811496b309148da86630cca29e23d2c7a501c92d2e06385fd2496039259dc7a50c512b9608284249413053c0e481c70ce6282253cc14f039a28260858228934b130401f83069247019491f405396ee28249368b7b124629e4029926d16f649ac5a58293134929e65ac8b7e9413269453c8b7f141249b45bd8697256929e621d8a09a45603f4029926d16f649ac5a58b3b124601ac53c81d103b62b945049169029e09448f38e0320be0d1c188905aa457014c9368b7b24d62d2c59d892306ca29e40e881db15ca282402e9169030201c2861c2b525452dc68618eab0762429259dcb7724562dfc5b889a525722d2c08d805314f20a3c93087170d7e4af45bd86970a3219349498607253a2cea915d2b916962dc44d2805324552dc65b88b76a2f704140384b71a5722d2c349917b0852269408d844516e229e4064828f256549b69368922a4fb13dc8aa517b934a4ae45a5811b16fe4a6c38b870d0852248c5bb92bd16f649f4491836500be45ea95ec36d124549d63029274a5732ddc491805324d60db45bd40c1823a024406088e2a4770f5c179505d80fe026a491c92300a6269491d92b923b22d2c53c828f03a2076c0ef8ae514122dec02e9169029e05fc82e52b9a57229e295dc475090a168a92bc195032613dc92b52b9a4762694491805323b2404c1478b4aa4772dfc4d2892300a64ae453c8295247642da95cc9a52572248c0298a79052a0d2c85c81a91e754ae64d2892300a64ae282ed1e720b94ae653c829520254ade8a08252a56b1464949474b8e961d52959c2c901ca4ac635f8716a55f404c81d81ad1e21248e1ba8922a55b055c0fa8018a4d71a7c8ea4b2d819e0452491cb77165a04844914b2d96f62ddc93589a5165a2d2c0ef8a78965b2ddc347805323b22dfc21d92950eae1bf43aa876b14f2014c09282d70cca47645bf82d303ba074c14a84ff14122b94315805d0cb22cb40e6526b96f60d0c4d2805314f24ab45bf91d916960a3c93551d9824a4762956c43b052a4062915c43b05264062060d22b01814aae331866b0c994aa628c864ca54f06247dd52a58a4e0d4a951c60b04f615d62ba867ca543149c0c54b2d845a04fc0a78b2d1246028c109529f89ea066294ec0c7050a039294dc2930d0e0b2294cc72d06314a5621d868508c14a4e0298429085e19343028b70a50f031c2fe8260a4f313b40cc52718d0e49be164862b0ed61c42932c463063649563978758a4a3053c114810b22d12e2e3a383ea96d749242a448698eb6116a433c463245602fa029cb7700a6219c4348b7b16b31a5c92a486986da219e0298b6b053a181c5a58b5916f61a5c4d2811d14f22e2c140886910ce14641ba8559230e132c4938ae524de07449284b6b80a62d645bd869717160a6c09291b516761a5c53c851906ea4a1c2ac91870a522b940cc81891dfa06a47e04b59971629e493281df16964a5409291b5048a2cb4116892300a60a6c59d81d315ca017434789a505022d64038817d16cb071c0e68533032d2d660519279023a0dc45ac84630eae1ad43a380bd251202445b586bd16ca10bc1998b710c0a49c2932c9a505024a4c4d28053252a047453c8b8b0536049459d8923236a08b41228b2d01464a6434784630eae1d4c35a86e3017e49940218070a5331a3c08e837124b62d6294bd2530eb149e608e8429088e11845b28757012249e294aca7900a61a645a581df00a626941408699252749ac5a55291a5164982923c2c7248e02fa947d141045149ae348811b24d64a2e38b875b08c549fe02c835480a72dfc4d28b7714f20a9c152928b16f60dd4029869f24fd014e53c928b16f62e2c21d8685023a11843ab87530d6a1d1c34f8125236a0914596822d124649ec5ac873501460abc092811d089a21a44339289017e02f45b58043012201c48dd8b6500a6041402d8ae50d42006429380c9070a0d4c5b8831d251b1844213528b86da0a04934c43b09fe1a1408e926908c14a2617b85b1014e0faa290c6f10ec207c42d785210ec94a1e2ac9187207614a40bf8ae51f66) (ReplayFast.packedGroup 6 0x158466e4c01804a4c5c61f82ef0e4a1b4c6048c010be23692604c025181204ea61fc3a71b22179c6cd404da62e01341d383b11802366a026c04d181230d60128c18981330d4086424f85de462c283404d856e0acc026824f180200940b28ceb182a04e40cd93111989013615a82b7009a156c0ff479d82d604ea026c2b70566093c1168025262e0ad41598165030604ec02686cf18121da42c58311061a18546bd8d5f096a31ac6cb879d054234ba228c2b5056e07fc98b8c3f180231241d28c27090a30846128025021a059c0cd8d10809b04ec364873b00ee01342b0845106f9344660a8138809b013409d4cfd83060adc15985f104a931ae24f933a98030ad415b930c8b93319c98b810d17ce3524618802118d61724026813b1703059c669404d8ac20ea403b82e3021a04a415486c90da21b3c39d86ad0ed20df41bf917f012616242c585a9014a17ec21a80c902321a042e891750f2e00a438680f7001a013420b45c98ac20ea40108077021a0ad415b82b302d204ec36486d10d9e1b3439d86ad0d4e1da4377837f22fe024c67e85890b1610d405b8c010472172411f806d1702334c6a28b4b035215040f54cfd805202e40234c6b83da4cc2633c2b5056e498261ac16702d23332610c2b50572066260cc13b182b4c6c3684c11995e30360d88cd297fb04dc5f4d19b0a0d0c8e0d481a3194904d63648731064504366109325056e0ae48f78181021a31ac5f6830d061e319c1a08c70821b4d3461082b7057247bc0b2818117d2043424e8497181a2ff409a4c0d981a334c1a48ce6981b4c440cd93450692330a5f9cbf503362fca5fecc21269a0adc15c91ef021a126c6068497093a06045f484b7264a1b445fe8c01069230525fecc111ab234ec99e8d54821b0adc61082b923de06049a68be902ca043409d4be980424cac5f4410d821a308415b82b923de05fc0c08c3518322ff261ac6d10e464d346109325265633f4177830d1aba30d41d683431ac933f6610934d021a1b44606932b0d9a1dbc25b93251822356469d8cd3267a128418793451aaa35346a285e709a214f4199850709be34fa608c6ad09460bcc67e839d1b4a310c1df80b91822364267ec39d07960ed46248d9b0172304603b8092981b0adc15c91ef02fe349c2508d111a1a0bcc1e58d1e821b4d3415b8c21057247bc0b28c0d265604ec9a68c0d0da21c8c67e86cf0ed20adc61082b923de05fc6088d0d09460adc61082b923de05fc1798d1f073a043267ecc21264a460c1868c3498231b3c3b48c1126a63032608c4a305e60e742bf82b718420ae48f7817f0cd219dc159810d0be6479a086c4a3056e308415c810d096e058c0079325056a19dc17983b5080210342e285890ab6081467e4c0da69a308415b82b923de05940c08be9004204ec36486d10d9e1cec35687230ed2460c60084a3181a0bcc1ce83b5078a3024608856100ee45fc2c5843506fd4d4e366876f093630849928d3b19a64d141878d45068a0ccc1a18d551a7e35449a8c61f22b5303615b8c21057247bc0c08c0ca643187c990534f8566479a9a6cc21056e0ae425b8b7f02c5357618683111ab94d2e1e793498bce103a9a3c39d01354d160cd9311195d4cf6250830f1a8a4cf46a653438bce134260cc2b70566303460c93418bce479a99fc5c50b114cf62f3933b8aaa1342688c2b7057247bc0bf818117fa4c941868d10a67308e411f8a7ca66f01e40065335a2e202f297ec7690b1127e697e89f8a66712142cf5331856a0adc6ac930d19e54cbe15a82b9265b13dc0cc4cfd8ac6158468083b519f94cae00e801b18394ca6229805901ed4c9e39f86d0a64b0adc15c9323898200fc0b15321892e04f48cd915aa63f0fb498ec035060d139602884e50649191632282a2a6371c8c17753198c2a0a8a98bc2b5056e022c2bd8204a62b2edc11c8b88a6270dcc0385311856a0ae40c9530f953a08c45445279856a0ae493c4c4d8126488c2c44c2198423132986c57103fd2cf61428b3ca5f70ad415992fb013d4c162f5825099334c2c09d4c219842326415b82b30be2094291dc4a10b4547ee2b7863f0b4945e64cc8997050e269a650c021012645e409d4c9d87da47ea64ac3ed191f12d41834c8b8ad201e41be4c2199160adc15991e71842179c64c4c87894e0f2c1794c83894e48ea610c2b70566322c8f386690cee32842f98c9d1842320c0129149191d320e6458ca1056e0acc8f38c9d1842320c9828c870ac6126c2e2816502761b3c3b48589073a4c04647809b074a020464a4c9d856e0acc8f38c83260a321c2b1849b0b8a0594010813b0d9e1da42c483b1075e323c1a38c9ca60b320c0b282b5056e0acc0ff919f24c215c464a8c2119420ea4010849b02761b3c3b493050b8a09448f38c8aa6171624981c7690d9d320e15b930305662c7c4fc82b919062b52981c2b7056609349815309894e0bca983c5630b110a7e320829ea60b0ad415b81ff0ab615c42c48ca0a6070acc97e8c8aa603128c17952ff8ade480297ed2fd045e08d448b52fd91c208c44fd52fb8b2e0a82641c1d519054be615b82b90066056a8d0c37323414bde37d870e8af31c6432f439188fe0c141c841c9826204bc0e44391872210022bac5790ae918ae2fe862aa5eb008409a52f3a46a23942e952a580b24a92978c0d30c22))) (q (q (ReplayFast.packedGroup 6 0x349e1048c90877b0ef41ca4d2382461a4c0dd91ab24310e4e1da83929a2b115c22c8c9b243e358a688c17d17e52f9e22b845517cd343601a804a9a13115c2064d05873e30646a74d0389da14725b5c68f16d533ce2b8807f040525262b0894922fd33be96c8bda998b115422c8351082626ea661c1210d1648d465fc8e50ba132de2b1858a9967115c654cb1f0b11316626f841306410e4e1c9847705e530c61df8b8097a7115c22c88d48d471a8c3904bcf87820e524e2c455138a2f3c2178bd2985f115422c8c2989ee0cba612c5710405308615487249833115c2034c1588ae115459a4c1188ae115422c830108fa0cba4a9c0251a21253611582509293488c2c546bb8d76254c4a4843b1299254e217843512a5303602c92a098134a5c2304bf98376494c38a4bf38066012a5f3c08107350e5622b845507292e062b78392872b02041ca4b3585d6471a58fc5c50819235601a8302906f16a4346823f03761bd638986e18f26174236cc61101a609f236bc6870bf649ba127c4df092a093a22fc44d086e160c22f88e50b991aee46a92d111ad19161df82f28b9301d42b18093239e07ca2b3c259032d1596016814a8a4314f426a446588ca07ca282c40f08ce1a6c33e4467881e16dc20341e583ca04e2191c3e508150aa63578092853f0df42c483e50b8a102a14cc5c325a5097e03c81f308ca04f20f3c14b03ce1bbc36c425d82ce04e2105c13b029a07968a686ca82931b44391812b804a127417740d9873a0bba027cc3f009e04ac0a4849d004a0e740f28c1501b1079624e8025073a305459a41498256013c61f8149093a00941ce8c15093a30220dac1b119bd052661f812b093a0094027839d009a04340a48505036a07941f1820b19fa2fe40b58c1884171414988849d004a043415c820b198a33ac0cd81b114a1082e988810d0ac630342e4816b027a33f45f941e5856a0acc32241b5a62212740128c25182a159409e4149873a12740128149163e4c4414c8cc282934c4424e8025182a0c8c09e412b809e0e7461f804d021a0ad415b82b319e630c40a4820904160834686812b053e119c6aa81b51ab20a842cb8250836b00840268cf300ea4c4465781a3027a1b4435680950126046436686ef0d9e1da436486f109c20a045f3810d02520aa415c82b30ac607cc2c587a104ba097c30c856701ca334c0da88370d76059c29081e488cf04342828d590ac62e04606429f856a0acc24d84971ab20a7c6aa412b99e6043461881490412343403a80211a561b5c59a846708d2125c6aa9279195e068412d92f503e6050437a86e102551b5e6958cf3186201d4010839d056e0acc36886cf0d5a1da404a80dd1aa21b5c6ac82510936158c99f46d7878e35320a4c10d1702008403a810d18220522027cc49009d11b624d8563027607c4232c6f10d91052623686c9027611a423281f10dae0522236c6d50de211b2608d31118213036010849b0b9204ea385c5eb23bd1b1e250856f0bce168a31fc11b2565172615a82b30d9e1da46a4456783e207cc104825d01ca4ac43c345658336309a282c2b505660a7a14cc19b19cd0a5e0d181b7893a063e0128b1e809f30fc0278d2b004a127406c86d10e4606dc69c877d031e4c44656418f985e06dc69c8025093a03643648005021a04a40d1818f1a5a17243bd41efa6521d9a0dbc025093a03643649279195a00140868129199e066c0d8877b067634b20c7c3ad067234da06cc10d0276059c667404f987e013431f8c31009a33cc08682b50572013c657825b181a2b5a027c07500424cbc93c8c211a7e355426e8475090a0b8424b8b350d921b4c37880d90c2a013a06cc10d02520ae42d28d590ac6188436381f1028a2b9a027c02117ce125c0d68b350d921b3c36680050de21c2c3b7804f195e34bc610404f80ea0434154825b09c204ac0c781f3052e0a640f78505037206dc02785650ace1a4406c820b23612cd6086813b027a059c0d0931119492c7e60a813c8c7f18fc15a82b3166a2d041418a6e8c7f0adc1598b1f18520ec46848d010c7e4c14677463f98520ec46848d01075a340c24e8025021a05a409d86cd0ede31640d08ca90c2a18fc6828cab89c2142a654c5e70b4131669888ca8963f043462c8d5d074e0ec41d68cab04122c7a655ccb7093a00946598d15035a04f4366876f19550a1e1438a6a996f49e46628cb7197e12948fd4d159b5a348c6cb8da1198615bc2f58d27184132ae26f8caa996732cc9978c211aee35bc68a8475090a17ac2d14cb3997e0ce46594d2788ea168a655c50b0c2a349c6628cab197617ac2d04d278a161854283853d184211f423a84850b4a349c6d28d5f8be213426aed311184931660d0825b056a29a261fc2b51892318c0268c592622314412d810d057230fc56b46f983e61be436341b5821a0aa40d981b52361352698c858a9a8b4c6c3c44d3b856a0acc1504d2f89ba142a58fc2b5056e0acc58e8b1f050a2652633c41306fd300625a931e88db052423681f0809b013415a82b703fe3004624c2b505660a72600c2b5090a0ae40cc8c51021a318c6008c3f83623152600c2b505720acc56b8ad9050a261a2e4c1b1199d114636a814a809b07b4026849d09364cc2026cc670b92114402685c5004a4c5c0868c010762460c39287210da61da409d858902ce) (ReplayFast.packedGroup 6 0x9329d7d3ab275b0d5c01f8304a5334a6439b53ab9b963d2c1868f549ea70c347a953a39e621504794806d09463c8c0c28dc527461504794847508e614ec1ab93a0a7530bdc548524585ee49141f593a78e861caa9cdd39b15394e96239935ea5ef4b5497b82c6a74714e40a891f327430c34792539f953a07641188a63029e2a229cec23311ed4e6e0ec8a62a7334e540f08a9105ee2a529cad39513b9055e8f9830107ea055c114537d8d124df29cbc26916c94e5617b89e0a72701144ed5391823e31929c7c23f0482276a9c5c11d17bd4e1e9168462a70b0bdc1f55383a70607640f089d4a707276c0eb8a56a6ef048c632536380a64786535823f11e9476e23a866d0cca19cc8a58a4b054d46ae8dd807100be14ea8a5c05d26f201c40cb826301f625326e8d21923561c6a632c69325161c6a525c3430c8d21a62ff91da8d83111c32344fd810a0e6a15fc4750cda19949b184fd057e06ac0cf8f211dee1284324819503821b044348c65099a292a632c1ab033e3bdc23a819503823ba40b6853909463cd42508f450cda19943248a4d145e187c7a0833906863ce479d83511e6e47cc18880351b8d21a633282d516911b060d5854127163cec0368184857f4d8c53b866509fa0b5433686730a8214fc36084a10c9221a454f938503b20af415f84cd14ca2b4c5608acd17bf32fc2314ac18b5216ac5608a8b0162053c11448698942150431286211ef20d0c7b346c18cca19b4250864914f612849c18f4489fb128427e461d8686193230cc5eb081d13f6116866d0cca192427e81ab0c321b04568861d0c4a18848a58183099a374456783110ba61e5c4348ac88d8319948ea866d0cca192427e86c10c422f7a630c5ab0ba12f7e0d58a7a8dc31d5c2d586e08d8314fc2a08619035608b426686c1153e2b4c15f85d30f2e1d6c2318acc8d8315047b3862506863de230cc1ab14ee19940d593850c4213642f88f7489fb19b43328649045a11d4239867b0cf23d142518f35270e067c77b8197032a14e40e184fd03064ddc6e3861918c20c441868f3b1e6e01bc8f9803d022a034c5ef83430d823d02630c61f1e820d0c5d7c3111e7518662a081df09fe3cec1a18333061a3d045da8f3f1e6e26e42178301175e0fb4069842689fb19948ea8665271613f452681db177113f6332938b033e3bdc23a819503823ba4094853909463cd416e8c6518c2124428f84fd0c32187c30b8f4106723ce49c781db12d2046c16387170e1e1afc3b280e90aba12ac8f09182a71f288c5d0816f0686371c79d83511e6e4e3601a91f2a717077c27f81dd23aa289a9c3c22d14ee19948ea9386a7130c3479b53878a8214fc9c18a9f159a1c6c091928aa70b27a40f091d5153d4e0e30f8f410a820d0c79d537f94d607844eb536389424d8a9bac24111f14d8e7a1866d0cca19249bf937726ea077c9b15375a6ea3d0a9c0c30d1ead4dfe7a1866d0cca19249bb937394d64dcc53d537d8b56150c2e8937b8f261de29bcc05d038d4dde33291d4a6eb2d3414a8998a6e70a4c4b853718eb21dcc2a1536f9692292e029823f124123b65118a4b047e23b29b6d36d176e074458c536d83be074c57f536b838214ea9b4c08304014d9e01a8304a6cb1bc40f9536396fa0a544d153618a724b4a9afc3710a754d7623a92f89c97289c14a895c9c8f392c3118e46a6b701d48e7535993d2256414989daa6af387430f8e18a5f307040ca4bfd892e2ff212fc56904bd4b1633692c4a55b04cc95641f9891607e22c2c4930b09117e340845ea5cb047497251f58d0a47d293dc37524f51e9e97c87a6a5b312c496c5261823a4982072c42f01c94d56010813aa6a70e8c633534d892a456a994c2b12651497e223925ea49b0da492652ff8d3e46d2959c0ad256549be2e1926e8c8b129c3224c9d8772327294dc11b25354a5608e9294a4eb111493a42cb824e0b2a38dc6930e350f0e1e192fea343017c8d05345909a0d9c42c533f834e066c7e9533d903a0d9c41347fd8ffa07440ea87f08ffb1ff40e78818831f12741d6818e92930ea44a4518f805e00cc8c7933b96ca064a925c5c324954cc625884b30cf908462d58210a65f118439c8354a657011411a92cea64b19cc336857d124d4c6e197834ca633120423c84d0a6074c0c188830f219d4c0e717830b1c490e4600780ab07214bd6277832ea5b3139c24f848ea5a712e418252d18cf619cc22b80af07fe4b3601c8114a567055411450d5a1a6435430f90d0a56304340b5816717e94a8622c805f02294a7608f80bca4df4b4c05883b707fd49862179234a4a726645a08091122d490e298848ea4471994336864696ef11545bb51fb8cf2199c92140e58192047407251df82364a728e9c68b259925260108948998f35e46178cc6a39f158c0f84c6780ee319a8e3c56f073546c62b8859ea3371d0c3c74c73868a31ca8c5c68b25ad1dee09382cb23a61dea654c13b0d9e1da46544dad8bd634226cbc36716e935de0d48c849acb0ea42c445678de204b43b081f309ba159a6aeca4506ce28ba6acd303027535462cb82a69a9b00840494c8d88ae1164689921f19192f8e10a81fe8d832f8c4e843bb87762e0232fc6c10cbd161630f85849a9306c40f34be3885e2f8a69fc519054d2b162178ac480ff01fc04b4d2f87923062696c4ed032d)) (q (ReplayFast.packedGroup 6 0xdb408e843b231e3ec47bf833909423eb43bd8fb481cb055c2cd89d70cca049416b828102ea19b44b88dd723560d941a1833301d22a3c5668ac70d1e0474217924f01c9375e332812505ae4ef48be40e98cca049416b828123560d041a180e8951f4f4421240e994ea10ec08e8e27231e12840db83b101d12a1e844806d1c15166e0ab89d702e64dfc54d8ac902461a4c5438dd705021c6c4c087170b361d6c90c4a87953607545308539155205d40b3817315a22a1c140871b0e2e1d6c5474e498be213622cdc66d0cca10a421c86470b362ad26ebc66d0cca1924326857f0b2a10a49798ace951f26041b39294950f0754530869302462b4423c866d13020a4c21d82c70e261c5c37e86bf23be4b9454780f1018609ec13e81ed26ba083c6eb8a8700d649b2074ce4900da4492073c0e701d603a232fc44d0cbe4b92071c0f101c54d9637e8210a31f10ec94a90d3a38203a2865d0cb0a8238a47d2918f21a54d861d881b6a197432c7cf8e21231f00ac256814a95fb4f9401f936082af2bf40ab8f1b8cca45f23d3c40f081a0ecc20042bf88f211dc339874d045249b49d0822482af463c0ab8afd0f4e0afc033806b0942128c26681811e364ee4504d39714114be60cf8ef4a38b033c2d34a09a3ce11e423a93eb1411463e0ab8afd0f4e0afc332917d13e601b4033806b275e128c4f9853908ea4d7497c91c5271a4fb278dc47908ea19ec33c8f311e663c8c0cf8ef5032e463c12c82630032469478d80731ca6158c8c193650e394f5e346924682af2bf4332917d02ad476e0298b2b047224820abcafd0f4e11d42398157030a128c8ed93ad27ae06549f453d788e64eb425181c127d1476e251847525f2476c0e093d7062247129dcd3b703be074c56c539994320dac510538197622eb64da918b17594b461208934949700ec0b041578f4e2bf415f8a4b0cca19cc25084d90be6128c4f9853908ea11cc0ab938127324fbc9bc92d104494e664f985391e8e4fcc2a093e29497128c25089f308e64f6403793ef06124ee49cc93f90cda199452593f0a7df11cc9ae93ad27d34f5c8e2830d27d14f663328673094213642f984a313e614e423993d927de4fcc8f98301001e100c04c93f527ee4fe66df8a06a7ef077c2a092531cb54fd67918dc506223ca29f9d3991e8e15046ae8dbf82f205b46df53ef88ea4d7497c913d27dd4fc60ef81dd09fe289a57ec2bf15fa1e9c0c184a30cf619e4025806d006a463c7a993efa38a4fb618593e8a7d749b40cb4945928a0bdc49e5247823e491a8e2d1c51e9d4fa677d819f1ead4f86477822aa77b01741668bf3275d2bf63d3847508e62bf429d837123b7128c23a819527ae3d4c9ec8311238b067c77c4afd857e1e9c57e817f099a11e433d867900ba4e5c9f091c523b60b349de8114a3b70afc3d391db15f94f9e2228646a7c32bf40bf84cd08ea19cc8dd914aa7b7372c7b083111e954f668e88dcf06223d924f9c9f303be074c0ee89ec95fb128c116828108ea11cc26c85f115fa4f6c140822d09b217c457e91c5894611cc9d593ad00de0c2257ec47527c214e402e91bb00e2045c9ec93e327be4712511c0d304fd27ce57e8a2303a227ca9f2c03f02bd47166ae91c4a7c711d497c8d5d03b62e865d0836717614f860ca93dc838b19b433c86650ce614340e253df9b9605bc77653dba7b614ea9eecf73033e3c029edc35727554f667b085411ee54f5e6e793d5833e370297cd2f91ea54bde346811f25ed3d4e7b2819f1df91bd637a82c69e8f37247a98f46a7a74bd41a65397820a4e5a9c2c74327094f4606982a487eb00f41fa8306a79f0994101526da28219ec33c8673022a49b411553cd9762074458a53b79692074457153b596922dd449093c916ad0c269da93cd06112bf60ed81cf15f947165228c6514450c2629c867b0cf20c248e293b6a76b14e49da53cd8a7219ec33c83f525a601848c653cba4be103a9e3c123278d4f2608f93c786ce31929e2c033006208aa9e0c12108c51e9e3d38a76a7470d0403847a78cca1e9c8be937f099a4d8c9d153a18152080a9cccf2327423712968c263032d1e9e9cc822d057e4b44021818309b2091c2f88f730a8214fc3d393c1278723cc0eb88dea7834f040eb8a53277e297a9e0c9d913c64efe0518866a6bf275c0eb8a508f4f060c26c866d0cca19e412387a7059a01749d752d1857e4e64166847508e64b44125817f23564efc9af5381a3a24e046e753bfa35601a425184750cf619e429c9379032e09a408a93bf275600f496953bf88f24ef68a1840ca77347446e7830d27723d5a8d5c47508e646aa9ddc12117bd4ee633d86790a7247cc03093b7807a46365b2918d038d4b4625182cd08ea11cc26c82470be23dcc2a093ab1ec244f41ab80690a764b4c9688300a76b4b4c180806125a34e5c96853af809619ec33c91c9272f4e5c9bc5399857e11d42399399030613340bf93af276a4d7c8edc17f099a060c25091daa76b1504116828108ea11cc3398eeb2296065429d8efd00be06c40388a5714be045c63253af82fe13340c184a108ea11cc8e88dcf061a0c447ab8f6506ae476c29d5399a706136429c85f1275e4e349d893991ea94ece91182a6a763492c12653afa706128c2398f730a823d849d793ab26f2017429c867323e600f45b282630456) (ReplayFast.packedGroup 6 0x4f5c05f82810d6e1ae432487730f2e2b342a186210ba5036605080a304522a12023c69103b20604021867306da4d8c023890510ce028405182291511011e091836d0d2219b4332851f0ce62f7c2318c650eae1d6414087930ee619242e985430c422b04532402788f611e447c8a99153a0db4044928f14f9001e53b80d9000e0d9423d8027008d04d6207838108190366239800708f6055c0728185275a133425184a102ca011c0d7853902a20704199806f00d211ec23c84910cf619e43398343003201ec04283e1081e0fe406c81351c3e379c715877b1b6904d601281390da21c8c1778e3d073e38ea06cc3e1003a04e436886cd0e461dbc50e80d90c2e1e8c55082f7155d036618682ab0ef9011e23a93a5000f11ec072816502ae11d424884730cca051c0f2917d0946133406c853b032a017c03880fb008e13349cd8689030a04fc25184a102ca049c248851f003a04e436480071b16361c86f9089224e3fb42a182dd061a171c3bc8775095e1d94271855f0ec1001e2488165003a04e43648731000a13349cd8689069e128c250851f0ce6001c17a8359026a351c8338d4321c2435c7ee8fdb0b8e01448f18313064e1cac2ff8764826b05949b1907b026a3f2a003c1851bd2138400381d911f2061c186906721ba02e4206840f02963ac20c3d07521ea02e4206840f1d76052e1dc840081b30614332917d028e05940d7853902a235749698047000e13847d540479c42009409b80d91c69001e0b2801d02721b2436886cd000a1a9c377818d03c6001c023814b1f02419a0a5c23f273d051e1b4836d154e14e402f8a5f00e207640928a98826b137c0288134804f055c07281e502fe13340b281870a7e051c23a9379032e01bc03484a3094219b433283430c8e009c7158e270c3e2b344c2811d24c9009e29c81af0946128423b849108e619ec33c802502721b2436886cd0daa1c8c3b7877d073a12ac2b2857923e60c24013800f007a052c08a846b01a6142c1cc93570c4a38f2255cde1075637720a3c0e502fe06bc266816502ae124400e81390d921b4436686d50e461bbc3b781e3057611d49bc8197035e0ccc03780690946128424883430956051c7d38f9d26a23e8a30bd0d522b64322255c539094211dc239867b0cf219cc186877d073a12ac2bcc39d081e0aae88183ab21fd061e0bf9379030e06bc0f2806f099a128c2508165092211cc33686650556377c714802502721b2436a85651c620c2470d86490686391c53d42ab88ea4de40cb8539035e01bc03484910a3e007409c86cd0dde078c34885430ef21cb4248801d02721b4439186c90daa128c1a182ab1f4a159418942ab894211dc24884730cf619e4339830d05de0e7415584aba3e60c04007803d022a034c207839907f90aae88283ab220d07960bf84cd045a059423a84730cda079429d819500be01c407c81250556076453542ab94be295c52a896e83cb128c25084910a3e06bc29c805d00e2045c87b853f03ca47cc013800f055638e4710802502721b4439191830efa4d1c6db42ab803a04e436486d10d9a1b5439186ef0ede078c1558e2d1a8e3e7c870814b08d612ac28591530f0e185c2bc4e2d8efa0e7420780992242460c76641e5a19638b47108dd9004a07942b250cb803a04e436486d10daa1c8c865830d21ea103c1ce877ca1ef38dc86f801d0272447c06cc6d1081e1c8c06c4135804a04d409c4a5582463194140828504fa295282bc0b104511e6e344879a9fc7009409d445188a21b227d6c5830ba5051e0148147040e09426efcded0382377a6aec539038205449698de88a0f0c446ae400189c2141c3b68771000a1b4c0008138949b3f849698a4c9f57437c18690f68acb12b42b24f81861a41d26f4cfdd1fc60c346f44f7fa656219c35886550df6084a6ebc087279d283637686cb0271166e4f9938313c903a61b589e281cb055c07281a9033603a42cd816702ea28346eb847508e606549418f808b37166c5034d5d89463f822cdc0e503a603a40ab819b035211d4239859b0a7606544f8837106da3fb22cdc665024a0b5c8be93bd00ba199409282d722fa11e4239867b0cf246ac1a0859b272e0c2408a92b70be22b1a3d2c0c90f4a4ad2563ce43143b43a4186910092d33e946ae8dde8b37128c56340e981ca27cc0ab859b01d225a40ed8b48941b37b49ae8dde92d3055c07289f30b36281c074c539033606a40d381df03ba03a4510895d0d1e25a408e805d08f219ec33686791efe04fc9cb8b6524da045450680a1228628742d892d708c6287c3ab874707d20ddc213833925e13dfe7bf806d1fda4d747d94f7f80ba11cc0388341158e377c1848fa51abb0c347d54ac788e64d749d68ded1fc229361868fe492d311d433980fb00de3fb49ae819704c63ecc1159057141a0824126908888cb158c232459b93e614e40cd81a9034e3f649ae8f9b02ce166c5228969158e19b4332864d218a10ec5264ac78686357485c459b83be03a4510895d21720d0c33686650c9a431421d8a2681d3077c9cc40e594ee199407289d703ae055c0ba81730cda497c074896f14be296c34780c1278503a607286650b36049416b917d277a0494336866523560d0c250864681cb11cc0ab859b13ae075c332812505ae0a040b3847501ca14ec0ca896f14ca297c1b891ab2506)))) (q (q (q (ReplayFast.packedGroup 6 0x23821aac00709920d540f580070a5e245426589f593ea073c51249f595f6076c4f8491586aa2a840f580070996001c296852f13ea24540e781d1143207440e781210d0a185423a85170942128c1b38c651412160c3a9875514361cd43b592a5063a0d340ca842908823d4c7258a1f03524ad248ac52d0a5e24524f6c291047e1e1a48ac9ed0482076c0228af506ce24544c549ed93da08fc5c34355800e132400381eb06aa2b6c0e784cb14092b6e2978ae086ab2a8456d81eb039e001c265866522fa49ac296851709460d541b389fc86ab014c090868508c61d4c39a822d050214b452a8bdf0b52147c33989fd04a627fc1aa8a0098cb449c0d48f6695b7001c296852f18ca0d9c56d4c65800e19948be8aa10a2e132c25181210d0a118c3a987350eae1d1c396822d0a5a14bc28f867300a627ac56d8253008a0fac37c831915be03d405082f524960d4e1a987a7173f0c741a64b97847e4e42512c1d114411ae617b85b10d7127d64fa81db039e2bfa4fac9f503a228925c3c9ed13de27c414893c895131034544840e955f066c0d48ff28ddf19ec33c867327ca0c14115800f00721bba0f5c00703d613240294a0d93ce2a740ea8a628df31a1443346598bf205160a286f88c2f0ed42004415852625fa0f5c1eb0996001a0f5c00703d614bc20a449191be0754479441594a207544eb41eb800e14b434081eb13b623e454c8a91048204849c9861706ce2a54231808925922f7c3ab875314fa03c432c872d0f261d2418c8fad05ea2a4c14c837707022a5c216841483d723d446880071542128c25084730a5e0494543866522fa08b4296853d09222abc0f58a750d0204842e987970eb648d421d836712ed07ae8708f671f6a00940b38a0d03d52abe2968a75155e2dee1b38a6c95830d9c4ee4aaf94ea160c11686810b8a048423187570ea61e4c39a85d10b5214b4297851f0ce6094c5378a5114da29c41aad2a500b20d54058831d05ea0d341ff83b305312a861ba800695130e0414c4a87a50648c2530c19b1bd92956090845f0b0619648fa40e78122039a526d3350b992876131819894131a2c2314969a45a11724a5c52f14a1245614a929525921d5407891bf25c92436058822a91a3145c00347a3934602445b1477992e21dd60488a6e88c3483c230472ba38248d237fce5f033639da0eed35f03ba074c4f546efa79e0452376c79718c11b2e96788670d6219549c246b996f60d5235bc23f04622e5a30bc0a507d6466405f45c788760a4c6e8459b86da297c29c8369154d0fae05283ea8af3040c115454381460842283c11d051248ba271c425083e03448fb44ab91b24b5c4a542bf8d160afa1f5c2f7064f16a41f542bf82421bfa0abc68f08c5045e347845a81cb166c4f99383153607545304007893e11ec0038665022e0c9c0724007822e11ec07284ab0a720afc0ab8007033606a40d384cd030606042bc81df12620da4021806d00d6138c54344ab88f6001c15f80e5022e0c243328327830645f2184c30903a6077c4864309926a07444884117857e11ec0ab8007033606a40728507022e4b9c8dd8365064e09141168921122a014c2d5891f0d124e2c468411788f603940ab8007057e141c0d4819b064e08b429c81a7022e24d449e93c7129d045e283847b02ae039400382bf061213340d4819b064e01740d3811706ca12ac128411783be147c0388933022e0aaa184c1a9033605fc19342bf88f6055c00381a901ca059415f85430b8e06bc30b82bb03d21bac37686d50d96060c18446a7804a0bba184c1250cca0b5c0d78165092211cc251817f061225a42b28e31003a04ea30bc5c708f6055c00381a7057e150c29c822d2769171e2a1847b01ca060c283c47508e614ec23d8157000e066c0d484a308ea06546f685071fc20c347f683571fc9150e23d82bf02ae001c0cd81a9034e03942a185798cca45f4193818126f2133402e853908f611e423a867b0cda19e403581970b4e033c08a808304f628249da4327830a128c0e083268a8719948be93b9000d0c9e2398ded0a0e3f847f6830d275a3f9215fc2bf064e150c23d80e5000e077c1258b468a870c9c15f800708f6055c0d480e50af20494122822d030646ac1b2851f00a61a242a187790f2631845944579864e0afc00381df03a611ec0ab81a9034e03940c18afb0a7214fc0bf822d0a3e12ac5d9937d170d14fe1b48b9e895701749bc847b08f211d43398197095601bc8a0867b0cf219cc115826f022912ae8a590b8864f11ec0ab8327000d0afe23d80e5099a001c0ef81d308f6055c0cd81a901ca0c9c15f446b83be074c57d42bf8cca45f423984a308d6010c0c082bf095614e49b391e720de41e41858a8689c719948be847b141242e2257c5ab04721742255c66522fa2bea15fc66522fa11ec339822902060afc57d446b8cca45f40c2813f15f614e40a881c1149a377a193c1a90a3e0c4e09082ab86da1a3c9b8846283cb1a4c4334007800e29da0f1c087022906360518a66830f0da41b68aa6829716ac0519172804f1a3c1b68866800f001c23d80e50306009a0a3c36d14e9009e23d80e5099a009a06cc1d914a1009e332847b22fa03940138006808f1894310909c804f060425080430cda199428f8673004e076434880471596240452f811f047e14e4553836901b2) (ReplayFast.packedGroup 6 0x1eb633d866d0cf219cc49387ad026204cc2d8497b8cda19cc2c981f70afa0ddc1c3838325c62aec217897a9d63029c07b84db23c2001c5358a770a5614b4294866d01be0a047588b87970e1f22758ca6f12e2482c53440df8ef2048438d87130e2e1ad435f80bd01e2037c9e489769c4329d426d91e11c4138e60fb8926815b089c11280ad02bd388626d8db994f629ac2e38970970f07dc0ca827892e7171c4b94a0d941a2a4a58bc5930d8319b433286c089b723d426d805294b3042c03844db89b629d240ac0b1070608ac9f2829889b703dc53b84db0a5a2dea26dc4db14b1204e40a8813124d2966332917d045a048471c44db8cca049416b80f7014e001c5878b1706ca29dc294852b032a2a1c26d852b0a5219b433287c90eea0a942c986c18a321b023bac66d0ce607dc2d8cdb90455136e09280a7162e0d943328b0f01ee29dc2958a8722fa0b5c14086730cca19b400385290a5625c4345822d0eea29647108de10b6210a42178ab10a32191c26d856f1c5208aa58bc66522fa1a2c090822d014e001c28f867314121d4c39a8e770a5214b42958a6d14a21f245c3927f14e20bd40588299162e0ffa73bc0f714ed391e0908a0911cb23947234d4786ee351a716ca931c5a29f271cce3911ca2822723c68b18c138e63458c6114cd38c61c183fc9c5b028c58d4e298206458a07bc8f5014e03dc06c4de781861eaa07bc0f7014e4b9c0ee4db9820609fa35ec5930c8d117e1c38329083d0aae090845e81ef379c0298db901ee29d20d9c4e70a3903de3448665024a0b5c140917d045a029c226812112e238a414d8a6714a229a415780a30b56031c35e84290556488c2bf85cd0f2e1e3c07b86fb0366084a714c97114f60484344843b14ce389e37092349c43388455c8a591309388652a8a6e9c3f04bc09982248557147c1554ded89e206526f3c0a701b1378608c92350eae1d5435a91bf01c7038c05e42ab89f20aaa6efc4b109a136e6053866503ba2c3c06c4d5d83b225ba632ca5b03b22a4a06cc0d914d52c3e122917c94b304843ba8b1b0872238c078920c904314d4921438d871a02ba40ec6810b061732053c0a714b1166e058859b05311d0e75a8ebf061a36e21f5c74307d51f26408880f091d166e2bd822a814f29d447a881f154206bc410859b161e14cc29b8539000e19cc09081570eae1ad43a38d5d01461f2440e8231253a31943bc8a710b22029a632c5390a6e19cc3bc88258806319240ec82114d51f26051881d091e4a2417582e7103620941fc823108064a7441180910f913576550881123d2299c2998673029e09249bc8d5d044936d62c885f29b17053c12490569b0f0e1c2be4d5d83ee065a6a3c57f0af9350e40c881b091d31961c180af87fa0fe40578304973f0bac17383f896b34ce49874a1582660bac2bd848e90432c3c973881f8a5e14dc00384d083fb07f42be474d848a2d640a7874c8f6b1ecc3da848e903b207440f848e8b632084411848e814f16c4053866d0ce61d1c37e8a14970f16a49dd4b1b8242024491688e28e8716a43a1878f0ba12c5e1c1840e961f14bc003853709a92a86098812f26f129963bc88f494b314bc53b4a25a2860ffa50ac3e920b60ddc0f6857c8ba715bc2d145cf8ba619542e74a0d83aa296a1aac3551ea527de1b38af4929729641b381d5152123461b38a1886a7111421241eb86ce29fa003c66d0cca07ac92f800711a227dc29784750992252a0f5c00713ee0d4c0f5852f1226073c26588f093ef23d41a9c0070996001c1a9852f142a27da4a5c40f149d0d4e4a580070a5e0d4c26489f70a2a19b433284a10c920a043238429141a4e3c53581d51ba2278a4a5c0070a5e27dc4a58a158a2a11d4336866509924f2c52749f786a607ac003852f09961bbe37789f703a2073c51349f79602076c4fb46ef94ca27a40ea8a9e86a7001c2648aa106a6001c93581250a5a14bc23b847508e619b433286ef0a2a0a6c0cc84a309962a1c512840d06022854578925f013e1de475a830b1d7d2bc67d781b11fd128562068a4e8ddf0d4c0f580070a5a1bbc2658a15039e29241b38a32949f06545574a15959a0d9c55646ef800e2a8428b84cb03d619948be8353161e0bc4116812524d614b4297847708e62bc458b81cf1492293c51981210d1628245ef87530b561cd43778a14962f2b4c5668aad13d21a2c090804508c602243a98a8b0e6a1bbe3778b9f25492c3e092800703d614bc207851715e311cc88f84cb150e3d847d781a902ce27a2377c40d0766091405886ef05312b6e0818400944b0494332917d0ce60a6c12980b10dde4f842004353800e1544264854f24d607ac296852f08ea19b43328adb06a6497c587435388ea001c297852d03d649ac2a784c90aa22b6c336866524be0d4a1aac1a906a90d4e23980070a5e04942a884cb0992153c251866522fa08b493581eb0a5a11dc28f8673160e2c6c4fb8b17144a1a2c022812108c60224964875315e203d405087350dde0d4a56dc40f15b62c3c14d819914b22abe55793dc94b329641b38a5e961f2c1c1b38b1695b7103c04f911f1ec23b340d48778944b299488f81a91ec1287e5838b1713ee2bc4587804501464a248cc92ce9437016435cc0a70d712456052924686ab3fb40cd8f6483d7001c265800706aa07ac2978909039e)) (q (ReplayFast.packedGroup 6 0x210c39c8927164a164c0fe4501964614045a745cd8d16048459981ed163916063fc87f712b6249c0708b1713fd14060518210889b023c05381e903ba001c5ba91d9053619948be822d039e0ac4336851f0ce6048434589a3140e21944308b3901c22c3c0638b63165616ac051821116ae20842c983870f6a2dba1c3c44d10d24982108d3290dd903162c98d86811f08440f4808f24d619948be80a7000e0e1c1528b7904b20a04116852d0a3e1a044d0885916aa216c42b885d165204642298059124e16ac051855b0b0203dc2e687970f1e1e4499480c50ed6035c280862c8b03216442e89270ab614b45aa805908a6215c42d86810a3e1604062878f18c10e1e33280a7039e2c3c5024211811e07745ba41ed8b560d9c5ef408f83ba07a404789a324d60a9440f81dd134614a4295926b050219948be822d014e073c003866d03da269c345812114aa26744ca87cf0fa2123c7138429085a267c0698387084507b633281250a5614a458787c30f8a1baa047c68b014e07a40e782b103ba207c0038665024a45f416b822d054a038404785290a5a08442fb81ed16ce2d6c5978059014617e45b987ab81a61fc22fcc42f01921eaa0f6c68b054a03841408121087648d43ab87550dfa46fc2fc918b03da030c97241ed8cda065413f81ed233e150c59386fb88824bc22fcc1210d1610ec91a87570f26318459145f78cda14b42fb85290bf2249a2fbc2b1026204cc421886b0bee21322fcc2b1002e21b4422884f032a08042fbc43b014601646f3827e842314ac116868b024219b433982450ff2282c3fb89ff0876249c91a81f70eae20543a387931402474c6a392e2828b0bac97888be811f199409282d7054a0964140917d045a1a2c090844d0562147c431885f16fa281c21d8b0f246a378459587570ea6023c2d580a30dfa1e4c3b285cd25aa08442fb85f90b0205120f4c81f15c2207c4c381e903ba207c37d481384722b52406c81f03ba2b8a37dc0070cca45f411680e115c620bc41886fb15b91cae727819f1cc507a640f81e9130d1bae2478375032a2a1c3ba41e98cca049416b917d0576077440f8ae30e560a0411681dd103e001c152825302ca07a437586f115c2096408c868b15ce20bc4188ad50876249c05192351bc2156c3ab808f03e64d92395c665024a0b5c8be822d161e2b84573811901c22b74345852b000e19cc21d882f106248d439589270eae1e4c40a8adf101716a42e8472b906238e4152439188761cac97240e18d1603820eec0a703be074c40f8ad900a6207c0ee80a703a6261c08c8665161e029c0e9868922fa08b456a8ae10b560db45ef41dd903e0772070c121087202444718b1b0eaa03c48df80e081c70a3c048843301c50e0e1a291ba83fb0e441c181fc8fe702444ff47f1888246b23dac443070e4a8c2be4787800e377a39bc239047e2e22365c6cb035606747e646cb9f92067c83046558cda1994324834b0c9512460d4819b1cf107ae58d80f10122484205ec2391c8d02ee50485a9197d029e05e8e77099e29d473b852b0a5a14a405e80a7000e199428f8673017607ac47984910f6a23ec47c882522fa091c47f86b911ed07ae73b852b0a5a14a405e80a7000e199428f8673024207ac8be894b0e6e209450683010aa21b2c0228655047629aa32ac0a520ea07949d441eb8ce6001c05e8e770a5214b42958121014e147c11681eb12961cdc4128a0d014a1b2c0228867259e079432a86b1270a2a42365c9db13aa2774349873883d708b405e82471cee14b405e80a7000e2dec3f881eb0d96050405180451efd1b2e3f881eb014614ac29686730f0e01142c888250df21b0450f41eb8a5614b433981eb14fe204c022882525961b2c54147f18a5614b428f86730fe21fcc4ec897b13c2209449340bb91ea199405d917d014e29444eb81d514d502ee05e80a71cee14ac05d815d0a5a275c2a885f116f619667b081671f5d02ee0908e770a5614b405e80a70a3e091c32c894b14a2203440589d703aa011454880bb1c6a2a549b393b0901b17c405e480b86ea39da3c3c80d1016249a39bc7871a850c566ec81751dd502ee17b80a524fe1cdc35a872d0e8e02ec18a83a707cd2b0625c93ac8e730d9c17b873908c52aee25884d48e731ce493f4a4d80220c124a5c94b1581283654a89e103aa297235cc05906ce1ae24bdc9e313aa27745608a1a9037459463047c9825e06123c3c787091e1ff44054787901a07543f9477982ea376a38dc47f090a14ea37dcb17124d038e08c80e3058d196650689de89b7024408f8293087a1e1c071c7130e2e1ad435f80e2818b16ac05182b10d02046437d86a10eca4b5410880c50cb103de05185ab149902f647a8053017a29d206fc57123f102f671084db01ee001c33d866d0cf2199433991e112f6206c53b80bd01be0a0438d85932302192238dc52b0a521f2206fc68b000e1c6c38987930d8215fc2c985cd0b56204a05ec0f70d1629dc29681210cda19943bc80df0502299c05185ab017a293435a857f0eae192c214923490371a2c54d8819103625d44938b171c5925ee26d91e11c4203dc053800714d629dc758897b15762e1e4b8828514d12aee140852b0a5219b45c3497b8cda19946e8842912f60a74954497b8e361c4c3a38dd108522e5c1b2897b0f5a0ba417285190699) (ReplayFast.packedGroup 6 0x13049f24afd89762bf25b7c169272929562a78a5496b710042064b45868e193259cc4b9091d2cde007804a966712c436ec4a309a905ee0bd86dd0e252c9e008804a95c700d4969453b896214ea4d8cba9136210bc5d3435989720d649b349e58066057a074c0e913c91dfe571877f24052c965928e9107563a02592c3af075a40aa4a8c23d12a127c625d815c83af075c0ea81e11629279e4f88a208a9315244a549dd89764daa4c7c9db11be08fc4f340e1823a024407040e981d22772433c867131d2c765108967051e278a58dc045017d20de1d582ee8f03047c41b45498f021522587cf071df20e9477f4b0d87560e7c71f4b099d263a8c1d28e9a960f05dc6e94b03868e191a0afc4bb02bd2c068b5849b093a40aa57bcaf707620e9c8494af7a0e20ea48344af39f86068c8244af1a0960ec47454ae3a4060ea41d8902295c315842c548d193ea23440e781db03b923461b388d113df07444f74adf9bfa2b666e181a31bc52a361d2824e93c327848108a8d1be527864f08a8d061637d24f0c9e11bed2a361878311203d2a0e7c18def02d63c2253fcdf91f1605ac7894a61a05e40941868df89413282481b4a59a076068c7e04a558962127c26a41d79762075c57d49f1948a07644f84a258a02038c03892a103f9287e7048f2d02d63e524c6c285131928360e08dec941337e418890249403397c05c8f2c907b04cc41e43eb86ea0faa4fbc497027527b624a90ee931f263c4d949e1861a40b24d5cffd1ffe0c346f7499ba47e40a20d2c1a51335268e7de81a31e19218e78781a31f7d06960d28fc703423c5a226c8630899266e7dd901b03463c2a4c9cb5911f1263e5cd828915312636063863e8237046c37a498796b24e7448246ed881e185e30b840c81ef08e407b444d8dda1132495c233047e24aa057c673097202bc2c947bd8246047c3de497b9dae0e9475b453f97420db429f48b98fd210bc45c496983a208c4577494b8d2206ea2a4c6910a911dfe8998e88822f045c3bf854692772e54118894e926b4a2c8d349198246238e349929091af1dcc2a2486790ce26ac141897e911f0ca41ae48698d2215143c0926690cf0a3c1428a8c90c71bb408f811b11ad217e207838508191f2e33680cf0f9609fa42dcbcb178e2f8242cc8ef0531215e016814c8a9b10f42a6484d8d02459a30ec66d0cca1872406c68d1019210e0918462907b1f2c00c40bb8d1602ea37ac5ab04661bd23bdc1b10ef520e604083d8906b46d407d8228903f3d845788fe922123b343bd91208d7b19b433286bc902b137c5fe480d8d022ed23fbd08520d60c2c83b47f186da0da449d47cb8cf619e404181e28f8b1a4416347c3844e05f411547b58266021c2d347ab8906122429d420f8146083a3cbc57104011e4602f835c8f1f1a2c3468bb08deb1a3437a478780b601023afc1b10ac91c66495823312691ade35b93148dff0e141fe46ed82461afa375cbb125ee2e5235fc11d0242234a1f5c37107d5194e8f386a48c5b13c40cc45f9a60638d486e830d21e917de2508dde8b9f128c6ef45cd8d1e37822c9c4b906010e36239838c8b034acc0fc4507973e2892280c0fb14b11136499811913650fae33d866d0cf219949988ddf071b11d429d438b8cda19cc245857d07160062108c67b0cf207040e1918c83fb00e418241e994c2373a0eec9f715f5023e3c3881f011e247c2948375032a14b4053867b0cda19e433981dd23020d520eec3671231038e07c917a811f023c05381dd103e07a49db40c5802e00549408926811f014c1ba808f0a52029c40f81fd011e038c062852d0cda199428c86c1088e0edc1e5834d0c9a4bd414e80d322c507f628c8a4e81cf4cfc79d819d1df9038e0628529014e038c0e8881f24a6027c20781950dfd023e05380e303a2023c0628998811f029c07181d1011e07f40738b47014e038c0e881fd169a029c0e880070cda07b48c58211071a249c5a287ab16610e360988133111a288c43d421185d60ba44478441083d07f614a8b4c81cf023c05380e303a22d1c05381d116821a2c08c809111c610e486940e3901a014c062805301ce14b440f80a7000e038c108898b047e07f458b87cb0f9a249a0fec51906ea263420793c906ce06ac88f40e381ce14ac296881f014e001c33981fd15f620f4581883f0d1a08fc4938b17081e2c241f580e3161a0e3458841fd82321464053866d0cca1a2c56c823f051e0b1c6e8871308521e4c323857f0b9d039e02980e7103e08440fe89928423207c4c741fd81ce207c053898b047e0a4429693c71319039e40f8ae10a5a207c05380e7160e2c0411f828f278d039e3458119014e001c14a843b246a1d543af91bf0e32462c4f68af9106a20e449380e70f56141c57940e782321a2c21d92350ebe1c644f68755237e0a540738af683db10ec94387090d7e141a0f4c0c500a5038621c8968818b029c33281e9039e023c226852d22fa47641168281053603144d08b55140a2cdc08c8b0f0312031c59480a326521c2413086530421031604791d9053619948be822d089a14b405381e9039e001c090868b0b022c3c062899503da266a062c51f0a5a17343458121056219b433980e1018e14040fe85ab070e164c426884f16a6249c22192a30189164e051868b024208420fec52d0cda147c3398b21108a))) (q (q (ReplayFast.packedGroup 6 0x18aa464c68b08b5231690688c50d1e2322906c6890d16230a905c47909021352901c7d305321f7a5b5c52316d547d62db8b9ea0b70ba4175860520b5478e29c82e705d201941b151e18a5a0d6a328c0650ca1474e4c78958a38f44f48f551c195962b4c2e38982a35f0a4c8bc4b3d967a45e28d6c241047a24e28d5d1eb25a607328ccc3710981463e09282d89c7f15cc1cc4613a7a209b43094da5a1ba44841d88ecc88c3047421784609b4325bc2e38a5e897b12f42db931c89d3139c274867c9b3f028c11c92ce965b06fc5968d2c9b2347a424784ed22ad1e8e3d1892093d3139c276926292b3278c4ed89590b8e27a26bfc475266535be7cf82cf0cf934ee595892104622d22699c0ab18911bfe2db86fe9a03163c2ca848e99bf3ca40d4908887cf029405f919907cd32ee22383e298ef16e41154c498b6e0ff2621c1cd22d2001c0d94ad78ac607ca486c05d0399216602f852d06e64552396c5190ab10c661b681570eae1cb418c47778d1e0db471f431986da0c622a2c7770a891e962e1890c883313242da43c388fe11dc2684297829e073212fc23926f9096e21a87a4836b21648c24005836a368463b931119760014657810d068235fc66f80018346125c0b381b10a8200020dac005069232ba002c25f1a0200146d0810d056a0ae49608cbb189234cc12d81b484bf0bb40264005856a0adc14b8da5000a4c346804005800a31da0dac1b515ad001612f80050d924c4465d8495004a068c09e425f98ee4c4465d81a3092a009409e86cd0ede0bb402782971b4a32ac0d186151a7634cc12d862504be478c6cf8d911ade10641e14297852e0e741d88c43074a48a46c84297852e4c4465d4297852e31da8c6c47f08ee135a37dc3810df545ee1ce809f0e2131362b08077189903460688389084145ce03d809a92ab1adc4aa465d8d121c4c38a87930ee619742e846c3855e028c3614bed821a2fb40b78c54a2d71a1c06484350c7d459e12b8228a2b71a7c8be4b0982d205ac6f74b07960e3e0a57bcaf716113f0e03c8fc2a20f131c266848e9b53120c23d84d09327261c4c94d85847a4b426b9c95504762eda269c47d08ea134a6b3d107219d3556240847909a5354e23e8d2b88ea13420f1c2b70152078c672c5b9044d334e336827a995f4c446958d5519a632bc672819f1aa534ae66982b91a5649e46578ce5033a2942695cc491a55354e15c8a5099cb04340d88cae99831a6c2ac49878576261a50dc527143531ee1f08406982731ec8ad8c131aa60cdc6b98cc108b20d046c291651ace0d441a48da919ca1504554516588ae116487b515b9826354c1a48c131aa644ce1a091258cf2199c2ac4c13a24a44cc609512580da44928a5c18117e544ce22b8459061a43dc6b3512588b2361418583111ace4e346094cc1a24a33040cd8ce4a24b19e4089845708b2449496081cd06920d1490f8d531b0a0c2c6b34d598936356457051259b5206a46725107a2060e9487d51058ac20dfa228c451027116662cc8591091d43fe08e925ca1ef12d418042d3824a0b4a870c32906992cee25a931c8a9b10f459d854ca1bf12842ce50d781a2006286ac05f22a9434e1ad835d0ce6042c20044278c0a109a572c35b06ba19b457250cb896a1002864c0d32519416e222841e8c1b1824306848ea0af017c1b04ff39bbe134425a83609fcb005404c45bb896616ec2474fe18d2e156239fc73f0f113f7603a8209239d3f6e0b2804a9f8f020400c4fc38ad207c27dfc69905a90c9626f832484bb127412e4fad8a4610e41b58bca9f57163c2ca88209f4f0adc2dc867c87ef0fdc9504fa586e607f2260c03f09813e8e26484c3091d27ee0e781d113f53bce77981628983130418245bf8b7e0ffa7cfc26b25713e7623e847509ad3e062ba81fe9eff21b44288f6b8b06014a7a9c2f7178915ce2bb85730cf93d262dd867d0aee1002783c3a11e913bfe1d28f6a83fb47cc25a81fd007e45a276bc4b702c13ac62b6856b0cf93a060bf920688bf182422f4e798c0e09fa313c5fb0862189a690c69b230d06f602c81bc9a3f348468f81149cef127c26849358d22048c1b689348b6b16d42d9848e864f02941934e478d3a45f271fd249235d009e02280269c731a54323465d8cba152a71ac5b707fd13ae275832e9c6312f433e4e2da6621342713cd8709b13886805861f201937d64d281cd0a72164a6f3c1c90032487401981cc9bc3218443291e89bb30f8c8e383da9ba71a242a54d8b8942134423f923a9b0f061425b84d09a8f11fc2684af1896a1342534caf1204929362418a4c8e232c94813904f07623a32382c47308fa147201cc30700724552143ca69050e29ea105c23104151b96274851c8dc7111c32742618d120db492c418b824624d2079c66d0cc21562077c4c9098646f2075c1d105060624348852501d6062c07780f30e2103ae37286e30e0a1c3c13080eb24cd350e26284cb237932fe24e83a700ee3282604c4b509a92f7e0bf8e4897971a3c08e8c08978f12c49a14b3985ce2ce2494c23b045e24a25ccc9af17320a345d24ba99482279e524843512cd075e0eb89e69293126c4a440ed885603b24eec4f113b927b627c89ec901b1a2c4064ba78b7638c23c7c6890f1d2e862dc8d8a8a8708e42a1459b8b86166a5cdc52724fd2e562e1905696e7) (ReplayFast.packedGroup 6 0x43b222dc48b08f238cc2ce80c700a60b9417382e905d64324572888910fa160c8f843878396122c23c8e330b3a014c17282e705d60e1c87390cd0b060d44227c1c5113d0e1e1b2848b08f238cc2ce80c705ca0b9c17482eb070e47c422490c9038a21f21c3c1cb06ca122c23c8e330b3a031c029801705ce0ba417585830752222486488bf06f222cc869889f01323aba0e5c48b08f238cc2ce82e505d2072c7bf90da81db16ac07642ab9c663dfa0e5c2e705d20bac0e583a5061643c20e5c48b08f238cc2ce801705d20bac88783a701323b22063c0c70fa103b611c82aa818f031c076886c818f0a3402980ed0d0217f40638e3303961ee2076d05b00a61fac07688b710221a2c17282e90a320dd41a687e30852031c14490fe81db1fac42e80ed055b38cc42840ed8856014c076868b042217fc22782ad05ce0bac1c38e250fb61f7c14c87d30a9a05f43e685270eca1d4c1b3845a8a9b1a2c37043878856014c7d48755237e0e1c8ef817c870f014c07682111062014c34582ad1056225c293854d070d20ae34582ad0b560e1c293884e8fd7014c71982e705d20bac46288551152230c45d80ed085622bc14c88790fd6147c415817d1082149c44e83630216103c1fd482b84663744141882a8fd70b9c17580ed115e0a6443c85ab055a0e1c3f5485590aa217446280531c66071486785230a4a225441d80ed085605f444b86e184661b8490c50cf9c66214446290cf06d617fc22782ad00a610ac22d87530a9a1d92867c1c5055a014c719889501da225c2d583870fb541561ba834c9d5f0d4417282e71d860e947574eb58e76322a719d31906ea4c6475a8e329fc704849c34bcb8a4a2f2a7d4c68b24c13d2e34c917c9d6b0b941748519088e0d32719ce3310d939167dc8f090346402a71dc2e905d617f42fd8849219221522a6c2e705d616a42d5854c9c67014c172848b08f2167c1758017012e0f8471984410fa221548c5885c9c67204414a87d0852f017414b47398a4e1ce2717c23d0b8d071617382e90389225e17382eb10e20a6444b4e2585ce0bac2d485ab240507be29381ee9c0320446efcaaf15e72bcc7894d67821219f22a6c8450532214a04dc09b0a992fa65f4817302da3bb25f4cf1302d23e2a59ec49d1fc52a367f183a5261508962dc822492a712744a94451a35e2cf21c8c1f30026012a0f9c39103e6377c172848105ce17e463590e908a206a47a5445185ca0ba40f990d907220b9c24085f918d643a426f847909a214f422881651c4a3d2c2b4c01d0ad11c0626f81a90ad3125c5f4813887230b940f98f4b08a2133c6ef856920d6092c2f4884b21d6126c43281df03b20e422b4c017012e0b940f98e251d6a02e43dc445185ca07cc7128ddf08a205d47a5445185ca0b9c0f990cf08f212042fc84d509ae0dbc8fa82068723059417382e503e63894867802b02fe4eac7d0801d095a114216dc6850721090e34e82d4840f200c17b87fe83e707cc17382e50bf2377c9d590e3040e1de4121830d1bb6215c36a86c904ba06a41a28ac68487377c103877905b6090c0c287f885b7081c1738fa905d243cc17293ab093a438c2fc8ddf08f212042688c6b0a7a2b1c0d484df17d20972121c2e505ce4eac10382eb21f6377c3bc90e30bd2440c2b082da840f438c17282e7275617e46ef847909020ba4175820702fe3a0426a85e90a7a155456381a904860c348798d67049d090e17482eb1c7638cc5468e44840f0b9417393ab093a438c0f985f91bbe0ba4121830d02ea43cc83b87f9108a484409d814f26321b3c4188701040d090e1738e2f1c12377c17282e7275605cc24e90e303e617e423c848105d61fe4422813b0532053c367885310621c0417b884f040e0dbc26842078ff21714267824303b221920f9c2e705ca004c2408207275615a40f9816102c605fc0be921f1c1107ce17382e50916081c00b8201275615a4700849d21c607ca2b4c2eb05ce0c3487d848b040e005c10090550ad2007c6ef8175245a487416dc49d05ce0ba487982e50bf2377c175921102764c6436785c50bd21da416d522d85ce0c341038013090205840b1817f02fa41dc90fc2310f710b6e6b38589220507ce1758e3b00f215a41748e3305ce38bc0938ddf090e0b6c3bc8ddb027600b4364800d0daa1bc4028856503e637ac0d7825903314876173921d061a415483b82091f5148767008e090412376a908c53d0aaa4404895c1a91029438e00f80251b95377e17282e714c11de69ef81670ef1355624e8138973f19ac33085f290af12b442b454d85ca0bac213d0e321d63b7c1d3912a84bf0ba4175842684230dbc17382e923c107161b8879082fb07140be884a839704644368f7f0a9a21420bec12504be4b7c3a691e3173e049412f92df0e9a01740e581cd23c605f4038837504212e7e09292ff04232194029884f10da204442287b910ba148c1b5821084bf004c02e81cb039a12040b0918f024a2fcc03883752631084627f825e8397049433282d7039608442978479173e4b7c6ef4b9f824a19948be8673002e004c6aa82d90be22e7c05941cb8a5e017415c8013038e48440e5918f1aa94846332817f22f90716425905b23b20a6c243819724c601745b2869922fa049400b80d50389483e1a28070a41b21b442a868309fe0a5412d462b89fe)) (q (ReplayFast.packedGroup 6 0x105c606831d10b21f62240c88d11021a1c0e8898c837303242c1886b101e0fa434381d10c7d05160a2886b03720ac624582b0837304cc0988277101e0fa40dc81d110d61a1c06182790bea160c31f848109f20692240d271023e1eba158c5450fc106e60988583101e04bc0dc8481041b160c4078131041a3bdc7ec81a9034908361f4880f026206c40d241b9826604c413b845d0fae21ac0a2888d086a121c43780c304f217d42c183e9056204bc1a590531fae3e64448820d03721a1432f458390d6203c22e8291052a1f5a2bcc3e9025e04c47858ef703623ba22a6c133025e092411245498f7a224409087ba8a8b10b43f2448b887610d445a4489839e0692243c133025e04c413c82770cd615e2240cf7d1dd2068c7cd447987d204bc098818905163df222ec47b091249ac28e880f10c20fa409881d30349116e2a292b488a711ec24184d4889f05ac6f843e9954220ba1c8c80f108e0a243e743879cf20a721bcc5230a910c9e45c88c0850b0c9c3e38285102d0c9e141828f0fa90bae2f8818485cf051415142e58d0618aa0a2c0d302890abe00982b70162170c3e187b525410ab625b818123f90aae1f689a4851b09ec13b827189ea065212fc05f262508ce2018e348417202c8cd8326840f248427f892483e7175c2f1867c838b067c6a441bd8026182c3078fa2831710cc21e843917b505ee1468b4c828b04cc098861104fd03b605885c30f4e492a050c0b91bf1026e3488bf880af05443c340139022015c23c84810a42004a02bc0ed0142081c17280571ffa0bac8028165013617142f3900d1602071478440ed802603b404d40a18026026c1c880a101db077c15640a183e6015c0c19006802f17c44d5401390ca082c00b823301da0284905809b0d36004c240816100ae0b9c8d0921502f6212c0ea8833107620fc3498367277e05120bdc18b0135028690580ed0466005c12f80130902058417391a1242a028443a817b10e102860de8141014106f641f883b02f70d9c13840a182f6028441f417b80ae05ec8d340a180ae026c17382eb113606f437386b50dfa4ba445685b708021efc050811f017d097e425809b0d36062e009818b22f903b61198013002e12040b088070ff648543fa8013009607cc3d880a305ce46843ff80590a4e114c157805701362014967812106ce1ae437c86b10d6a200c40486a10eae100c061845d1002097c076427180ae03d2119c233241609c41ba82aa84e3015c172830d061e0dd48334233808607cc103c5f10135005e04d80170492004c0c5c04b0be207ca07ac6930315005e119920b0466026c24580170026012c07a80f119ca486c920820704de080a103c2e705ca015c4d5809b01e2486c02e92410a5e04fc67291a10d3616e41758299056e081c138867d191a0ba61868bfe84e319bc13881151a5a01bc2ac40f58026012c07a42ab80ae0b941739065062241d2119c8650417133c04d420780ae0b9417390651c0a3c8c0ba820682fb060426a41458f6207543db40578f72015c116809b0916005c2408203028a16e4105817d10964b9c056420b845a122c02b80170406026c0a2822505ce0bac14c811f04761fe442e8849029e1a4c15582e705d2082c1b2836b0f22213a105c2331021051604d820b25ce0512119c1df04650ab6973884a85570b9c432885d10a620c48d08739109d08ce14188e284230f1c2034145828a212a105c7f9046a21120f7cb09160d07162b08a8c818f19b43254057818e08c44228057018e08ec11687f9038a0b9c175829910a6026c2dc884f03de053c9288865030a010c17b924d06d24a620f7c84f05ce0bac14c8853023e20c442e86930e71015e02b80c7028b08c442240f586ea140202bc09b0b720b9c1758299018e08ec0a291e301ea08b4245847905ca214c3fc884f029e29e492880571bc220440c281df00860bdc1b492451f0e3c3c80f85ad004a12741054145906201640e2884e81e316e411440c785d60ba4864884b045a031c3e88125023208b440892ff241a2192063c0c7109503b6076842b08721f8a076c7e7086622da063c29b1f7d026e04d80c70a324c62063d3191c66121c1ba80c70a5e103c0ca8e00818f3f8404dc85d05ce0bac04d80c71092014c0a282ad10da10dc46487570f261d6c34580f108a607bc15785ab01da2074119817d042238ec3b342118a4e1eda0f7c2eb05d24324439848b08f238cc2ce82ab00a61a2c43682ad028a10dc46487550ed6189c2fd8629081e07ba04dc299055a122c23c8e330b3a005c204809a81e30ab402980f10b06113a078c0f104224c620f7c811035a3dd2078c2ad028a031c02982e905d6227c43e889b219210dc46488990eae1d4c3a387930e9207bc44b85a906f20fa4078923683df1a042d585ca828b031c0298e3305d20bac0a2887f1156432434088a1114e1f7496b82951045072e15881ee828b122c23c8e330b3a05140e5838706160e9c719801705ce02647614387828a0b9c0e5848b08f238cc2ce82eb061643f20e5c1451c66005c17382eb074a0ec418580991d7905160e58365091611e4719859d00a60b9417382e905d60e1c22d854d0bfa160c3f7814508664394868837906a222cc869889e8bfb0b9417590ed21ce104c3f1843d0289153624584791c661674063805305ca222444185830862) (q (ReplayFast.packedGroup 6 0x1d843c187a08287137c2708c6f185e314a005c00b092e126c6d7400b801636bc0a183e7067e0e740db8d5b076a369a0a1c08d067e10a422b814287cf06a4676400b811a0cfc214845700160ddc0a1c0db07b9002e010800b192e327c60a8c890ac61e843c586d31aee04f2005c08d067e10a422b800b07c6036e2f8840c8017199c33784290c8e0cfc1ce87f502ca059c674861f001616342e2913309b1002e30f816702d60594046822d067e10a43c187890f0a1ab43b78143001611bc281853d09b217c41ee8c151995002e8b2833f05e2049c06d800b066e0f9c26f87610a0612a429043e788ae11542b340db8042049c19f839d08ae115422c80951a9a036c1f38cd9095a1d8426e84df065e159e67c8b351ad9050e010878b0da604f40d187890d5a1e0c378861f02d6049c19f839d00ea158c9ad80951a9a050c06d856707cf115c16f83e71161159e22a84590ec2159c26e84df065e32d23fac33f05e2008409d86cf0d9a1da43b787f90fea187c6cc83b51b451fd619f839d0cf2044c2c5858d08de158c2e287f50a16140c0d481a30a7a134423e81cd19a2332c50e8ca68ff3037431189a68feb115c22a8d07166a36623f7c1ad026e1b3c36687690ede162c23791528fdb156c2b08be718e91fae60a8c5a8fcb460c0118c208fb71f6c0d492c11b4510ce68f8c0f017231120a4c14916790e562f484d8867f0cfc3f5439383220a7219fc33f2612341419f8b810726352c1d6809f18810e4e984833f8cce19bc2148393067e191a1c9c3930fca27121c9c45503160e4c215843113990e4e22a818b139210dc4e3433f88aa1fac19f8395072610cc3f6818b087214645ec47ed88aa0d9c4e34433885610c421989cd0a32272a1c9c3930866115422c89bb08722f021cac7eb067e115422c8395086610e41b48bc0872b1fac19f83690727115422c89bd085626ea19fc7ef0fda0e5419f83af07250cfe6258d8f075a0cfa3f7c3a1073e363c19fc33f1ab51fb66ce8d7d07560cfc6a547eb88aa2d845af842f13391fa62188b6c8fcf0bdc5b447e596c211543f1c42d16bd0e4e1c98c448fc3126491286a68727312c1d083ab18820e4c61947df9ae2104c6c947dd87c62f9c1ec47db99c232f40cd8c788fb315842b18d4b182a33d23ebc11f0de9145e2888517091d1f565748aef15da294c575898903be485a0a5c11f0d1a052a3e9c22d22b608da3e8c0b918991f3e03b83a706f91f3624c83ab0c3e1a8c3be47c7894217a48d847c3934210d45b647bf8d2e1cb23dec60527cd1396655914f09c91ee625085a48f6f127c28e403d807a4b323dac4f70329110e031801887030e0495e84431c511ec65b987af86be13021bfc07706fd11ee241847b09ad1eb672190e90622447a3cfcfaf1bb60c447d047878f0e00620dac1b509822e523c6c48f0f2a13423bbc4b7025e12842f091771d6213d4247417d896e05f225cc4b91c61004e0098d908ed7004c6804767802648aa20cc01308311d960098fc68eab004c883459980261662306c0130c1916ee00985ba8ea3004c86b47498026379a3a3c0131a8503be00980ee8b6b004c2da473780264a3a387c0131f551c360098fa28e13004c41e470780264712381c0130f691bfe00988208df3004c3d646eb80264c92374c01325b11b9e00992ec8dc3004c8d246b9802647a2358c01325891a8600992ac8cbf004c910463f8026249a315c0130f1918a600991cc8c4f004c8cb45ff802646f22fec013228117d600991428b4f004c2d3401980260062247c013091d093e2a0824e8bc7004c8bb84f50b31175e30f850885630ac43f688bd085e231a1fbc3f723e5172e0838d668b5b04cc0978c7685b7047416d40578092015a228c2bb08a116a6149916a8b07059c584458182421dda12ec02504b915e62508bc6872312341c842e58b660b920fcc48d03f115160128d548917100c37f44878d26210a240d2b117d90d4e302835288f31a7c8c3445f8882117a22ec7fd07d1105e39b86ea871712341c543918b7a16020f5c68b03d50b9623f882483f316f40fc428582322132106c23125ed06e60f78ee51e1205c46e141898262051652c8f10819b033440740eb885e1d42066c14501d604cc09880cd24120fa40c48885026604c4066920907d206241c88131034a04cc06692090a320d14443836d20250516075880f033a066c2bc40eb901e04cc09880cd241203ac0dc814510f503ae06691d9026203ac1448ef7019a0fa410681d103a606a444985191fb1083609880eb05123eea0dcd1d9019903ae0998131019a48241c883e901d61fa40e981311f7503ae0998131019a48241f4926b01d61f5a0a2c1330262033490483e901d707441428fba819b03340a2886b101e11741f481b9041a0624075420d8faa10ec44241b98fae10ec44840eb8b06203c1f4813103a23eea066c1450b06203c22e83e9026203343eb87d503a24a9a066c0cd028a160c435880f08ba0fa409880eb10f606249438ef71fae1c1c38186e90f3e0b94449913b111630340d4834b1fb103ae0a2858310d6203c1f481d125361c3c381928714262212066c14510d6203c22e83e9019a120422e880f10d6160c0a280cd07d204c40dc887b031211e47eb834b041903361f487d70fc21f540e885fb031248e406680eb0e121c1c3f4870d0dd2) (ReplayFast.packedGroup 6 0xac05b8521093210cc22b840d0b8a1f7419f839d189e162425681290a42126416f87830ec2050c63f830b18e502de219833f079e320205ac0950fba0c345f74095867e0e7424e8c35012a05940bb817317ee10cc19f802b079e2fcc3514095805610cc19f83cf001634a41dc8d1d0ac20e7422b840d0b8a1f8462f402b8fba002c19f84290ff20f8460a802b029a0ba401180951a5233c42b187cd061634941a28d1a812b0ba4011810f001619d460a8227055a0cfc1ce80951a16328c10480b505de127464040b580ea115c22a871d0daa1bc442b81f102ca156c59b839a812b043c0058675182a089c1568433067e0e7422b84550932460c390876900a20254039839b08fe156c23b85890b8a135c0b28c3518b5025619f839d23061c843b487250d5e126401186790226115c225845508b21f9404a80b5016e035c06e840d0b8a16242c681cd0abe157430d861f05b6096c58881cb178101468c1871d0de201d402842e9821e002c33a8c15044e0ab419f839d185a312c6158c230932082417486a7183d0ba62b1845708aa1c7439086d50de21da442b91cf0b12059403985c5231a0e6a0a6c02b067e10a43fc83e10fba20440a6830d17d5053600582e9182a053403a830d17f50536275814d067e0e74354871d0126460c05c8c1a89d70cfc1ce8bfb1a1602e43f2414d8de20cfc1ce814d00a3158c028935a829b0c3460d40518932460c3f2872104724bf2015c10f001619d419f84290ff20f8460a82270fba0b7c1ce845508b2343c6198d5b19ea04b403a8563102e0534601802b0172172404982590d521ab400687890f42355c2758d4100a234b4658414d80ea002c68787dd055a3244256802d0412473c379914d029a05b466a48179866008463448119022008c00f8bea902330cc00d8c029003068c65547f988661fd62f38d088fbb459463691651a7a0cfc1ce849d186a002c8b28d1302ca05a40bb8c9317e630123edc2091f851a8e62b8c8502d21a8a219c00b0226043c080810908661f6c68f44338866200426187f9099e2c9c28b91fa8fb71f740898679039a002c33a810f0452338463c87db0cce040400591b5132510ce005810f0202200433391b50cea1f741149165067e205c2f984cf0fea0f5c67084330ef223823fac81d0fea204463c481d9016336240bc113021e040408491e71a3d200667088010fba199c080800b236a19d40878229102e201403684591b02216c29f892b03be261a40bc1130202002c19f810f021219d49778d1f0cce040400591b508b201b46c082a70a7e0af469a4811867e0e740a48d4e900b0424089810f0202347a400c7dd022619e40e68101001645940c280710cce040400591b501ca204466c47dd827e1f740c08801102234523eec4b70fba13541ba88048ad306a40ba856890230d0440544338226043c08081090865202e607830d1a9d201625b87dd09aa04bc90387f90a2e44923eec4a10fb9200609f83e71a291fe6005833f0cce19d46da400b801604fc3f58d15001634443f58801001620143f5880b0b8a1fe23eec33f085211dc3ee480b801605fc40287eb067e10a4903918d0fbb128c3ee48099836187c60b4807896e1352402c4b7094217a49634803842a094a3ffc32f1a81002e00587ff18f1002e00587eb067e0e7464d8d4f093a200c61a400b80160cfc1e58c311936364c40283371ae120168b28d630826200c40281831003303c1878800900b115c22a845914560bdc51d480382ce3382400c3411b011ffe6d6800a8ffb104c4e447df885a25921ecc4ed0c821472005c00b0fbe0cfc21487eb07b21fee04080968ff310a419f87dd0ab60e746d38d4f0fc231e23fac7f517de059c5f847f582de05d462747df801610a419f87eb07c51a8e19f839d1602315c61a8cd487cf303c1878d8080170d2422b84590d46002c87b8d6a80171a8c005833f07ce1f7c8b28c37079a358a3f6c325001244123efc45708b243dc69e43e78d46115c22c83e70c3e43dc6b443e787ce126c19f839d0d4e1c843b482ed0d4610a43c287df0fd60f623efc45708b2305487b8cf68f0b126c65b46a387ce002c2b387df0f0a1fac16f833f08521f742ad86a3095a327c64880250f991a8e24d8127067e0e7435186a71aae162c3c1876109be13846a08c2f19611a8e24d86a28f0b002c1f3856705be049c19f839d0852328c6d78d5b095a27b4353871d0fd61f742ad87848fd7115c06d47df88ae036c00583e70ace0b7c093833f073a10a43ee855b1b4627b430f8ca31ab612b4353871d0f0b1d8426f84e1198d159e19f8567188e0f346d14567867e199c33784290c8e115c22a84590ace0f341da8c4b0c3e1e147a98bd48f0b310420986c5866e30e22b3c6670cde10a43238da708aa116430f8c45179e159c7a983370fbd159e22b845508b22f545eb8bbf0fbe0d9c1988d8088df0bdc5e443e780160cfc1ce8c81189e31fc60f84930fda04a40a183e718de11bc17087610f0616142e28457081a31e21f3cc8118fe187c3f68493185e314c1f38c1118d90f9e0a1812905be12b48c8819f18ad002e0058c81189e31fc2498129028614841f38c6f182231b416f84ad0d8a1c8c8c1833718d10f9e6408521025231fc23783e68a4315842b187eb18e911be22b8459095212b41808c6c87cf0b840a18c810926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c11f820b061e45d2314ca2513c1186e19d8858890f0db424345e3854e09e22e4ca6d0b26178c2e48a768bc729c417b8367014e14bc5288a1b1736299c39a8753090e29ac8c7840d205d172647a80a70a3e0db43479297278116762ce836d06d2415c516459d948a0d9c82b8a2e8b17128c26b4575893e302201dc03b006e04522b9c3b10042126c09d8cbf1ab21b24340873b041615843e740a9a5d602a41cd456d8ada15cc76c83ab1d6515ce1cf83a11d7115b64bd8ee08ad712dc15685530d62123c2de814c8ad31a2c25791711b3d159e037833e8abf127c31586e48abb28046e5455b8b3a156c2b5856d0aa2155c0a6455b9a8e1672290cf2f068e3c8a09bc497026d002e00587768973002c25c450580161e320f9c00b03e513f60058f8089d7002c59644e9801613a225fc00b1c7d11be0058d6e88c3002c8b944598016457a0f1c00b03c5115e0058f4888ab002c716444b801615ca219c00b1d6110b60058ef287cf002c7d343d980164cc21dec00b0a090eee0058574867f002c37040858016021218fc00b21850c1600591c885f7002c3ca42f9801612fa174c00b23950b7600586288553002c8bb421180164602102c00b2345072e005916080f7002c03d414d801619f208ac00b0229049e00584a10ab238b207bc09101ed044e005857309f9043e2da85f28213002c8ae410186be49f201ec00b007a0c12015c5410ad1008e00584f10bc50036005812f0c5e18dc28984bf091d002e0808023001a00ac0058c1308ae11649c6830b0396358a080c00d0202008c0158459271a0c2c61b4101801a008c015845708aa116418588d51ac61fac3fa8d131ad612641d8918300a21c8467b8769166a35842b08cb2804704240808457001a002c6098113187a1fd40118d8f09320ec408783b31afa158419f840c821f30640804109877604060898d80812b00cc0c09276801b002c60983471a9e002c6098457080e0f2461983b31a9601dc1ce840d0b8a00ac5e98d3d055202546ad87d908aa11643f5810118d20be417b82fb024e126c0108b530b121e0c3b0800d09ba0c7c3ff410180562f4c69e82dd08b2115c5a883670056010c333810106361cbc3ac8487236a2d0a06bc47f08ee135204ac0d708ae02542038d4e81af002c06b8c12805708440158c0f0016304c22b82050056306c1ec800b1826115c6018109077a0f2460582e9080a15842e287e0821300ac60183d91836126c084800b1826115c5f58407081a05341d985c5181615842c4878b0da62cf40b98bf680570f64084800b1826115c00e81770422043c1f3839d078a0ecc20685c522ca00ac24d8c990fb215841868d6087cf306408742118016304c22b8211021d0f6663c8bef0016304c1ec83c518310f666349165061a31b21ddc00b1a5e304a0e5c3c9080d05360058c1307620e9c60d83bb1815042608787eb0211044e00583431825043e0a6916503960f9c6b140c981921182084c113021e04040848bff1a3e115c203800b182620141e28d0f22ca0c34689433f8b8a35142c442e99836302c1d28c0285bf14442ac414da2ca053216ec45708b21f9c5aa42db8be23a02154c2dd05be34f2102c3c5080d07c622382a48397002c19e8c12829b202c6b140d787a24c2205bc4a507b102560058c13078e0f446a7402b9836356c1868d6a801700ac1a4809508660cfc01583cd0016035c05b814d182d02de05b8433067e00ac1e680d703e2072c15482050d890aa60158095066e301a102c00b01720cdc68b41f181ae0254219833f00560f341e5800b1012053430f8d290172312a0a6cc470172349206bc433067e00ac1e586670cde10a432384550d7502de219833f00560f340058095076a0f2c8b284290cde199c22b84591ac2310468e8c0b017202dc06b8647127e0bdc4a340b788660cfc01583b50796367430f83491b310256219833f00560ed40f88c7503e2025405b81cb029907c619f84330056452c1da83cd07964594005839d03e2344c6b58c371ac2324c010809502d235620f8d14b0552035c102809503e202da102c021001619d4087822908660cfc01583b507960e7468e8d9d192e366424d81690c3e04ec3f786c90da21b3c3668d310daa1ab43b4876f10ae162c2c687851002156c11c8cff19723534131807304090aa619f843300560f2c06b856683e3072c219833f00560f2c333866f085213e432381f1066e35e20f8c077067e0e7422c856112921e843c1873b220a0df4217846e839710cc19f802b0796199c337842909f2191c1e6916508ae115422c8413178a2f5417b8d6b186e15849a9873f0f410536015833718dd050e7ce832e816f02dc06bc349005502de04a8433067e00ac1e683cb073a36bc623856118fe126c57087830e760cdc9a98d74812b00ac05b80950c3e0d2463f40b788660cfc01583cd00160e741a48337012a158430f8c471a4a35d403b802126a61d0439e82a8812b00ac19b834108660cfc1e5916508aa11646b58d8f1af2104c1a88bc108763312015c43300160cfc1ce845700560f3c1dc80951a96356c2b080b7081a1714634849b0b121e0c378807f1a1e043c33a822719ea0ab46938fc2816f02546018433067e00ac1e78d5b0772352c2b0800b1a1e0e7422b8c69003a126c0bb8ca8816b1f0c21d842d133d025605a914b012a) (ReplayFast.packedGroup 6 0x4c049c683d107a63c9c83f900109c21b343b783d7069242021ebc61f0a8206a428443d386920f4c7738f9704463e0a1e9c349025212b41e986c907ae138624d935487a712b4094839d0e760f5c1e983b5212e088c80343d38afe11c4111909107a6426a1ebc39d1e623cbc79682e1076a3caa1e9c56118cd0f468398fff06920f4a198c33706610f0616f86970b3d0cc619883c1190e0d0484243c18682422a198c34706624034643900686630cc48418c8720f90cc6001938d26020bb41a483d306a20f0419883cb076a3ccc84f90930a8206a424b83d086630cc43229098878314841e0909a87a73c9483c83c180421504380433186a2423484b8c590a821cc479681a9092e1db48c941db9d46321c74e4137866e3a5a016d149076a3a6a001c00303b60594980938d005a0f341e983c10cbe04dc1a48331044644bc894910108260c741b2835116a6107c330866d0ab21b82198d301005a0cc41eb83cd06824482198c3490cbe4c0401683c107a60f340ed8165073a0d042eb4137a60200b41e6938d066204dc19b90f28663197c36d9301005a0f041e983cd03b605941ce84e106620cd42ebd11f222e447430f873c89c30d0488441378cbe1b6c980802d07820f4c1e6800303b606040b28137066e0d2488941378a8206a409b8bfd0d921b3426e84e10daa1dbc2eb8fb722223fc42b28c29035e4bc40cc46dba60200b41eb83cd066e445232fd301005a0f3432f83371eb5197e980802d07820f5c1e983cd03b606041ce938d1eea3dc47aa83491ed23dcc7768129095a0b82016c34100590f468c9914f18b10dee24b849b1dc50c9630f8d5880131cc439d832500120dea111c541225500b60ed8181271a00b475d8e6d025212b4980839d06920d1c19b8ed11d9e3b1476683cb076a3b4c1708eca805b076c0248003271a4c040168c87077e0f441a48067066e01ac111810308423afc72f8edb1daa3b7476381a90db5088e72f8ebf000a3b6c76a8edd1d8e04540d4835108264cf43a88aa4824f06040c182290446198c3358673096616f48d884550cbe049a36dc35108262a920f3c5410bad00b60f38347069200b40ed800305fa1244392438b8106045217ec06b00ce01240c09301094604c498885a70d4e4cec38381150bea020c0e2890d07161ae20e2d311032a37b427a8459081900b600181db03020594980839d271a39847318e571c9a30742a08129005a12b40e28e4f0262019c19b806b0b4e396404282e11cb9079e1a481db030239c49c68ec3095a00b47328347000605949808ee30a8200040d48e7b03ce04c40d782fd18524cb42d3838925e10bf60ed816500063b8c2a08e6503522054764400383b606040c1938d26020d041a38003079a3e2c1e083cd02ca1b6c80382fd10ae40ba17ec20905f91b6e80386db0dee40fc3ed82fd80fe3fe2001c7610eee399c7418003076a3a2a001ce511d2212b40168165073a0f74744800307ca103426786e08007158424d800305fa0d4419b8e8480071ca439386d322a2000a3bbcc8707ae3a2a3b1c6770cd217ca3b0ce87079a40da001c37d000604ea238cfff1f06402c09484ad08e1043e2cc810e88e3403423890088e7f0b7c24747338b7610020edc04b16fe076a20ec1950ea63e720edc1db0692012c9c68031046600bc019831b083a3e740ca8e5f1d163afc7378ddf02ce4e5220ec1db1d164c041a0804b002200cc017831b0692076c1a3841d0bde17742f484a30ea601ac3998b3301ca041c15983048e6717bc2ac8ddf014d10767238e8b01ca130c34d855905be19cc2cc85f283b701ac19b83470692012c9808341271a00c4119873f005e00cc18d84a3079645241da81db09b22ccc2f685f10b3a45f407887331d06107473e41db8066003c008938d081a1d4c2f685f122fa1564336867b0dd6107c18280d504ca1d8446880a6839f076c0e78af48ec3399c7418e511cfa06945b742df8a520b7a3a9d2c1032a37b423e8cc109a9199e8038f2d02ce3e52119d301094608cc33384d7076a12cc200474193fa0d9c502473f809600bc019831b00620d04980938d0e7e3a1c7368e5b02ce1d0475d939513aa08cc0d88f9d032a39d23a0c19b035239d49608ed08e7f2dfc025473d8936356457080030f061cec19b910508264422397cf292006059c7c946598cb240da18dd1691666073217bd38d009600c433380330682010c176903721ea196439e831b05ee28b218dc341271a43d40258033206e196402182ed06360bdc3978a3312be1d6494a473d92c628f451f831b24aa4a5239ac16d02e63baa0a2c35502891cce29f81d703aa07841b38b048e4b2dec53a471d87760802379c36913791b8637083691b2d1b865ab836d16a9107629f892904760db44a2411389e60cba083c107009600c4017938d2602199c1ee8113083a172a272c4930c3e1392362c60501a906f615a81bd029911c6800900505c3124c26f82e1082615843b184710e6645443f646af85661a7c1ec46a98b8e2b2a353c34707ba021400c46a3819e006233ec2b50ce2191c1514675894619d233cc52d15750c5e51e840d0946452c17680430bb617c43d48a11062e28b433ad1a1157619be1b89056862f0bdc94493a7062d199e2df8e350b1518ae1b38a191466239c514895f0d2618ac2e38a31045a08c40788a0e8c57)) (q (ReplayFast.packedGroup 6 0xbf64f78a1882c7065423e816303250abe15e82fd09123bdc0cf8f4306923cd415781851b8e18342aa8f3b0c360c3c79b461b8c361302306c4b7093e318c2af8311061a3cec79f860d1e6d0abe24482bd1dee067c7a183491e6a01b479d82af061612b479b42af857a122477b80951dd206c40368f3b05fa01ac169819f1e860d2479a8c63024e0c2c79b8f3f271a12d459d83f525420abc73b84030e061f541048f1c8a430c2c79b448985fa0af40cd81a91fb20d247e78521030a379424484b7093e32b42af8311061a3f4c7ea8fd10c1b2b040e54521857a066c0d48fd906923f3c03680e70a420c2c2ebc4ad1fa1148603683491f9e127c656830b1fa23f549c684b5167639dc2db85ed0bce13a419d851d0caa4352244c5550622039a17ec2bd05a627cc17e8ef7033e3d0c2aa8f3b06923cd4188830b1b8e343479b43178d6209f217ec2d313e60af40cd81a91fb2155407383491f9e0c441858de51a1a3f4215ec127019a069c0ce82bd03560c5c78282d305fa12241a283491df2131c6288efd06220c2c6e08efb1e0201ac024938d18022cec1fa85e72542100c587834b0ea226c47814489833a069c18b81ab1e0a12242aa8efd06923be424183491df2155477e830b1df612b630d938c8913127c1a484d11df212d41a28efb06163bf217ec2d313e606740d3831703563c142aa8efd05fa34341a48efb06163be217ec1a7033a0c5c0938dc102f20bf2241c3111b81108e57f81d3176d0c5e96081ab024e069c18b82fd0326065427a847d1bda049c3da842305a6116c0c281ab034e373c7ae82bd02c6016c0aa803f06c63d5c241807106820c347a7448380de3d941a88ba3170608e44984163819a00640b180cf03ea0a3222dc193019a0124383828d03ba479a211c1ab034e31f422c8f728783078c69d431782da05e477880951b9d049e09381a7033a06ac77a92c11e610bf64f582d313f50626093817302da05e477480951b8d049e790819b03523f249609060821f187c312901c81b7131c0668599056a1c1c307802304f900462ff86468007004406d92e7099e0d248a58003011a0d040879379024e1b840a280d981b229da093c0030022036c1a38341024e4b9c26786e114ea25c4535903901ba2462093c003011a004406d84cf06921b84093410f898e4c040989311021d049e1a084c72602336c0a28189021f0bf4011859881b70c5c1a0810f0022036c116914b0006023498084a3009201ac033915b13260adc5ca840d07821a9c2fe81268783033440c87b3267a209c4168281172d0c5e08780db045a452c18b915b0636103218bc003011a0c5c1a4801105fa377a18dcb9523cd0c5e1a0810f0692452c2518ddf242a065424283c085ef447c7b081a9206d0b460298813121108ce47b88f311f6286c47f41dd83ea0062087c10f09461344259848301b608b48a584ac821f036c116810f05a504f68ed8053027a1aec05a8239165d04f609e823915aa2ca44ca81d3179504f64848207124a24740e9852508b5043e00880490566128c268813d07b20b4408784b30906000c9c6930100ce169c04281dd081a17d420041dd89060234159847f0946167c35341d78ea2108a09ec0db045a19848be410f81b608b47a5402f898a145a008c3492602043c1da83c5079604f406d822d0b160d0402580110946452c017831b083a4e340188233001e10342f680f103ae03cc26185590c8e0cdc33d86eb0a1601ac18280d504ca0774315831683bb0bdc0ee84890e490bde494822f06ce2c820ebcabb0a41043e09e80db045a162c025938d00220d048a5810f096212cc3d4823709862fa42ce413d81b608b42c58341009600448a5802f0636010c176813d021e12cc3d4823705ee130c2f9867f03ad162e723915b09b10bde06d822d22960d040258011021e12cc3d49301046e165c17b413d8682128c025914b005e0c6c20e814501b6000c9c6930107960f141da83370279148629f859d125208bc083c36d020d142e306841e83af113493281d7206d142633186730ab1139606e8625134d04f628484e50042125c09e86c90daa142c81e8fb521f23fbc0b9875e8a17008424b813d0d9a1dbc2858feb26423f9a285c4971002187c8858fb10ef640e2272cf631eb23d7c77e8f6708261392284cfb32076449c8868f650ef63fb2059c083016512b639b91e686631adc38c8954838b0764434410786ce2e3a06dc1c50306012c9c680310466003c001808d2602128c1a3833700d6036c19884d909aa2ccc2f485dd0bde11fc1ee810707360c14338842486630d1c0e2818306824e3402580310466036c1a484a3229600bc18d841d06621a6c2f4855924460bdc6ef872488e3218c81843d79e2a3f140d1904c8663135c258875d04ad07168a59301073a4e34251833102ca012c1a0802f00620c6c1198349068e0cdc1eb83cb076a11c403581c5095a136472380e4895b003c008840d0bda1564336867b0dd6029c20f83050d96099406a43d78662452c333410fa602128c2c584d50d360b7c08743d39e4a3e440b38ffe86630cdc19843d188061004331866b0ce619dc2ac845486630d1c198800307a20f4c1a08f2887a70f4c1a483d70682400a1ebc4e10d9a1dbc1eb834121110f5e24d84df0352142c30f8341210d0f4e1a0907a87a30d1c198914b0006) (ReplayFast.packedGroup 6 0x253c20b8be08c4b24343368673009201740d783e9057201ac2d38709010a15f230dcf2903363f2a2ebc1af07d20ae427681c103f9155e13f82a48a4306bc1f482b9032e17d4281c269022913ae31a863d0299067e0cf84eb1c1e0c2c70644eb861e0c4485044e7852a24e226bd06f0622422225dcb8903a62ba21a8c0ff022201c2198cb9508190bae0e88990815f02bc184428d819a1c1c13e423990be2d6a10fc28d032507f6093851c835702e476e419d827e04341dd821f09d2123a057c33103be108c0e980ae81bb04fc08681150bfa10b2059c6950c9102be11c8ae8801302bc004805d01ba0734003808f242a01b40598abb05d6139a06ec0af00da03740d58dc706823cd4186819c835702bc03680b301ba06ac6e783411e9e0c348cc8f56833b466479b417d801e1d22057c00902fa02bc02e921516ca0734003853709ae13520bed14b015f00240be91eb019a017490a850101c62d940e684bb0cda001c04786b904f615ec55d81850be202bc3c3417d82fa02cc06e800903fa06ac6e38f3b06220c3c79a819d1e6d07f66e78f6506220c3c7a78f57033b0cdc0fe417d8166002406e817d0356371c79d8311061e3cd41a88f3682fb12dc6e78f6506220c3c7a791d11eae3dcc17984d108062692059c009033a0d1400480b309d6127c0be44eba48201ac26e40b38012127c25b80b30aa60c7a059c4b7093e0d2406e8009057202cc2af84d108b24f6a273c0dd1ee606ac79f431f819a0174009852f2482038c18f8d2c833b01740ce40b3819a001c04784e70165137629787490572033427585fd055912ee0668b65039a19b4003827b03f61ae217ece4b051e0a444b641fd86be07f20d3c49f09da0bf206ec009034e066c0d480dd1fb2017425d9215039a4cec003808f1576135c0c285f12181135e33680cd00d60124383870904f512ee0d481a7033603747ec80090976429c1a0914b2172386c19b830f06be130485644bb80ba0ae424e84bb1c364b841868311215a42e48608fa5007e0aac5ef8567217a4184756807701720e9c65044bb80da060485c8d0d061642b2241c0031a1a19d21e0c33722a90d4619b87ae81bb002406e8351242a15542a9849f1a5a14bc27682b9019a12dc2b5848f01c60c7a1a8c0dd09da0024066805d033a127c17ec1890a390676066819c83130ae40e084b703110af628d801903f6123a0cfd0a91c260c34851419d9886073428d808f0d72163c32a418989a2049e2da82dc81cf18dc21940dd834e066c1a48fcf0012248c1a280e706220c2c6f2938d1fa102ce0d984bb0ed61952004c2bd024e02cc0c48009033a06ac7828c7d0f6a37b40ca81931eba11f423a84f505d2135c0c18dcf10b2067c7a7834706821b7c16f8f7724ae1a5c1878f571ee60c048a483ed190e398c7b680dd1ef5067e23e847509ae060c6e7830d06223d5c7b282fd1ee500260938189057a14f40598c631e86067c77b87b51bda06540c98f3909ba11f423a84f505d2135c0c18dc710b20d4479a834706820bcc7a08f3b073a0c3c79b8f3f0602321c1da83e51e8a3cf4249861f0826140c004876c86a311f418683111e6e3cec79f82fd8602155c1f9820483130af409380b30aaa4b041a480e703120bf40ce835109050c5e066831686a3060c686830b1df50bf609383492582062415e855501ce0bf41888dc685fb049c960834903120af42aa80e70166060c6868520857b049c05982fd093e0af41a8834903120f041a285d701ce067424145d7824e02cc17e82bd0782371c24f8351069206241a28bae8783127c0c184d523b21c121a8d1d91a050bf609380b306a206740d58f0518fa0bf21a8c1270166318c7a1819f1dee0bf66f6819508fa11d427a82e909a10af605989f30306049c24f82fd033a4b041a48dc103120c3477d82bd1e010bf624f80b313e6060c0938dc725820d240c4830d1e6e3cfc15ec4b51abd0abe219848e81bb037431187fc839f073c17e41899e6a067477c41278166069c0cd81a903123f6469c8ded032a11f423a84f505d2135c268816503060dd40d381a91c36066c7ec87b510b2065423e90b321720c4418790a7215a43041a3830122920fb464390c51d5a42f409390c6831302cc24f8189024a49ac8ec82d70e0a17bc26841898336069c05992c106923f3c0c481831bca0c441868fd31faa3f442f884b518d506260d392c103360d247e789f30aaa039c188830b0bae3792093c56126a64c9c27040b3857a0abc3da80b3024e371c0c4818506a20d0479a83c110b213049c443c181660af4157819509ea11d423e8ded18c6072c79f4351824e06240c282af01660af46e3861b1e750626157819509ea37b405982bd18c63e7422c8f3e824f0abc3da82bd01663ce41698189024e03349608ded032a01ac03680671e86435423e8f3b26ce150479b835105fa116c2d384cf0781078e38d86e881670abc15e81a901664c449608ded032a386c23e847509ea078c0c2862506ea072c8604625a582189485c41e3832a13d46f692c126223e7422c90c0816706a416982af0f6a0af40c48127019a4c449608ded032a01ac03680672166435423e84f5032642e49b390ad06a20bf4024845b0b4e1c1c22c81e3010a0a3408a8d330165186e187861b1e6d189618790ad0c3700fc0b1460d875a30d2244c03302c5))) (q (q (ReplayFast.packedGroup 6 0x7b40e988ce83a312dc216419ba68a3d1c0cd8de880af127c73b87050c7a18d422a401380ae127c3d087490012074415c805d13d2147431e86410c6a0f6400981e3030218920f1c0570012127c3d081d113d2147431e82b90c6a0f641a2874901c6124414e81e30be206140a882f700320af435d41e38012015c24f87a103a227a428e86410e92017431e82b90c6a0f6400984910b6a17cc0bf83450a020cec1af83490bf246ac6fa8b7f174e1b842558ecc83a3015c24f87a10e92002418481e30086060c03682a70c7a18d40e8846b0bb6131c15386350c82019c03583490092127c28985a70eaa119430281fd009a15f2235c0090c8218f424f87490be6144c2da41d188d60024140808f26da134422a8569096a0adc25d905703a22e5a0f1c0570f421d2424884d70be2061409f855f021a116437481e3068a017c19d835d07224c8a26bc05706924b041a293db033637ac7ef83111fd112463d0805700120e2e24f84d10e0a0d1431e863506a2115217bcf9f141a11620d5c2b9124614e47cf8458835315740d481ab212d09660ca814483bf13042b340af8382061202bc7a10e92002402b8181030601ac03385a703d202bc26681df05722434042838b0ce619b435c858f0af9077e02b818103061e843a481e9015e169c0ef8b3b00ce01b4035800904b20bdc232c29d1bda1f2a17bc7490012135c82b931103a20d5212ccaaf05ee49f40e841e98b4e019c03582b70bfa4a4c381811480af077c3d087490012015c0f482b9081a13342f884d7030a0a7435c81c102a24a0400c41e980ae1e843a48009061209642f88185027e043426b866d053a37b40f487950172124403f827f01f20414084425980ae077c206405783be1e8412c84c708ca01746fa80570682159a02bc1df04b21e84263846500ba37d426687490012140402b80190c1e0a7435c860b2501183e3d081df04b2131c232800924c6182e32f87ce88cb11941a083710602159e9d581a9158d11963e78337155e0bdc6f690d503a10c6648682eb8ce619942f941d188d60db40e84259811e077c3d081650012354c17582b900ba2434931815102a6065c268825904c6128418c83430ace119218cc7a1011e24340a984d109461f3a175cd53032a1d820efc7a10e92002414085f503be010c0c08183009201ac03680670b4e2e5405784cd0b6e122c17986050802113417a938d235649f418482eb08d61e5418c87a312d21ac45c4843901461aca302c765009e0212057c7a1011e354c4868195015e1e520efc6db0f421d2400481df0bda179c30283430cfa4ecc26b46058db6077c20184cd0be21e843a4800906a2038c26b866d053a061450681e904fe1e5482e849101720c2435c815103f6006226bc4cd0bb6131c16e84590546105e305860f0ea9077e04786db0f42002420b806f00d20d0c19984d703be2434931852102a634aa26bc40f026a1bec20f86050545105e36d840f011e1e8400480e30faa077c4869263027e054c0bf8f9f09a2128c0a782a7082e19fc92f441780120a048f38cdf082e150426b47d5881e04d437d844122c60a8a26bc4d71c151b6e3d087490bea16fc00486db0b6e38d43ea84cd06860dc426081850bd20a7415382b524460b723eac7a10e9217d42df86db0b6e38d4266800906a2038c3ea829d0fb217a41539223068e1f3a3ecc665030a17cc2608a0d23ca1bfa3eac5b705ba0a9a36dc7a10e9217d42df84d1094611d404780090f9e01bc03486db0a42498a36dc475149d16fe25a85be840b0ad40a682050db51e860048d3f06ea133c04786a780121e142ac44658d4e1e848988f7320b2138403a84648f4306a478f8f750f423dc23e7d3db03521eb23e1d2c1005e1464152860b04fd1e8603a85630f42456456b45038a06064a062c0c50dcd1ece32084a50f5f13a428e474987d2074c3a447a3861225a43588091136907461b3853f03a22c12235c46b279907b646c892f1222253c0f689568eef1c1c2fa81148e930fa40e888928c23184451141df80120a040ef877703a21d221f7c40d07de103a3cac7951f9a066c798479583524be2393c72707cd1e362528d7f0a391e2628d85130b79112e22591f68f0b1a5c1534783a2fa198c34c8e1f044e0a943bdc1f50dcd1dde58a89911626462c58c44238686103c20683e10bea0e1409a84228edb00ec0ad4761881a377a3afc00904da045455785f508191d467cf82690ebd108e06a873c83bf002414081df03a61d442118afb23162be2133c66b04ce08aa3afc2f908590bae3a882eb13691d460ef81d313151d2600482812702108a0f4c1e903524f52395d31101fa1caa39ec06f00d20452395c19508fa10b2394c5bd02991c9e3358267044d1c6634a83e68e0314bc0d783e905721a6c2da814c82c30be40b0460d893a183237bc3ad0ad91bae2b683b122591b6e305848e890b12140cb43ef87de0f8215fc05316460afc5b046cb9e36498a35dd28104fe183c24741ab8356390a255d25303be1e8a20bc41709561aec4e792d717b91aee5d6820d16551ade04291f68d632eac4a18231172517067608eb7061a36ea2dec5c10b7a123a248c4910e5513ce279814c8b1f163c15346a79dba06a472f465f9f3e06bc1f482a7053a1a540c883470ed6191a1c5c703071519161a183e28c5717642f2814c882f) (ReplayFast.packedGroup 6 0x1c21681a501e607ec19b88590982116e22d8dc31e1e0c3c788445b800e06b46fe903b061e40c20fdc0e324d6001c4f082f509824c8c42c8b8b09ee24dc13d8a1503f615c48f38053012e40347848ffd1cfa15cc802442da02637c421684578622403a216c33710b213041879010884741240d68f1283d3133c0f4422189ba12220f4c0c5019a060c0c081e904410c6e80983ef201d08861108181242a4b040c18375018a0c6c0d0926b23cd06860038f0903423ee220ec0071e2206847e0431b8692001c809900f06364e341f7c30b20210c6e25691a08443060490a8183018a49ac00381a50442116c803413d8a1e14542ff8728818b133c18d8007098a0dd41a880c50692146415381250c51031618d83750a02038c265813d01e60fbc15282a704fe04943ae8133018a01c21f7c69722de15643b083ef0ce61b0458b863f149a4b7220cc00713450fbe2078dde86370c6c0c1915b1a7d0ef681b9025061640ba1c5cffd20060c2c7ff431b830604f4920809506aa456c18d876086ab001c722413d827a4b0490a817f22b634fc09e42bd873a0ef45344205844e0d543318673227d04f609e921502fe04f48ad82bc827b08146f6813c840b064c1318ded040a060c0bf83750a021564331894c87073c4461a9020833701ac0cd42058262001c0c98263040a060411085a72526479c8034205898a132c0c28785040908860989311032601ac03387770819081698881311bda064c1348559040a01bc39e82210ea10d562de822685ef042c28681cc8323064413181df8b7a08aa0e8c3b10fc902060e88184805f0e141fd4013891e4a04373400982ea05bc77740078012004c040802f03be0d5400382f686ab00240098081005e077c12b8007800e0ae49318f9f05d10bde02e82b9011e094c0e69263043a11ba0efc02f15420ae404080130012490490a852f1f3e0ba40ef849f13d215541088d2d0ad616f48dd825483bf00bc15c80810a5e00249208f9f05d2004c1ba847904ad00be04081df0bba0024009802f13e60b3c159835505ee18d452a814c86ab02040ef85dd0012004c01789f3059e0acc17b8309893e1eba17bc0090102004c01789f303be177417b82b31bda11ba0efc02f00261362017c02f03be00240098081069217c42ee854f0aa6155428c927b054a06f45938a4d0bf1077e0178081002600240ef826784a61464152849f242611ec90386af0bfa099a0efc1df010100be1ba802e834f0c14025402f834e0204017875d011e0bde2f88dde83bf004c12b41a78102004c0048f9f262206546f682e91f39020604080130b150206040801308ba00240ef805d093e27a452a81cd24c6481c7cf8701034d077e0408009057a004c02e8007039a12dc26a84a30012498c7cf82b909b20bdc5f9830906e2077a003c00715750c2626c82b9039a116425b86dd0f9d0af61ba81ed8f0a461a0e7c4c3037a0b7415140dd832a11d420e402f802627cc1ba802f09921a6c3a9927b11a20d52040c01313e60dd422e800901021a6c16f841901ba153c28c81bd0545037600989f301021a6c93d81cf06ea132420e835506ce27d2040c01313e60dd40178553258249ec0e789f5093e004c4f9845d2426481c1b384b30e6e1f4c30d402f811e004c4f983750d4d004e004802f00264b9c0478125056601fc0f680dd059e042404b8105021601a402f8015057a0202168c6890ba10206004809701022dfc04f807f1aa6015c8f981950ec20fec20091d7079e19ac3238556857b1f0c3ae40dd80264b9c09292ff1b52002415980571aa645f4331802f03da066c06e818483db0494159805d0211037603f81950ec2461406e419b80ce01ec2d340dd8bea0744991807d0a0e4514200402f8336004c9738009005e03740c1838a83a7126424e89ed1ef5066e00980dd0012066c15292e7005e074c16782b31b5207b41a08423055b128431984548337004c97380dd011e002416782b30536066c0d4c4a10866167a0cdc1ed00d20d0400992e7005e36a406e808f02fe24340e981a900120b3c09282b306861d7c0cd41ed80264b9c06e808f02fe243401781a90306049415980e30a020d5495086e083c70f7c213891a83a72abc009802f25ce023c06e817f121a06a66a9819483370fbc0a6402f81ba060c009812504be1314973808f02fe243400482cf056606a4206813d0aaa0d249608501144a115c2aa819b005d06a600980dd0306049426282b30352155451283490bf106a600992e7011e04f61ba875c81bb004c09280dd00ba0acc00486cb1e960a9413481150e9a4b9c047890d055a46ec1a0838302a62a841b885f5007a10342b340dd80264b9c09292ff01ba354c0ca818100264b9c004812525fe0acc02b8761172a1e548ed81d305a103760098f4b00120a940c28013024a0acc00480dd068a07b206ec009002603740c284b722fa198433f8f4b024a4bfc973808f056606a41b281cb1aa6103423b81950f2a04f405891851bae1cf209ec00905020744069813c8353002409282bc81bb061425b87c9002645f433f8f4b024a4bfc9738009071606a40f1830900d210b40aa86a301b910b61a080090026049497392ff071606149918566861300240098125030a0af615981ed81c61404038878303a1078e0f681e303a6243c489890b023a10ec27f8b4a83c7)) (q (ReplayFast.packedGroup 6 0x1cbc6ea8d0d23420f4c001830b1f1d0dce0b280c50cb2376c54c8d0d06ce144a12ac0c5101d083699e873e83ab0594062822f0ad615cc12a836506e615547ce852903aa159c9209215032e481c30384a102c60a049bb820c8a5308bc07a8529150a2b2c022814a84ab15cc2b582550d2e023c39642558ad6059415d857304aa03141178ccd200e164e8c6847b0b1f1a5c207851901e614241ec925f0a0915ce1ba85728acf08bc2b3869314bd15ce062856b0d2e15cc053872c8ae705940de80c5045e0aec2b5824d0cce176c264872f0986333454182fb164e049c29687248ad70dd40b282bb0ae60954062822f0b26163c2e89215227a15ac8d0840d1f3a12dc90392131496128c28487a708020d3409a832e8ba3075415d81650ba1182e70481751e5917463778a631c5e25ba2c9c573018a1054106457386ea05940de9215018a08bc15d85730b1f163c062822f0576164c6dc84148b270aec1538ffa837b1a6c09791ef248214bc69089e9227e06f40cb458f82ca0aec126457383aa3684377456b82ca1a94903456794be294c4798045277d157e8d08d0d04bd08be11d822f11ed0836062890115962a14106813f0282485452f429393060a4c569455d81ea2b2a272c4e5120114a648088fb06ce03d228ac0f514e9144e8d08a90882b105456645118d1a1a1c569450d920e0a4c46644e582461a4c47f88f30e7223ea162c68d058912b685a8e17061e42aa1c3c387054d109e2138a6e88d710342e186ec87df0fbc54e823b12090fbe11e9374863f276c46f823113b10c5e195885885f305dc0b48dda846f4bc41cb8610844304fc0ae819d821a0be2087ca5f150a2af450d8aa681bb4e4c47c40c581ba146406e80070aaa03141a489e101ba11ac06281a12582043c2aa80e324d612d418b819c8343154c24f8555242a12dc18f410f88d6001c0628df101ba0d248078555021d031606e854f0aa6127c235926b019a03141109241012a0fbc288819d037a484c259804b0062459c11b825503410fbe06e83490aaa11ac003900f20260fbc25680dc844301ac23580dd2582088490a427b8d4209ea26ec5bd22cd135e51c89608513266414889a685070a244cc427985060a3c4cb40cf84fa033c38e827889770adc2fe8019022a021c11544ab8d0a47fa248c439086e25b2237c69f04a645f2017c0ab005d11ae06e80070aaa127c2a9854f08de11ac1a485190a2249ec15281bd149a2782235c46f01ba153c2a9849f018a11ac28882a5164e06f62da81bc89133c447c48169200511be06e846f0aa645f4062826688f30ad408a446f854e11ae28c80dc88cb03343b5864888571dd437c44198856272203dc07b010a0f7a172c0ed081907b635182a281bb0dd400381ed0992348406e846508de14a42968ded0b262b8c5268f17028a0d4459c82e505e60c4420c4465a34203741ba81ed1a42001c2378ded1e1e0514187830b1b86000c14541e980361f4206ec00701ba11ac23281e9066e11bc1ac8dfd062240a2237c1ed06ea33020f4c1ed06ea3484235885903d229342618301271a119406e84c9000e33042948b391bfa0b9418882f3051507a634d8ded03d111ae06e846508d6001c818830f1bf911ae8d08007000640c4185902888cb03741ba8007207503761ba81ed1a42031423280dd08d5068e6f583111fbd037634d916d149a130c180938d0346132434d80070ab203746f1852916720b9417983111f7911ae0f683751a42031406e814488cb068c23281ed0d360dd400385591a4237b42388de3061e0512232d1a103da1a6c1ba8007000615646908ded08e20514185828a88bb090411d89b688b7049454344579bae08aa1c1c5fd22cd07b6062837503da0e0c003814506a20c3c1888471247a0a2a1c1c1ed018a0dd40a2845707060a2a22bc45700050e0e003830b1a1a11c2145c007070507b60628f9d06ea065423c9215240e128c5f981ed000e0a2c22d8311201e3c340d6902888b7001c6e18dfd035a37c2145c007255d07a609884c303260c042db81bc833b06740f489a9051626e222bd23d0ce902b615b848f0b7a0eec056442d89ea053220ec95112650fce7fd8f09035a402a198c25706610e0e20c902886a3001c56f42bd800e11c44cd8419061a2b62108c007194a339c0d18c5483d30a0c14889ac833b0a3c14a82891739058e34b8648821f0c4480940c5899e043c2aa816302fe485496080c503d20d24216841d098a038c18b83510aa649ac066800713c22824433840d07e60d9c108874724f62e64148828f1381043e0b1817f242a132c0f480c502ca001c0d28ded0f6a21641ba80e30ab2087c34b810f033a0d1c17982bd23e646c45bf83831e2e3c542728e5087070e7400381ad1bfa4144826801d0c46356482483b520850af6003845a833b0dd40b1817f242a031400381a50f6a05940f484cb262237b442c85590d2e043c071821f032a13d44f091f323622dfc58082bd07060674102cdc306223c320cec007035a30d4814410fa0263c2c80d8df1003a0c44807834705e6406480b839d190e0ed480e810f1ab240520b1c1e9018a03340c284cb098a058c2aa83490aa6153c18f850108ae0674288820488af001c99189e0885b001c0fdd01308ae37c20b1c1e9098a132c0c280c502ca001c0d2837503f605540a7816283f7) (q (ReplayFast.packedGroup 6 0x52486e4199845217c48b3418f80962cdc06a830482f72d1c48f823b140905561138e1f0bf9052e0aa814a82db0e8c37b90e682d705cc6fc41699c0e05d47944163847e25720aac41d047609045d9414b9442291c11f88ea8287103442f8298827b2d1c48f82311651049e1188b908237021c08a40f3808a3822076c10d02d205b462a40eb81e60432062cb471652014c08d89a081631c1c0cc40ad82f62cc204ac5f507f900260048dfb1f1a05ac78a4089a25a1bac3a2856c80b30f6c0428dd8808317d41f68040807b021425f40138026456c062813d26c60dd409e81e50996131401e86970026031402c855922de029c80190070d2e083458b840e80b3146401ec01322b600f40628059242a022404a814f23a50256062801322b602244c983311b72099a044c37500b2485469084cf015a06f202cc13d06ea004c8ad80c500b2264c1608089089a02c404a8a9d14ae2a4454a880d0e710256288809501d502c605f8b950b8602c48c2924b053203b409784b70dda2a2442f857b0032145c0aa814320a903ae2068163206d02fe26084b5172a0c0204ac36704ca08fc555408986ea468418b84b5012a140493d86631c3e08a45b984cb0722123a02cc13d06ea004c8ad80c501d61134198808915322a7454f8a57152225d417d880d00b2149c21d908504be4cbc84382f505c90226062801322b604f4075803d12b20dd40938725210a103c0a580890b8602c414c80ed0dda0ee48438f2920ce063c74c408980260dd4062915b027a03ac22683310e4a00f44ac814b20ea42142078089017e0c3428090670692142430b414b802613049c68184824f144420690f7210a41dc17d830f034e049a075c13d06ea004c8ad80c510b2468489d831d066207e40a58a99153a2a7c4ba8a97050a17ec3a580ea83f3103416f90848297031401e801322b6256426591a1096a0c5c17f814b172a04bc0fc848e82974684062803d027a004c8ad895906624c8c0c280bfa382010c0a580bf04cd0b7e2068b3b1c120c448ce42c7a3e64e3494242c192022b2c11f8a98812b02545ca8b3a8297052c2b48a9884bf2a6453e80bd1539058e27282c1047e298c5658aab0e722afa09ec03d018a133c4eb4033827e043401980e30075004e009817f03c9004e0f28183002604f41ba812504be0acc34b84cf099613140628501144a14642848559014e18a41a382f30dda1af41069036827b079426782510026060c1ba84cb098a140416380cd0e8e04f4339854f0c7e08ac2b88162827b0adc34b813d0ab10b1e34b84cb242a0a7428c82df0ab20654215401383ca004c122822d058d0dce19b833907c1004e1ba81e5099e0944092926b0d3e132c2628183242a031403882a505be065440780128663240447c89070b8e2332163c0c514ea03146dc41e5807a03144eb40898112028c5428a7d017f25cc5454089817e1ad438981e514fa2a740448a9883cb14440f281a7058d0bee1b38a91155a171c4bb426795322b2c54281a70fad099647d8367120109560d08f091b8a05bc77341ef9e16113c7c241a7882a2a620d0c1ef0b0605d40b98dd481e733340b38c5c81df1cbc39a8488807b0dd401e40dd8c16401a01ec165034200f407980c5014e14bc29580ef01ba0adc0d3812f08b60fbc12b9007231a163a0d3c1650b2607520d0c03d0d2e03bc06e82b702ca01ac0d086730a5e279459b804b0f520c149e2825724d60a6c61280d50a321ef2079c7bf007b0dd40d380ef01e614b4297852b01ba0adc0b280e30a020954092845b007a075423582e51512153c9e94255834e140407780c501e6029c06e816504aa099457e89e084cb037407781a702ca0cc20d3c16501ba03cc339826724d6049415b804b034e4f1413282a484cf03bc079852f02ca2c9c06e867313ca0e0a079c0ef01ba05940d0837501c614041338f9d05f603cc1b99241242a065c153827a86e70dd406e80ef03420594280826705f609547ce837316e646842fc82e515124c6a1b9c16503420374077826706630cc40ea42fb82ca11ec7ce849f240e1372133c3750d3e49ac8be82670eb909560b284a3247a481c23581d4801300246ee81671b9907563bc8a7e834306840198fda839f3cfc0db90a483430dd407780dd02ca2c9c0d085090eba0e0a0d0c16501de154c0d0926b04ce45f20d0c0dd02ca03bc5938f9d093e16f41c141418a1a23e2093ca991202245455e40ef81ba0adc0b2869b0b72463c26484c303420bec07781270cda14bc2a7855108ca038c2808ded0b5a18fc14e81f71cf1049e06e85b9056e068417d84c30992095409340ef8b720adc17d84c30992463c34d8b270282049c077863f08ca14bc4f28ded0eea0a720d0c3750d36059406e80ad22de463c062855901e6461c05381a101c637b4153827d039e06d42e48a74839f17c439290368343059406e80ad0d3615648c3916f164e279406e85b9018a1cdc2f88372815b130c264918f0b721a6c15b85550a9e13a40a0850106920cec2d681cf0e1a06841dd80ad045617c43d885f882831a6c2dc82b709d2153c593870d07764f1402540dd82820594237814103aa03140b288f914fa2a7454c80dd0ad105061ba869b02ca03140de814122fa04942f8855f06e71c9432c414182ca06f490a81d5018a23e452b8a7d046a050406e83730be2) (ReplayFast.packedGroup 6 0xe9482744258cda1092025c4bf00961fa45bc402388fa008a264c62109910b0655082c084cf126c13341bf820a06fa0e1c4f10385145e00988c08a27004c4494511802621da286c0130f811426009882889e7005430244ef8a4206520c4c12f03110fde1fb8c8e855b18ec156419182620642170c3a105c1139e250855a804704c401144c989261fba25fc4bf16c110d65668ac3086a25fa0afc4c902bd139606381b289bb295c07a8a5e89b729ec4b8843b14e903de0298a7b11ea25c45378a671ed603da028d00300a24082141d13720e107fe53e80f51509021e10081ff010e47b212ec25d16620a0c53541c38386065226bc14f1729130e2618e3c899f0adc10c84e8899745541ae8535060d1246745904b075e411a01bd13d0ca200da031c35f16e6018a221c4430dfe4552210c183004d0c0e78a8953204d06f685189531e75057e0de8f60815b057c0564135881a04d4210406587560522030cdf500c20194181416f82de059c6e4447f8812166c12844518c5e18dc22a435b90720f8a168c49109550afe15f891a84ef408c81583a1204d02a623f8b350151057e04b807f00fa09da031c35d06b6018c0af42b5a6f60b42139c217043209cc2e5811482b70acc15a80ac806f2dcc0ad89f1006e0d8a056c451015a45e2063c665018d132688e912107564372139c11504e605f2262c5fd0455108656d8420822f131408b8f071ea113167bc8eff1e99130e5868e23074238aa25fc7e316cd12ae26b8a34822f0eac1cf8f6e819f033c0ff871b09f9033e13e80cf020a1c6c08b442b8856080211ec23d11b5122e0ae819d0c0e04fc086815d02b61db40ce800f0d8902f60298a7514ce02f447a4489887a259a0d3c1a709122ed414a89b289130a4414789cc8907386c18690ac88f717fc324447988f611e4469447b851e139a023c047213e188c84d447985222372028ce871fee014481e44698b56330a216d311085a065a20ecffd1bde0c4480144198c0e0a721f9c053168e08fc48f438b88761f7a1c1c4a3240d05e60b981791b9100e601c90f682d7029c504411781060802050d00701423a2a06ec0dd02d603740bc8116867b1a3c92d425580c649da0dccf111bee05dc80141a1837209540d08dbe85f30f6424742859e2a05dc6fd4279a57e006211ac4a3100d063e6fe81771e2d062e2c684690b0d05c627f81210d16001c21d8285052a12ac3ac865b11ad045e6fc81771e2503ce2f085d505ba10cc3dc40c988e603244eb80c911ea03cc17c845b046a2e7c175869d07ce299a064c47303160e0c5cf8171140a23840648013140d032600384290d1e0db408b84ff09f2282c34a8649088e1114140895b13fe280c04880c882e30e0c1758b9f031e062c1c5891f0026001c214892104f20db408b817702e23d841038eed0e320cf489e93aa8717001c96d4383800e062c21484a10706281400280131576281c154836d022e18c427f8a0a87070be40c7418b8026062c250838b0706135425b8a1f13ad0e2e0c7838383160be41c1416b82d6372a17cc01307e60e2c17c43f39b9605c4776838b8942201a1c1c0130316275c50288e1140e0484347836d02ae1d643b980070026281c2508abb09aa152c25a85230cde27f2189c5250625062e0c5847286d7001c49a43258946302213cc0071bf1062e5cf82eb0ec6062c00982791c72391c153427985f6127c28e84d5096613aa120c05d0329063e00390068317004c26c818b031e382447a804513ad063e0c5801305f62e7c18b87b701e1062e00982fb173e0c5c3db8243041a116a0bec083040503c600383f28097062c21b8418806b29ec5378a6b11ea136c4b8403186d62daa013c013006a009c1598030806b009c025803500da336c66b830b048232ba013c483004d03be0108324806305f4025402788e6004c5f9803104f2391c11680270062004c1c1806d08f2012a018c47300d6012c018803500ce01b40098bf3166e05f423d80d70be2179c0788201071603bc370835d083a4b0c93e9057111e0ce433692230bc6063a23dc06d0026012c0be8479806a0ef2239c01309b107f627487af0caa07f2238c01301ca029c486438b93f20e2a237cd0309d647e20b6c2b701064a4a08dc473244d013602680838106046a044c0890ada0ebc0b64027800e299c47a80a3004d11ae00389d6804f001c4eb8a7511ea009c53b43df87be0f8c04284410735119611d891a88b729ac47a823b13ad113e3cb85710857021c041847903fd108e7b58a7a883b127c52a8c0920ad105627784f287df029c93180e487af1fc449e8367129d0f4e37f905687232d846918b40870713642f8858a82fb029c0be80e486eb1c641264331852a0a3c5a642798d3a16e413c431f89ea13c431543178d2a192a182d1c7258508be117831e85ff23b46c28d7285f711f423a84d4845f08bc53e823511f10bd61b2859c85cb19b42be86fe85bf26fc37989ca85831ae40e6429986e2435213cc2471069099e00e879c83bb04c40ee4265800e0f5a12fc00708e103de08c80f6801b146c00641e9875207a2127c007049d097613c8b86837f06fc39541c9892e20020d2c1c90ecd03b600381a481d703b407542418cea000a114c00704b9089e055848a833b04fc0ce40a7800e029a106c0070846405a0fcc293153907961f7898e837b))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc7f984b305a6482404a86e123ce02ea03dc16d00260f0c6ef807b0942134425a87f713263d2c919407b800a01ec21341cf802639dc0e7885f0b7d073e6d48d53093e39dc2dd90ca8347004c370416b80260f0c48682c10cca45f4329412ba0d6254c79641139ffa3c24804900d0756254a087c5210a3103de00980ed13260a1c06c8ffa81870b4425540ad873e04aa046c14d043213f2020c5e709cd00be10e815c80030004017803d0be20d2c1a4809706b6027a01ec02f25ce00040458097013e2dfc11384010dc60a242f88c8f095900be000801301861404017849f06960cec1a4809f16fe025c1ad803d09ca43548f980150026354c20685bb047100f6017801300ad00be06180010a02038c0bf822d013e01fc01786e301ee087c076804100fe05fc07b821f01da027c371839d04a202b497587a50026134420684a3039d00be061850101c605fc000809f00fe043c09292a12376091404b808d045a004c6a982c7032a044c0178ddf0dc200f2089c12525420b1c03f809723ae452411c81130cd6155a087c2a7053a09442238607125a08aa07bc05d121a334c5b2403d802608cc08792cb1fc61a2c01e40c38002022e034806f021100d610a8386800305fc000803525ce131c26685f10bba17bc066801303fa033423d8289011605ac1448347041a0b12045c34306820f8c5b88463202d00d6000803502fe0d141a48501019a004c6a98e770f6e12d406185f8808309140204035800205fc11680131aa603dc01a8125048a476416b8665121a0654076804180a629d447a8a6709b611a201ac0cd045a004c128808b006a01041068a6f14ea29dc1b68da480831b8c0b54035819a0d0c020864f041a00d2045c5fd0026354c251808b03bd03de0668013081e103437184c30bea038c07b816b024a0b5c8d492a10cc61b9c163823882d7004c14481fb025f029c48680d88117004c1a084a3068e0bcc28084d107ba12d4045878681ef128c1da84d1096a0f42054c05f23d649f201ec68f159d000600080a905360b3c97382810026015c6a987bd032e00f4223840f086900f60bf800101520a6c97380131aa6065c9bc82cf00ae1ef46d48245024a0a04911892d007a038c28091a92542044c37382c709460bcc376816a807b004c6d48365068201a41b884c3007a103c04a812e81530004973801300ae0004122817f054a4b9c09282810026354c054834301c614048dd92a1032a0b1c1a381a3057a014c07b868114f5068e1a3844102bf0af421e40a9a5ce004c6a98da9024a0a04054815f01c614048d491bb25421b9c0ca816b260208da0b5c3dd071210d20afc0131b520a0419984c30cae10f40258007208d02a697380131aa636a4092840f081a17d437d84c301c646a495086e7058e0cbc1c2834d09460f42000c0010be2177415380a909d6029c1a28349141102a62f785f1053a181c16f8e3905d20d0c0b540018026015c22b850101c60a9c140817f02ca08b40098da90152030c65d8001085211140af8a690721057e140800708790006911834d121a1ed40af879f0f5a4f6c50480010345030e207840d088e0f841c283ed0f0d02a60098d53089a128c19b834705e6173c2688353125a243486a84b50dda06541ff83dd1bbe02a4061838f103e0e040ff4457854e05fc00983431b520f0c496845683b320640ec8508886b377c21e438186da0d9c54d8aa91ba249d45624187830e29da16fc349160508ae11585b1026217f2162c4db217d0a461488bbb052a26da0ffca8515961bd454c40c380260b140ff8353070214fc1eb885b01864b2c29542c5802607fc16f853f10b60b143c787130e2e1e4c3ad843518c22a1223fc21508550ad610b847f022907fe26e81ff0972149429a8dd30b560ad229ac55d153914ae162811f0f021c5c52e932915451456029801314ce29dc3cd88f4825f004c28a812e8a5319b47cf92628a4f2684048891e89870d04020c06f00d20d0c1f183e1010a01021c7c0070a4e25d211bc2a5069a0cbc11b838f25e10106034801900821032231c0130985044e09282cf2542044c1a6445784a2118c081845688c717f439e40b5816a118a290c0070a41130e00380a715262ad448681d914b5044e3de81130c8d12e6009890315922b3c5cb8a9a862b1994336864882df05bc18a40d9800e0362157c4a70bca0c7c157430789720c1a08bc4c302ee045a097c08916ba2c8c56e8a1b169d01463bf8051025e2d821f7c01307dd149e6ae8980887b014c53a8a73231625c221bc43d087210dc4c2452198ca2ad213ac2750b95147631c86310b9509d613a842c8a332ae45498ab10b5225e20e9c1d321dd14560428514825f0db45b1403f825e00fc00c443d959a10f44bf438d871a2aea20cc6470832193a28ac6b70e36112a278c28914ea136c5098a6a890b0a9c14e826d0c8d11fe137848502f903162cb86e28177097402980c50f1e4ddc35f80ba85130a249b9429394d6275c0f08a76828f051c53b429185260a4414789d288c72b9c5be81d916990da61b48b8c886b3ea424383671785102628a8a6a88030a9c14e84470c0e38e2198c97d086902ee05d937708c623945c2428986620a2210dc47f0812094410d840089130eac1cf904483732a4c9bb8ab282f30f9475a4169837205e40b442d185a2122452444bfa082) (ReplayFast.packedGroup 6 0x24340ca422b80ba0b02114c971086e2ae421d8ab2842300740108db681133b7c04482291da5022673283331d9208cc75c80031b7a007c11b8ee304560c3476184b506863b84108808902ca05dc26c85f11d45022626f84950272254c36486cd0e621dbc9a6808908620fb4190834f060108de11483451da508a611982291d7108ce1a08edf094608cc76982391d8608ac25a84d5046e000c0c282391d86269420193008473000c1878dbc84673b4c0018dbd094608ac1194237800636f4251822b0be208ce26884b5061e3b0a115ce65000636f47488175000e08ac1bd801d02721b343b78ee30a7a08cc8c98ec8846708cc19b8eb88467000c6de8e9102ea001c115837b003a04e4366876f1dc614f418891931da60ccc764422b86923ae411485551da508a618880031b79089622c82e90191087e0b280268423001c748420ba042052478841fda04e052478a416d879e1862096c12d266d05ae0b58283213905ae0b5908f074a41b20b5d137074241a20b1c16312d502b6331866b0ce605b2032c00523ae0844657820b043a30fc0568ceb00ca338a056c20b015a36ac1088007043a32bc0b5839d074a07f2056c211195e087461f820b021a08a43688723000e05ac056839d075648a46cd421d82ca009c2404211a2920012105d34b000907fe2f3800483fb48a46ca4047808e418c82f861f20c103de25280f708a107ee24f870503f6134204cc05d0131070e0e1827105d1018603092c283f717b42ed830880fb01f404b41f1807a095a081c3bb020507b63f9895a805f19ac331819d005d077e2b08d6483b312dc0d041d7896a073e2509342838b43540c341bb8ac201dc355876915c2024c2c486810172082a09dc49b003a05dc09d41b38c821e320c1c4a50dca06cc315878c830300ec76b416f89da1eda087c4a10bce0f1c08790de82db05340f992bb0c4d056e48d8053047e2d020a3c6b90c5904be0668695098e133423d410f8c7218c421982f8802311f423a92bb0021042632386030c021d52083c277091212fa081c273085503de34b84a10c5e143c2a780e705f1036e8cf92f1254503563278f9f1c7102ee0b791b6816b078411d81ba814b029458d40a9813e3a2a04cc02700e1023e092801305ae1a7426c407b8be20752026c013028e013200ac01311ea275c5288a770b0229d2001c0270306012403d92e7002a000c980837100be0cdc26590d50806089c17580191aa2033203fc371015101460098d3a802b01b400a404d811e1022011c01307ae14fc118810700260f5c118836912750056026802700f61334973801300fe00540278023091a033455087ab055218cc6a885a48047009c03d807f002a013c2f3804d271a13342638023013203ca011c02700f601fc2ea8015009e178497384c70b32008c2748d5100ce009c03d84cd030201fc2c882c10b2e01349c692e70026036c076828701b20c6a00ac06b00ce009c97380490026025c04f81090ff600542cb83d5057219c4028815b03ae34dc05a8cce81630b9c066407f809a009c03d81810306004c370806b00ce009c0b280b100fe025c0848073021a32bc61f8d8d1a3233ec01280f68163009c9738165011e40f478890211d0e02561d88148811f004c097404d804e01ec024805f00d601342f385d5011e005427980951676017c1b085e70131023e01385a7004e01ec02680cd00a217842ea85e725ce023c05880130f660a9c321834c81630d6404cc0a70779023e06682a90c660a9a028d2fb009d013603d80270092060c02680510cf6013c3b1905700323f942018b3a80a302ec013818300f6131c02680b100be0124009808f0672132c1ae90d508064c7c053809900a1023e03d80bb0bda009c973804d0092060c263806b003215240668131030202c4112810301aa43541a6866d09f2107c04740d5819a017c194833b021e415c22c83f5022a09b406a410f819a04c4336829d2446178a081d31f0f220e1c19d84848177009c0c1807b25ce0134058804900d60064246816505d62e7c82b90d5167612f42f9869501760fdc19c841b06760e641ce82b107d204c413281d9060502ee09883fd020609fc15180cc816304cc2d3404d80d6017c026802700be012403584f300f6133400a816d20ae2cec69985f5044e12f486a807b0bda009c02484cd00be01ac00a84f302da06048f584c7016219c42be80ba8163009c024806b09e600549738013022a066c16e8b77082a1c1c058844905420cec04480ed021d05b6339870905c903de104846c81770cac3aa408f81ee004c04780bb0a1a08c428840f787d222443dd83130a2502ee0668281011e145c1938dd0811f033414083e90a4a071203dc067002636a40138049003201b405d807b081a17d40e7818103062e5442f840f1aa6023c9c683d1047201ac331866b0ce619dc8be925f121a04540f681950e0e03da047c0131b52009c024801900da02ec03d840d0bea073c0c0840f10be47ac7f9927d094201ac04780ed042204540cd870703e20f82047c0270306004c03680bb1b52012400c807b081e3fcc250839d10be05940b5819b06e60f8486a84470cca023c8be84f082d732bc4a98c3e8177004c00184a300be3fca03dc005002636a40138049003201b46a981810306019c035819b09e605b4041816b032a01ec24f8e7700ae)) (q (ReplayFast.packedGroup 6 0x179c803404b802617a40bf85f7121901261168127029e02ba011c00915ba0aec226816100260124035814f0046001c55a8ab3033a012a011c161013601ac0a780010146130401190031bde0c3c7ff40238576008c04c40a3824e0d7c19b841c80d70004057404987d2002456e806b0092004c0938a6f16c20dac5b1404980ba053c48686730091026e0b0809b00da000204dc2bb089a0d94009815b03724ddc00388a5114625045e8900d0586401c389865d081e101c37e8ba11722028c28f809a8147028c0039263121a003409f900b041e084c24984fb260e158c2d7919482b70d9415d809909ae053c0ad84070631026604c8919000e0676540823111f905be000818482c326741478a6e824f246c1188b22815f017448680af038d012602484ba8133049c4a0404b8f8a004638b875b090d002656e8b41024a246c1f4805d037e0044092805d25ce009c34e82d70a52026416c8e47037e0d0c199920f0012058448685370095058602e8529037e05840ce803b0096498c0e282691c720a92025c533014e05bc7468a8f0095002609292e7004e017434e82d905ae14a4907809906660d041a18e4714ca07b4004913d04a60af2004cb6500120a6c32b804a84a728340a6401196820fa41298011000616840a3812523720d948be8665121a04fc15f874d081e0322008ca65000e3d2c8ec829b0d320174092825f2372483c1a18011081e065c579425f80ba34445b2425394de001c2078e8a828f004c001800109b103de32080cd01ed04e624b9273027100160028146815b00140564241800a0f7a0fdc00503f507c600281f081ef001407b4183800a060a087c005021d0606002818080030014000403d800a00f2020c00500810236002808c846f00141834227800a0ad2081c005020502060028080844b001415740cf800a033a079c00501e5088e002844a82fb00140be4083800a020a10ec0050f5d07d6002831e83e7001435b4059800a01620efc00509d5077600285028397001415641a9800a06a20e4c0050e79015e002805682c300140b041c5800a18aa0e1c0050ed900ee002803a8017001400541c1800a07ca0dfc00508c106ee00284588363001422a4155800a0f62042c0050109053600282e8828b001416e412d800a053208ac005022904662f881688223009c0d0410da16e42c48628f4104464062085c0050382002a065c3ad019503fe07684f081df001411240af800602ba075c1f502a9039e002849f0bc2175426384e90ed61eba01fc9a5044e00fa065c3ab0111019e002801301963ab40338ea901ce3a9473f8007014e39540018db302ea254c2a2830d073a3aac3668ea70ede12d48cc8e6b121a03ac73981c9036218544ea804100020612075c005014e09c40ca84750395039e03383411d51019e73f80670026001c0538365066e0712033c0671d49032e1a483451d4a000c75483111b65019e18880031b6500e6296803923c101962b083a900ee0a7a02ac5e90bed013e0028013009e090402e806705f60154009804f04820bec08581bf02fe01946728d5280cb017402781bf0326016c0ee4055830a070c6a9404f80ce0d44034814500be03f4163830f04bd00a6188828a800b001403680ca800b001402781110692019401481650cf601541e081a280ab015402783b507960f141ce8c711b12360c6c68c3b01de35ea014c2b30052043409f84708197013c08880ff27450156980804e805300140148ceb190e013a014c00518aa0194613849b004203ac666810d043a33f42708bf50d921b3c36a873b0ed200a4664931719ba158403b83a91ab2077c1be8ca10d0206ec0738856805331540328c27043a138436787690da21ab4364873b0de21b54086800501d6333467e8bf50052126c0108be500ea158c9ad825319ba0ea46ac812d06fe322c8bf81df19421a0406581bb023208dc02a856484a7001402781ff876a4c02075c25303fe33ac027822d0cee19a42f99149184e17140868c5501d6126c27086c90d9e1bc43b481df19ba4c5c7ee8cc883ff07fc129c2b7269d013e032804e848b0efc2e94239800e37c211bc6c30f3212ba119c57513c108461088e5b003637220a3c571026612842f385050b3d04b6171812c8117019404541318262051a05ac11f01690736032833e801b004c006419b87a20fea079c4a101e500e625a8038828311e40a0419186520a620b7c76b1c7105662cb8e3881571314129400d80064b040b784ed0482073490780fb054e146c14e800d02b207040c8400d815613b412081cd001a49e411980c902de13b412081cd03360a9a0e6c125241d05be0b791d902de4b042768241039a49e4055800d0466066c0644233800209320e6c16f241e03e41194159815607340ac814f0bae095c064423382621e2428d9279001a4b04696865508de07d413c40e79036150a055c34502de146c960816f001a04c415c805d1a5a0d24055819b0a02038c1a5833b06be039c06b822a81cf04c427680e71a5a181c96082b9001a070426084eb08de0c5c13d840d233e1cca0cdc2b9001a13b40008185093e0622055c02700d61c1c2d3819b06960454055808518f5039e2dd85b50819037e0188b3e801b000c00640b7898a0942006c4a51a0602dc098800d068a4b0469680e301be1ae2006c4a51a0649e4073800d09da) (ReplayFast.packedGroup 6 0x1854020402f805a0d0474c402d805e3a4c09b802f1d26128c179802f1d2600dc0168e9c806f00bc74981db00763a7c2098377063a00bc74984a30afe0d24750861f006e0124285801309aa13440708cee809303340098da908a64b9c2004037805e3a4c25484b7006e04a4734403b805e0d1c749402f805e0c446d8402f9cfa001c176802f061605946868e94806f0d1c19b8e9f05c23a5a017ce9306163a7474a84b5180202d47298af712a5008e0038e9302ea254c74e8311061a3a6474a84b5016a12d41ce8af707da056c0654011800e008c017801113ad00be017853d09b1008e011802f8026001c53b4023804607842354023800e2a6400389db005e0484347803706ca055c3ab86b50076008c00980e5035e00240178007008a03044b84023800e276c239802f0046100c0528a948077001c22d4037800e276c2398023004e0db408c402f8026001c47c88df03c2240a011c0270192004c07283ef08e2029c17b80230bde177413a81c9046a17e4024913c8047004c01380c908e212dc8d98146802b00540b2802700f60594088401582ca1a740118e47059a0054017852f030200dc0a6402f82ca1a740118e47059a00bc00a80110112023401d807d0bd2124411a81af07c60022046c1651dad02260b2869d0046391c1668015004e0d0c8dd40158916005201bc1050cda3e7c8ab402f8be2391a011c69d23a900560ae81c30c260882008c0230d3a00548da80fd014e00440b28027005e0d845b981a0805f0044053801502ca008c01381a116e60ccc0464023802a029c0088165005e0dbc011402f92461a7416a83051f3e0f9a011c011014e248c34e801505aa059401382fb01de09ac0cb401580220594123801523d60c141998036802b059401382470be247bc3bc401180261a748be8165004e004406781650d3a4754166806906ca001c1a0808b12e2022400a85b70b6600bc2ef85d90482008a00ac0a7000e04b42948014819f091c0b28027019e02ec8dd91ee819f001c0c340cb992a0fb400782230bda1012054d1ad11e208fc5134083a292320c2f94055801a498a025c00703cd00f60258754802f029c00b80550682000c1b883450686022c8bd8083007a0612041c06900de0ccc02a83410026136406b838d035e2d94004865707c60f8420180850735005e02a83410006004c56080a9068a032c1b88343011645ec041838d035e002400b83e28107059401e8082819701541b88665045a45f400989dd0686488c15380fe815301541a0801315821994001814709b245f44d591e7029e0faa02ac01300aa15e400183410cda19940aa8185014e2b04530409783da2382046c3630ca20952043c0cb12a5020e7fe8f09201a025473e405b840a3c4202cc5e70af2354c1e1810e809b126441b4005894202a402d80050ae2181c5f1822b253e03b40914005810e1a54331808300b6016407d804d0ae2168c1db8005081a12d40cd404d815247640438695226a016c116820d0099021e00985e90361020e02c80f901f6072202dc05901f202a42b881330c6e18bc006827d0dd2023202cc0a9002615c40b080590c6e18bc00680db019e0864267853b025901662b880a900b6113c0be82170c0e04541378059051a009a02cc0a900b601c430e805b0106113c10b8115012e15c40be80d30c0e086409880130a3a1c642d1809b24de103402c405b8ae20414054815923da080c4778cf3010e063402f805b0262040c2d1844707b647cc0a141598ae2058405491d9032a07d40ac8250831b02a4076804f044e113a098c57102c202a409880ed009e056422741618456017423f413181524764098930d04a2181c34a8b44826304c40acc13303261dec11341318ae202a4043821502474764116804c820747642cb85eb049229941f78e8a81b704cc37f805f020502a631986410c76190c06d812302b216540b083e70262377c05441318ae2098c09840a9814e299405441618246165432186330c82056406d85710c7644e49b4930d0402467c6248263001e08dc1798ddf14ca000c3a141238026072a06dc6330c76036c09180130af1048e1f3812281b74c3414d82630c86036c89c86410c660a049a0930506aa05840ac81c114ca029c73e416186aa10f20aac4a102aa13520adc3570601049e7288e8f035a019a091c40d0b86042631d86330259038634a81088113047c04880e1045a001c0098123231e02241408a75012210e40f585cd159d048e07080498026029c024829701b102261ce8007231e476404f85a108460222070c22d000e047c091818d01c1048e0038a74823f001c47a40b5894202d2085c4a1096a02d62f380af80261342051c0b900ee0e8c650409b89422bc2035c3b70d8d012e27a81ba8093001c1494023835e0022008ce4903a900260118009009601ac008828f12c100460098a3711d228d408f80490022499a04cc04f00e101ae009800900460124035894316162f4411d80f51a460d9c5de853903222f3421789c280d7002404c846500d50266091811f128101ae0098009004601244a587170eb6121c5b0404b8012008c4ef8013156a1a4447e80b50e2e1d6c2438ab28093001c55a81e113bd008e00482bb00262b740118049000e118c0538ab5029e498c540813f000e23f43cd810b156d01260248013009602bc0a984a109a2))) (q (q (ReplayFast.packedGroup 6 0x4baa016c4c701e5002e0068e4680130044053890d02fe002400880a7121a498c02a80131e9600b4005812f099a0e4c0c4402d814e24340088297027e00b2017c597088e0382016c0070a290026053926300ba004414b8013000e00240168125004e00bc1b2818722aa018427b84ee805f001c05e402d8012001c08f80a700220a5c5ac8039121a04fc009800712e200b43cd8ad30d522a72004c11f006e017455080a700060044486815124c600248dc81cd00160d040178644806f01bc004800300760e7400892e7014e2434931805502ca001c0058037054e0a240de402f8bda00bc2ed842c806f0e7419b8347054e0a2401b90ba8077029c486800706ca004c0c3803f20ad002604f81af001200449738039014e24340a992631542001c00189710452024401d803d044a000201ec007004608c4535403ba4c62434550803b09821d0c2e081bb007a1824224403b95420dc40c88b8b089200bc76d40398022029c14b800714cd009e00682d2802b004c5ba400d801a009c9738247002a275a013c0130786051c91981cb23b1003601c80070076003c013800d024a013c0388d1100fe068a01dc06d0496000401d801323b201661e192328077000412582cf002600ea013c1250026108401380ed059e013c03880390002092c01dc017039606a201cc473024a1084013804f00e20d940038013048e00541b88a0712b628144fe811d0679009e2108027069200e40a38013030606cc8ec4039800e004c9738232804f10840928069241d006e25080ae801f40dc007914900ca009c007801b00430ecc04e8c94801f000c013801b07663a1c007803b200600841cb83ed007100ee01d801b004e0ecc980403b9d0e3c44007816520422cf436887230076004c00d870b019a016200dc003003640f4035801300e7179c2508e2680d7006c81e80cb003640f42f58027094e091200dc02700360ed4980801b80363a1c81c83af012a003a00dc0030026006c81e85e7094205b4713401ba292408401383b92072000c1d5806b0be2102c1f689e0801f006c1ce9301004e006c1ce800f00cb000c4f0400f896a0fb464a8301001e47dc23b8577231a19e40dd401b80363a1c8a4806500d7009c00180c113c10196001801b1d0e452401385f113c2463464e401b804e000c6fb801b0172400c2f8806507da1032032c0030073009c0ff89e0803701dc01380031bee006c03286ab012601d47fb857b026601cc01c806b004e000c1da89e0807312d41f68c09091e0e6c87b832d007101de0018df7003601943558f11012601d47fb802700ee0fb41cb83b5076640840609039238602ec30640778006128c4f0406b93fe467c05d821502d10196032903d190e032a032cf110d9e000c01384e1017605a42f8838305562782013c06500d640f41e783cb1d0e042c013406b80ca000c6fb80771e2204ec801806b079a3a1c2708165017617c41c1406b80ee40d42b0857f00ca01e40358e8680f30f2481c80031bee3c4409d90032042007459e87cd0176034c81d4077a06a1584032839d0d921b3c39d8079079a0f14743903900ee4d4c1be903307ca0cd4041903a80f31b443918065073a000c6fb9021003e12641774065a06a4d2481e8f11093601e474380cf0d921b3c39d876900c9033e03c8e871e224d2481e80031bee04ec270900302ca02ec2f8838300d501e60018df71e2200749a4903d206a452481083a5019e3fdc03c80db1f1202ec133846d0d92082439d9003191617c419140dba692033c7fb9035207a452481083a51e22000c06d85f102fe06dc00980092312134c0d7825881b740841d28f111bee400c09d89e10d9205e44d240d3893e0b6a067d035269240f48a49021074a000c067820b02ca05a42f88802819f40f48a49021074a000c05d91490415032e001810b13c103061058c0102d1009e01389e080d740d481e9021004e01ac81083a7041501ae03b8df7008a0742013c06b004e408481a83a7012b0594105406b80d6087c7889021012a40f201dd183207900860108f891fee01d40b28df701723c4400984b70076408424e8ca1206e0ec40e7903c807700847c4822d096e004c0b284a3206e389c05a85db0bda00ec81e4021845a04fc0c28ff7041201d40b28f11004211b481e80c1190e40da060c20920422cf436486d50de2215c7e1902d206a300481b40a5873a1c449008106814705cc0bb8df0811b2d541bc8b748087103c015402d95922a6c2e38ad0805700ac0018e0880573cb4015906b200e00b484b8311210a010c06e80070a8a1b343b786c90e6204ac199834301920c3483e9095030a41dc26f934d098210c41a78320805b00b41a29084805b00b4015d0070682421419b834920fa425c26f802b1e59022625b80ae810f02e484a40838ed22c7c2c2407d86ea095a03dc29103f1012617e935880830cdc1a084a30cf2435201dc5c526020e741a48347068217cc04183b5042200ec24980410f161b4c4fb8dc91e52396c0f48f5e8083124c0c585890c3e158488c403b9c6e1b7c89190891da2446c24d80a2806f42e48098f3b000e1324709810d215e0074990402f882e06ea016c31120d5008e011802d06863a62011c02d1d320d1474e802f1d3e3a8473e8e531d2600940168e9906663a5c26f8007004636c48a58e6902ce254c0438139073a) (ReplayFast.packedGroup 6 0x32400284290c9e010400580168083004c26c802f050210a400180c9000a004c020804703f6181c18b4047805e0a0412184290006032400280150c9e011c0d3836d00ed0106140824304b900be01780410852000c0648005002a001c0098453030e00b4251834d06520cc4327922320ae004c00a80030192114c0c3802d094613642ed8005002201740d58b7303421cdc117811280830054009849f08a600b40c3402f800603240088007002600bc027857506920c6a017c429000603240028015000e004c0298a0701c600dc26c8041005e029c06a802280c301bc521838b1481010600a801300821b82029c01309b2171400180c9000a00440d0823503a601ac033806105de1c843b4806900a64032034c0690315019e0338ffc80d710a400180c9000a00445929147015501a6710861f031d019e78681771be5014e78c81771bfd013601b805f0006001c8d4404b815a096c524404386da259a01cc09901d1005e00981e500f6052c17f8017028205c405440378e820052018c015000e004c018905707ad00b600980d7181200b2018c015000e004c17a9057047614fa012c3111bdd00860038dc71c2600c47068025006e386c0108e030036387401c8e19009a1c7c3b7804b1be100e60188e0d1c2600dc70d80211c06006c70e83391c2208e4012936100ce00e41278df080730e9470b91471c2900de04a8e030043008470e80051c2d008605180311c1a05241d583a50762067c70b8e191c2a008403340318692386c11c8e131be2150424b83371c22464c3b886d3006e387400d8e03014600c49aa8066806f0b2c0338031a292385a017c329084a0642016c00707a500ae1888014805341bc05b8ffc804f068c00a402380520d4200fc0070012004c1f9807326dd003e0038009001e45f40d18665066e435200ac0070029002e0058288802f024c22e8162802b003c004c009006e000c003812501c6003400887c900e200e43318f4b004e1b9c15280eb0101002e140809d0165001e1a1800b002e014c00a834506ca001c48c8281000a193a003c00b002e014c00a8007068a0d04036836500262464140809d0c9e193453086950135005e1b8800b000e007c01780430d2a00ac2038467002e04b430381b5027a027c01880228057002c00380430d2a01b4064802b027a16e42a685f3002e00b2021c3f3008500be00f8007068a01b4009802f1b1607c2017c01b00161a541a1802e8063149c5b0402f868a002c0038418803f002c0038345088e007c0348007068a01b400d81f0803f0d14003800b005e00ac0188083088e0e7400a8615068201b4199900920163ff46f79001003e1df4390874f087e104c80283ed135501a634a8597083100be0bd813d07e615340174053800e2d1c0038917002a001c4cc80531682004c0038b4906e23eb459f40538026001c5a48121002a002c1a28371167e148c1308053008b015c062403b8c9a027403340318016165c34a8007068a111c20c4015800e00da005c007006e001c0058a6b001600c453a400b800e0a24226800b007600540228b788077002c018c365000e0a2448c400b800e0a24153800b045a0d141a0806d002600c409e8bb517620dc427f80bf0906429a018c007012200c4003836500762d32018c007002626d401889b8808b13fc050400b800e0d141a0806d0026002c034820701160d0c15382891e1640646f88127201e01143064069800e11341b2801306e201a40468b4680d30dc4003844d06ca004c07a80df1691002e00383650811001e005801309b201b4000917d0172198c23b8185094201ac2078371098201a41fc917d0cc23d2c1a0806d01160d0c19981e309c6001a034c06d000245f433187c9024a01a428381f280d70d0c0368001017206141b884c10f9202ec25082d3050245f43328663024a0d141a0806901160ccc04283e300d604d420683f103ba057a05dc0b909420d041a1808b07c1000600d8000817301b4009800d1b0d02b64f184ff149100c627f803081430d9434882c90e2a1dcc2a3403186ca11341b880a1015a00ec0188ba4815b00c454840a1806226ba037c41113ce0e2c217896c800f0284003833100de3b6a055c11702d502262518088810f038c8dc808080eb000c03a816e80ef004c53b89d1051e2ee2039c36d001d01460398050806f004c01b407580360612039c36d027901be0438e4080cb1c3c0a2401b8842019406685e900260e54006801b0bfa0942032c5e900260192002c0050026000c0394005800a004c04a85e7094201dc06680ad00de4aac03a9205015501d606691d900e901be009806e800b00143e340ad819a004c0eb85e709420f1c8ee85a3015a15bc8ec821a816f001c2a08a76816b1c3c08440af854e1b6204ac09500060164000409580220d2404a40a786da2ea204ec25d0c0e0a2204ac0130aea39241a283bc80b3004c250809500b217542f0821c812b004c07b8641019a039a049c8d3047a232a048c0131691020e206802a80f3110487040778bce02d408d84b30962042203ac17f0be202da037c5e900b101ae00c8151034901960e5805880c3007c0128dc280bb00342c540579aa2100202ac32900c5013e02b8a5503f6176c0ef403d8652034422f844280770a549344039801a45f201bc00901b1006e0bf80010bd2006c128811b000a)) (q (ReplayFast.packedGroup 4 0x3e0028095008a095a002c017000a000c003800f024a3d2c8be87c900ea021c0198663003203ac152400f801e007c007800525ce008c01380050a9a17f4973801719ca1534153829d0d2a07dc39385310ea9005e012801705a6003c013801f0b72033400284cd098e051403280c7069604ba012c00f05a6008a00bc2d3001e005c011c0510029005e00b800f05a6007c0018021002a0c4418785b90012033439b9011201e00fc980401785a60a22007c017000a000c0c28349001e03c40448015000e004c19b9301030e00fc3c8400f802e0d24007802300ae4c02011c003000a06140448017802e002400281650006001c1a5802300b63ff48bd81488047005c02c8004802f00540098029002a00240018024800b004c26c8e47000a116c01640058006004c00a800509460c9459984d503b20bd2002c02d0026136400a800507ae00dc11d8e470a7d001600280070046018c01680170022000c19c8284800b001c01180630026035c00b8003019200140088055067202940fe4023805e0054001807f004500b601380030026114c01684a300223ff40158dee805f005c00180c9000a0044009804f03f6127c2ba834b09ca3efc0189008802f000c0648005002610a401782810082005c0fd849f0aea13947df8030802f00bc140808f0006) (q (ReplayFast.packedGroup 3 0x9342dc8007000614040718009001a06640ea400d941a00d2004c04d006e001404a8003000e017c00489d706720d1c080835100560a2a004c00d000e000c2808009000a025404f824d04ae025c2d685b90d2a00ec05a8418801b003c004c0090026281c00a836d1491002602686150012030c0308429016200dc0028095000e00f417880788013001404a80150006001c0098009001a04948dd87b51bda435401c400d8012113430a80490026281c3418615002a001c021803706da017c080804b06522902004c013140e1a0c30a8005002a00340048043089a0db45108b1d015a1b5c4c68a41015e285a00bc00d0009) (ReplayFast.packedGroup 2 0x280030002001400b8257004e003400380030a02001400b824d0b5a02540048289013a002c00781c4801300440028009012a000c003802125c207bc785821500c6006c00e8ff506720cdc80e856320321f34807400f8e1e0c52006c005002e0a74153860700fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31238 : (runProg 6 (evenMask 217) (s31238,get4 s31238 0) p31238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h72 h76 h82 h88 h90 h100 h102 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u72 (R u70 Z277 70) 72) 102)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R Z7504 u88 88),(R u1 Z4 1)⟩,⟨(R Z1285 u90 90),(R (R Z5229 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6813 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,Z7665,(R u65 Z441 65)⟩,⟨Z1500,(R Z5345 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6232 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7085 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z7789 u44 44),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),Z5463,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2771,(R Z6430 u44 44),Z2771,Z2771⟩,⟨Z3585,(R (R Z7197 u44 44) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u116 Z1006 116),(R (R Z5085 u78 78) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2110,Z5587,Z2110,Z2110⟩,⟨Z2976,(R Z6636 u44 44),Z2976,Z2976⟩,⟨Z3832,Z7305,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u86 86),(R Z7524 u88 88),(R u1 Z43 1)⟩,⟨Z1387,(R Z5264 u112 112),Z1387,Z1387⟩,⟨Z2343,Z6106,Z2343,Z2343⟩,⟨Z3195,Z6841,Z3195,Z3195⟩⟩,⟨⟨Z512,Z4656,Z7688,Z512⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5390 u86 86),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6290,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3317,Z7116,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z7826 u44 44),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R (R Z5513 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6476 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R Z7227 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1081,(R (R (R (R Z5111 u26 26) u78 78) u90 90) u112 112),Z1081,Z1081⟩,⟨Z2142,Z5729,Z2142,Z2142⟩,⟨(R Z3014 u90 90),(R Z6682 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3874,(R Z7357 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z139,Z4360,(R Z7553 u88 88),Z139⟩,⟨Z1414,(R Z5303 u112 112),Z1414,Z1414⟩,⟨(R u102 Z2379 102),Z6148,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3221,(R Z6874 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R Z591 u44 44),(R Z4710 u112 112),(R Z7725 u44 44),(R Z591 u44 44)⟩,⟨Z1623,(R Z5407 u86 86),Z1623,Z1623⟩,⟨(R u113 Z2636 113),Z6336,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7141,Z3458,Z3458⟩⟩,⟨⟨Z922,(R (R Z5038 u76 76) u112 112),Z922,Z922⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z5535 u26 26) u90 90),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2875,Z6540,Z2875,Z2875⟩,⟨Z3706,(R Z7244 u82 82),Z3706,Z3706⟩⟩,⟨⟨Z1168,(R Z5171 u78 78),Z1168,Z1168⟩,⟨Z2171,(R Z5828 u112 112),Z2171,Z2171⟩,⟨(R u127 Z3062 127),(R Z6749 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4110 u76 76),(R Z7404 u88 88),(R Z4110 u76 76),(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z4410 u26 26) u90 90),Z7641,(R u79 Z343 79)⟩,⟨Z1471,(R Z5324 u86 86),Z1471,Z1471⟩,⟨Z2478,(R Z6189 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3248 127),(R Z7049 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4923 u26 26) u76 76) u90 90),Z7753,(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6384 u44 44) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7169,Z3521,Z3521⟩⟩,⟨⟨Z967,(R Z5066 u78 78),Z967,Z967⟩,⟨Z2028,(R (R (R Z5568 u26 26) u90 90) u112 112),Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6580,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3765,(R (R Z7273 u44 44) u82 82),Z3765,Z3765⟩⟩,⟨⟨Z1200,(R Z5202 u86 86),Z1200,Z1200⟩,⟨Z2187,(R Z5869 u112 112),Z2187,Z2187⟩,⟨(R u116 Z3108 116),Z6778,(R u116 Z3108 116),(R u116 Z3108 116)⟩,⟨(R Z4170 u78 78),Z7451,(R Z4170 u78 78),(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4252,(R Z7508 u88 88),(R u1 Z12 1)⟩,⟨Z1343,(R (R Z5233 u26 26) u90 90),Z1343,Z1343⟩,⟨(R (R Z2291 u76 76) u112 112),Z6006,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6824 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,Z7671,(R u65 Z450 65)⟩,⟨Z1508,(R Z5350 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z6244,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z7089 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z7798 u44 44),(R u79 Z750 79)⟩,⟨Z1817,(R Z5490 u112 112),Z1817,Z1817⟩,⟨(R Z2777 u38 38),Z6446,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3595,(R (R Z7203 u82 82) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z1025,(R Z5089 u78 78),Z1025,Z1025⟩,⟨Z2116,Z5605,Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6646,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3848,(R Z7313 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4302 u86 86),(R Z7529 u88 88),(R u1 Z91 1)⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨Z3200,Z6846,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4664,Z7698,(R u79 Z550 79)⟩,⟨Z1553,(R Z5394 u86 86),Z1553,Z1553⟩,⟨Z2594,Z6298,Z2594,Z2594⟩,⟨Z3412,Z7121,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4987 u76 76) u112 112),(R Z7835 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6492,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,(R Z7231 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z1089,(R Z5127 u78 78),Z1089,Z1089⟩,⟨Z2146,(R Z5734 u112 112),Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6696,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3881,(R Z7365 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4376 u26 26) u90 90),(R (R Z7559 u44 44) u88 88),(R u72 Z173 72)⟩,⟨Z1429,(R Z5309 u112 112),Z1429,Z1429⟩,⟨(R (R Z2397 u78 78) u112 112),Z6166,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3225,Z6880,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),Z4724,Z7733,(R u15 Z622 15)⟩,⟨Z1630,(R (R Z5412 u86 86) u112 112),Z1630,Z1630⟩,⟨(R u116 Z2684 116),(R Z6350 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3488,Z7151,Z3488,Z3488⟩⟩,⟨⟨Z939,(R (R Z5047 u76 76) u112 112),Z939,Z939⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5539 u26 26) u90 90),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2883,Z6546,Z2883,Z2883⟩,⟨Z3733,(R Z7251 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5186 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2175,(R Z5834 u112 112),Z2175,Z2175⟩,⟨Z3084,(R Z6757 u82 82),Z3084,Z3084⟩,⟨(R (R Z4128 u78 78) u86 86),Z7423,(R (R Z4128 u78 78) u86 86),(R (R Z4128 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (R Z4416 u26 26) u90 90),Z7646,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1481,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z6196 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z7056,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4930 u76 76),(R Z7761 u44 44),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6396 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,(R Z7177 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z972,(R Z5070 u78 78),Z972,Z972⟩,⟨(R u36 Z2036 36),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),Z6596,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R (R Z7278 u44 44) u82 82),Z3774,Z3774⟩⟩,⟨⟨(R Z1207 u8 8),(R Z5207 u86 86),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 Z3112 116),Z6786,(R u116 Z3112 116),(R u116 Z3112 116)⟩,⟨(R Z4178 u78 78),(R Z7469 u44 44),(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4260 u26 26) u86 86) u90 90),(R Z7513 u88 88),(R u65 Z26 65)⟩,⟨Z1364,(R Z5243 u112 112),Z1364,Z1364⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6831,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,(R Z4538 u112 112),Z7676,Z472⟩,⟨Z1515,(R Z5365 u86 86),Z1515,Z1515⟩,⟨Z2541,Z6256,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7094 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4963 u76 76),(R Z7808 u44 44),(R u79 Z754 79)⟩,⟨(R u36 Z1831 36),(R Z5499 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u102 Z2782 102),Z6458,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3615,(R (R Z7208 u82 82) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1064,(R Z5099 u78 78),Z1064,Z1064⟩,⟨Z2125,(R Z5634 u112 112),Z2125,Z2125⟩,⟨Z2994,(R Z6654 u44 44),Z2994,Z2994⟩,⟨Z3859,Z7334,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4316 u26 26) u90 90),(R Z7537 u88 88),(R u65 Z116 65)⟩,⟨Z1400,Z5290,Z1400,Z1400⟩,⟨Z2354,Z6130,Z2354,Z2354⟩,⟨Z3209,Z6854,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),Z4691,Z7708,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5398 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6312,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3432,Z7130,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5004 u76 76),(R Z7848 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),(R (R Z5521 u26 26) u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2846 127),Z6512,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R Z7236 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1130,(R Z5141 u78 78),Z1130,Z1130⟩,⟨Z2156,(R Z5747 u112 112),Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6736,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4056 u76 76),Z7379,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4396 u26 26) u90 90),(R Z7566 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5313 u26 26) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,(R (R Z7039 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z7737,(R u79 Z657 79)⟩,⟨Z1648,(R Z5416 u86 86),Z1648,Z1648⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6360 u88 88),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3495,Z7156,Z3495,Z3495⟩⟩,⟨⟨Z949,(R (R Z5052 u76 76) u112 112),Z949,Z949⟩,⟨Z1978,(R (R Z5560 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u116 Z2891 116),Z6554,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3756,(R Z7256 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z1184,(R Z5191 u78 78),Z1184,Z1184⟩,⟨Z2179,(R Z5847 u112 112),Z2179,Z2179⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6763 u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,⟨(R (R (R Z4136 u26 26) u78 78) u90 90),Z7435,(R (R (R Z4136 u26 26) u78 78) u90 90),(R (R (R Z4136 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u88 88),Z4440,Z7651,(R (R u72 Z404 72) u88 88)⟩,⟨Z1491,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6206 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),Z7067,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4936 u76 76),Z7770,(R u15 Z731 15)⟩,⟨(R u102 Z1755 102),Z5442,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2739 113),Z6404,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7186 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z978,(R (R (R (R Z5074 u26 26) u78 78) u86 86) u90 90),Z978,Z978⟩,⟨(R u102 (R u72 Z2060 72) 102),(R (R Z5579 u26 26) u90 90),(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u113 Z2947 113),(R Z6612 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3817,(R (R Z7283 u44 44) u82 82),Z3817,Z3817⟩⟩,⟨⟨(R Z1259 u26 26),(R Z5218 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R u116 Z3117 116),(R Z6795 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4190 u86 86),(R Z7479 u44 44),(R Z4190 u86 86),(R Z4190 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4270 u86 86),(R Z7518 u88 88),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1371,Z5260,Z1371,Z1371⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨Z3188,Z6835,Z3188,Z3188⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4632,(R Z7681 u44 44),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R Z1525 u26 26),(R (R Z5369 u86 86) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2549 49),(R Z6274 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z7111,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4971 u26 26) u76 76) u90 90),Z7819,(R u15 Z759 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5506,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u102 Z2793 102),Z6466,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3619,(R (R Z7214 u82 82) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z1075 u69 69),(R (R (R Z5104 u26 26) u78 78) u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2134,Z5655,Z2134,Z2134⟩,⟨Z3005,Z6668,Z3005,Z3005⟩,⟨Z3864,Z7349,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R Z7548 u88 88),(R u65 Z127 65)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨Z2361,Z6140,Z2361,Z2361⟩,⟨Z3215,Z6868,Z3215,Z3215⟩⟩,⟨⟨Z579,Z4698,Z7716,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5402 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6328,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7136,Z3437,Z3437⟩⟩,⟨⟨Z887,(R Z5011 u76 76),Z887,Z887⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5529 u26 26) u90 90),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2852 127),Z6526,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7240 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1142,(R Z5147 u78 78),Z1142,Z1142⟩,⟨Z2166,Z5751,Z2166,Z2166⟩,⟨(R u127 Z3051 127),(R Z6743 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7399 u88 88),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7625 u44 44),(R u15 Z320 15)⟩,⟨Z1447,(R Z5319 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7045 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,(R (R Z4918 u76 76) u78 78),(R Z7743 u44 44),Z683⟩,⟨(R Z1657 u88 88),(R (R Z5420 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6368 u88 88),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3501,Z7162,Z3501,Z3501⟩⟩,⟨⟨Z961,(R (R Z5057 u78 78) u86 86),Z961,Z961⟩,⟨Z2015,(R (R Z5564 u26 26) u90 90),Z2015,Z2015⟩,⟨(R Z2909 u88 88),Z6566,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3761,(R Z7265 u82 82),Z3761,Z3761⟩⟩,⟨⟨Z1191,(R Z5195 u86 86),Z1191,Z1191⟩,⟨Z2183,(R Z5863 u112 112),Z2183,Z2183⟩,⟨Z3101,Z6772,Z3101,Z3101⟩,⟨(R Z4158 u78 78),Z7442,(R Z4158 u78 78),(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4460,Z7658,(R u1 Z426 1)⟩,⟨Z1495,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4941 u76 76) u86 86),Z7781,(R u79 Z742 79)⟩,⟨(R u36 Z1773 36),Z5459,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2753,Z6420,Z2753,Z2753⟩,⟨Z3561,(R Z7192 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z987,(R (R Z5081 u78 78) u86 86),Z987,Z987⟩,⟨Z2084,(R (R (R Z5583 u26 26) u90 90) u112 112),Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R Z7289 u82 82),Z3828,Z3828⟩⟩,⟨⟨Z1277,(R (R Z5222 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨(R u63 Z3126 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R (R Z4200 u26 26) u90 90),(R (R Z7496 u44 44) u88 88),(R (R Z4200 u26 26) u90 90),(R (R Z4200 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R Z7505 u88 88),(R u1 Z5 1)⟩,⟨(R Z1286 u90 90),(R (R Z5230 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2271,Z5992,Z2271,Z2271⟩,⟨(R u127 Z3152 127),Z6818,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,Z7666,(R u65 Z446 65)⟩,⟨Z1502,(R Z5346 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2533 113),(R Z6238 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z7086 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4949 u76 76) u86 86),(R Z7790 u44 44),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5484 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),Z6434,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R Z7198 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u116 Z1016 116),(R (R Z5086 u78 78) u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2112,Z5600,Z2112,Z2112⟩,⟨Z2977,Z6638,Z2977,Z2977⟩,⟨Z3842,(R Z7308 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u86 86),(R Z7525 u88 88),(R u1 Z44 1)⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2344,Z6108,Z2344,Z2344⟩,⟨Z3196,Z6842,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R Z4657 u112 112),Z7690,(R u15 Z518 15)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5391 u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6292,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4977 u26 26) u76 76) u90 90),Z7828,(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R (R Z5514 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6486,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z7228 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z1083,(R (R (R Z5112 u26 26) u78 78) u90 90),Z1083,Z1083⟩,⟨Z2143,Z5730,Z2143,Z2143⟩,⟨(R Z3015 u90 90),(R Z6684 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3875,Z7358,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4370 u26 26) u90 90),(R Z7555 u88 88),Z141⟩,⟨(R Z1416 u26 26),Z5306,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2380,(R Z6150 u44 44),Z2380,Z2380⟩,⟨Z3222,(R Z6876 u44 44),Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4712 u112 112),(R Z7726 u44 44),Z618⟩,⟨Z1627,(R (R Z5408 u86 86) u112 112),Z1627,Z1627⟩,⟨(R u116 Z2678 116),Z6342,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3460,Z7144,Z3460,Z3460⟩⟩,⟨⟨Z926,(R Z5039 u76 76),Z926,Z926⟩,⟨(R u102 (R u70 Z1965 70) 102),(R (R Z5536 u26 26) u90 90),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R Z2880 u52 52),Z6541,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3716,(R Z7246 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1171,(R Z5175 u78 78),Z1171,Z1171⟩,⟨Z2172,Z5829,Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4122 u78 78),(R (R Z7406 u44 44) u88 88),(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z4411 u26 26) u90 90),Z7642,(R u79 Z344 79)⟩,⟨Z1478,(R Z5325 u86 86),Z1478,Z1478⟩,⟨(R Z2479 u44 44),(R Z6190 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7051 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4924 u76 76),(R Z7754 u44 44),Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5428 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6386 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3536,Z7172,Z3536,Z3536⟩⟩,⟨⟨Z969,(R Z5067 u78 78),Z969,Z969⟩,⟨Z2029,(R (R Z5569 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6584 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3769,(R Z7274 u82 82),Z3769,Z3769⟩⟩,⟨⟨(R Z1203 u8 8),(R (R Z5204 u86 86) u112 112),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2188,(R Z5870 u112 112),Z2188,Z2188⟩,⟨Z3109,(R Z6779 u88 88),Z3109,Z3109⟩,⟨(R Z4172 u78 78),Z7454,(R Z4172 u78 78),(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4254 u86 86),(R Z7510 u88 88),(R u1 Z16 1)⟩,⟨Z1355,(R (R Z5234 u26 26) u90 90),Z1355,Z1355⟩,⟨(R (R Z2292 u76 76) u100 100),Z6008,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3163 127),Z6827,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4522,Z7672,(R u65 Z452 65)⟩,⟨Z1509,(R Z5351 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6246,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4954 u76 76),Z7799,(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),Z5491,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2778 u38 38),Z6448,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3602,(R (R Z7204 u82 82) u88 88),Z3602,Z3602⟩⟩,⟨⟨Z1045,(R Z5091 u78 78),Z1045,Z1045⟩,⟨Z2119,Z5606,Z2119,Z2119⟩,⟨(R Z2990 u26 26),Z6647,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3849,(R (R Z7315 u44 44) u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4304 u86 86),(R Z7530 u88 88),(R u1 Z92 1)⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2349,Z6120,Z2349,Z2349⟩,⟨Z3201,Z6847,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4672,(R Z7700 u44 44),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z6302,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,(R Z7123 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4988 u76 76),(R Z7836 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z5518 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),Z6494,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3652,(R Z7232 u82 82),Z3652,Z3652⟩⟩,⟨⟨Z1091,(R (R Z5134 u78 78) u112 112),Z1091,Z1091⟩,⟨Z2153,Z5735,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6698,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3885,Z7368,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z4380 u26 26) u90 90),(R (R Z7560 u44 44) u88 88),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1438,Z5310,Z1438,Z1438⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3226,Z6883,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4904 u76 76) u78 78),Z7734,(R u15 Z633 15)⟩,⟨Z1631,(R (R Z5413 u86 86) u112 112),Z1631,Z1631⟩,⟨(R u116 Z2686 116),(R Z6352 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3489,Z7152,Z3489,Z3489⟩⟩,⟨⟨Z940,(R Z5048 u76 76),Z940,Z940⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R Z5540 u26 26) u90 90),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z2884 u52 52),Z6548,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3735,(R (R Z7252 u44 44) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z5187 u78 78) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2176,Z5835,Z2176,Z2176⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z6759 u44 44) u82 82),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,⟨(R Z4130 u78 78),Z7427,(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R (R Z4418 u26 26) u90 90),(R Z7647 u44 44),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1482,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7057,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4933 u76 76) u112 112),(R Z7762 u44 44),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6398 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3545,(R Z7181 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z973,(R Z5071 u78 78),Z973,Z973⟩,⟨Z2038,(R (R Z5575 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3787,(R Z7279 u82 82),Z3787,Z3787⟩⟩,⟨⟨(R Z1208 u8 8),(R (R Z5208 u26 26) u90 90),(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨(R Z2214 u44 44),Z5960,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3113,(R Z6788 u44 44),Z3113,Z3113⟩,⟨(R Z4180 u78 78),Z7470,(R Z4180 u78 78),(R Z4180 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4262 u86 86),(R Z7515 u88 88),(R u65 Z27 65)⟩,⟨Z1366,Z5245,Z1366,Z1366⟩,⟨Z2300,Z6016,Z2300,Z2300⟩,⟨Z3175,Z6832,Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),Z4542,Z7677,(R Z483 u26 26)⟩,⟨Z1516,(R Z5366 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6260,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7108,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4965 u76 76),(R Z7810 u44 44),(R u79 Z755 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5500,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u102 Z2787 102),Z6460,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3616,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1070 u69 69) u86 86),(R Z5101 u78 78),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z2130,Z5635,Z2130,Z2130⟩,⟨Z2997,(R Z6656 u44 44),Z2997,Z2997⟩,⟨Z3860,Z7336,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4320,(R Z7539 u88 88),(R u65 Z117 65)⟩,⟨Z1401,Z5291,Z1401,Z1401⟩,⟨Z2355,Z6132,Z2355,Z2355⟩,⟨Z3210,(R Z6858 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R Z562 u76 76),Z4692,Z7710,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5399 u86 86) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6318,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3433,Z7131,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5008 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z5524 u26 26) u90 90),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u127 Z2847 127),(R Z6514 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R Z7237 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z1135,(R (R Z5144 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2163,(R Z5748 u112 112),Z2163,Z2163⟩,⟨(R u127 Z3045 127),Z6737,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R Z4058 u76 76) u86 86),Z7381,(R (R Z4058 u76 76) u86 86),(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4400 u26 26) u90 90),Z7584,Z300⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5314 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7041 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4910 u76 76) u78 78),Z7739,(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z5417 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2695 116),(R Z6362 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3496,Z7157,Z3496,Z3496⟩⟩,⟨⟨Z950,(R (R Z5053 u76 76) u112 112),Z950,Z950⟩,⟨Z2001,(R (R Z5561 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u116 Z2896 116),Z6556,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3758,(R Z7258 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z1186,(R Z5192 u78 78),Z1186,Z1186⟩,⟨Z2180,(R Z5849 u112 112),Z2180,Z2180⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6765 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,⟨(R Z4140 u78 78),Z7437,(R Z4140 u78 78),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨Z406,Z4452,Z7652,Z406⟩,⟨Z1492,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6208 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z7071,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4937 u76 76) u86 86),(R Z7771 u44 44),(R u15 Z732 15)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5443,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3555,(R (R Z7188 u82 82) u88 88),Z3555,Z3555⟩⟩,⟨⟨Z981,(R (R Z5075 u78 78) u86 86),Z981,Z981⟩,⟨(R u72 Z2066 72),(R (R Z5580 u26 26) u90 90),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u113 Z2952 113),Z6616,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3823,(R (R Z7285 u44 44) u82 82),Z3823,Z3823⟩⟩,⟨⟨(R Z1260 u26 26),Z5219,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,Z5970,Z2223,Z2223⟩,⟨Z3120,(R Z6796 u88 88),Z3120,Z3120⟩,⟨(R Z4192 u86 86),(R Z7481 u44 44),(R Z4192 u86 86),(R Z4192 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4272 u86 86),(R Z7520 u88 88),(R u1 Z37 1)⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨Z2339,Z6028,Z2339,Z2339⟩,⟨Z3189,Z6837,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4636 u112 112),Z7683,(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1530,(R Z5370 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R Z6276 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7112,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4972 u26 26) u76 76) u90 90),Z7821,(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5508,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u102 Z2796 102),Z6468,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,(R Z7215 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1077,(R (R (R Z5107 u26 26) u78 78) u90 90),Z1077,Z1077⟩,⟨Z2135,(R Z5659 u112 112),Z2135,Z2135⟩,⟨Z3008,Z6670,Z3008,Z3008⟩,⟨Z3866,Z7351,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4340,(R Z7550 u88 88),(R u65 Z128 65)⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨Z2364,Z6142,Z2364,Z2364⟩,⟨Z3216,(R Z6869 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R Z587 u44 44),Z4700,Z7717,(R Z587 u44 44)⟩,⟨Z1606,(R Z5403 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6330 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7138,Z3451,Z3451⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5032 u76 76) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R Z5530 u26 26) u90 90),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩,⟨Z3697,(R Z7241 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z1153,(R Z5167 u78 78),Z1153,Z1153⟩,⟨Z2168,Z5752,Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z6744,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4078 u76 76),(R Z7400 u88 88),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R (R (R Z4407 u26 26) u90 90) u112 112),Z7633,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1452,(R Z5320 u86 86),Z1452,Z1452⟩,⟨(R Z2475 u44 44),(R Z6184 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3238 63),(R Z7046 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z684,(R (R Z4919 u76 76) u78 78),Z7747,Z684⟩,⟨Z1659,(R (R Z5423 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6374 u88 88),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3503,(R Z7163 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z964,(R (R (R Z5059 u26 26) u78 78) u90 90),Z964,Z964⟩,⟨Z2024,(R (R Z5565 u26 26) u90 90),Z2024,Z2024⟩,⟨Z2912,Z6568,Z2912,Z2912⟩,⟨Z3762,(R (R Z7267 u44 44) u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1193,(R Z5197 u86 86),Z1193,Z1193⟩,⟨Z2184,(R Z5865 u112 112),Z2184,Z2184⟩,⟨(R u116 Z3105 116),(R Z6774 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4160 u78 78),Z7445,(R Z4160 u78 78),(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4470,Z7660,(R u65 Z434 65)⟩,⟨Z1496,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R Z6220 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7081,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4944 u76 76) u86 86),(R Z7782 u44 44),(R u79 Z743 79)⟩,⟨(R u36 Z1774 36),(R Z5460 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2757,Z6422,Z2757,Z2757⟩,⟨Z3572,(R Z7193 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z995 u52 52),(R (R Z5082 u78 78) u86 86),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2105,(R (R Z5584 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6630,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R Z7292 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z1280,(R (R Z5224 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2237,Z5980,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R Z6802 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4204,(R Z7501 u88 88),Z4204,Z4204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u112 112),(R Z7506 u88 88),(R u1 Z6 1)⟩,⟨Z1287,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1287,Z1287⟩,⟨(R (R Z2289 u100 100) u112 112),Z5996,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u112 112),(R Z7668 u44 44),(R u65 Z447 65)⟩,⟨Z1503,(R (R Z5348 u86 86) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R Z6240 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7087 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4950 u76 76) u86 86),Z7792,(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2775,Z6442,Z2775,Z2775⟩,⟨Z3591,(R Z7200 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5087 u78 78) u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,Z5602,Z2113,Z2113⟩,⟨Z2986,Z6640,Z2986,Z2986⟩,⟨Z3845,(R Z7309 u88 88),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u86 86),(R (R Z7526 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨Z3197,(R Z6843 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),(R Z4659 u112 112),(R Z7692 u44 44),(R u15 Z519 15)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5392 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6294 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R (R Z4978 u26 26) u76 76) u90 90),Z7829,(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1896 u38 38),(R (R Z5515 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6488,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7229 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z1085,(R (R (R Z5113 u26 26) u78 78) u90 90),Z1085,Z1085⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z6686 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3879,Z7360,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4372 u26 26) u90 90),(R Z7556 u88 88),(R u36 Z161 36)⟩,⟨Z1425,(R Z5307 u112 112),Z1425,Z1425⟩,⟨(R u102 Z2382 102),(R Z6152 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3223,(R Z6877 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z619 15),(R Z4716 u112 112),Z7728,(R u15 Z619 15)⟩,⟨Z1628,(R Z5409 u86 86),Z1628,Z1628⟩,⟨(R u116 Z2680 116),Z6346,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3465,Z7145,Z3465,Z3465⟩⟩,⟨⟨Z935,(R Z5044 u76 76),Z935,Z935⟩,⟨(R u102 (R u70 Z1966 70) 102),(R (R Z5537 u26 26) u90 90),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R Z2881 u52 52),Z6542,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3718,(R Z7247 u82 82),Z3718,Z3718⟩⟩,⟨⟨Z1174,(R Z5177 u78 78),Z1174,Z1174⟩,⟨Z2173,Z5831,Z2173,Z2173⟩,⟨Z3071,(R Z6752 u82 82),Z3071,Z3071⟩,⟨(R Z4124 u78 78),(R Z7407 u88 88),(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4412 u26 26) u90 90),Z7643,(R u79 Z346 79)⟩,⟨Z1479,(R Z5326 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6191 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4926 u76 76),Z7755,(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5429 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6388 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R (R Z7174 u82 82) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z970,(R Z5068 u78 78),Z970,Z970⟩,⟨Z2030,(R (R Z5570 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u49 Z2927 49),Z6586,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3771,(R Z7276 u82 82),Z3771,Z3771⟩⟩,⟨⟨Z1204,(R Z5205 u86 86),Z1204,Z1204⟩,⟨Z2189,(R Z5899 u88 88),Z2189,Z2189⟩,⟨Z3110,Z6782,Z3110,Z3110⟩,⟨(R (R Z4174 u78 78) u112 112),Z7459,(R (R Z4174 u78 78) u112 112),(R (R Z4174 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4256 u86 86),(R Z7511 u88 88),(R u1 Z18 1)⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6010 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3164 127),Z6829,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4534,(R Z7673 u44 44),Z459⟩,⟨Z1510,(R (R Z5359 u86 86) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R Z7091 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4955 u76 76),Z7801,(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),(R Z5495 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),Z6454,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,(R (R Z7205 u82 82) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z1046,(R Z5094 u78 78),Z1046,Z1046⟩,⟨Z2121,(R Z5628 u112 112),Z2121,Z2121⟩,⟨(R Z2991 u26 26),Z6650,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3854,(R Z7316 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4306 u86 86),(R Z7532 u88 88),(R u1 Z104 1)⟩,⟨Z1394,(R Z5288 u112 112),Z1394,Z1394⟩,⟨Z2351,Z6124,Z2351,Z2351⟩,⟨Z3203,Z6849,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R Z4680 u112 112),Z7703,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6306,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7126,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4989 u76 76),Z7839,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5519 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6502,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3654,(R (R Z7233 u44 44) u82 82),Z3654,Z3654⟩⟩,⟨⟨Z1094,(R Z5137 u78 78),Z1094,Z1094⟩,⟨Z2154,Z5744,Z2154,Z2154⟩,⟨(R u63 Z3035 63),Z6710,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3886,Z7370,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4390 u26 26) u90 90),(R Z7562 u88 88),(R u1 Z207 1)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5311,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,(R Z7037 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4905 u76 76) u78 78) u86 86),Z7735,(R u15 Z634 15)⟩,⟨Z1644,(R (R Z5414 u86 86) u112 112),Z1644,Z1644⟩,⟨(R u116 Z2688 116),(R Z6354 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3491,(R Z7153 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z941,(R Z5050 u76 76),Z941,Z941⟩,⟨(R u102 Z1971 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2885 u52 52),(R Z6550 u44 44),(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3739,(R Z7253 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z5189 u78 78) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨(R Z3094 u44 44),(R Z6760 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4132 u78 78),Z7432,(R Z4132 u78 78),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R (R Z4420 u26 26) u90 90),Z7648,(R u72 (R u70 Z392 70) 72)⟩,⟨Z1483,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1483,Z1483⟩,⟨(R u49 Z2515 49),(R Z6200 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7061,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4934 u76 76),Z7765,(R u15 Z727 15)⟩,⟨Z1712,(R Z5439 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6400 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R (R Z7183 u44 44) u82 82),Z3546,Z3546⟩⟩,⟨⟨Z975,(R Z5072 u78 78),Z975,Z975⟩,⟨(R u36 Z2047 36),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3810,(R Z7281 u82 82),Z3810,Z3810⟩⟩,⟨⟨Z1235,Z5211,Z1235,Z1235⟩,⟨Z2217,(R Z5962 u82 82),Z2217,Z2217⟩,⟨(R u116 Z3114 116),Z6791,(R u116 Z3114 116),(R u116 Z3114 116)⟩,⟨(R Z4186 u78 78),Z7472,(R Z4186 u78 78),(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4264 u86 86),(R Z7516 u88 88),(R u65 Z31 65)⟩,⟨Z1369,Z5246,Z1369,Z1369⟩,⟨Z2318,Z6022,Z2318,Z2318⟩,⟨Z3177,Z6833,Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),Z4624,(R Z7678 u44 44),(R Z484 u26 26)⟩,⟨Z1520,(R Z5367 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6270,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7109,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z7811 u44 44),(R u79 Z757 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5503 u112 112),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2790,Z6462,Z2790,Z2790⟩,⟨Z3617,(R (R Z7211 u82 82) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1072 u69 69) u86 86),(R (R (R Z5102 u26 26) u78 78) u90 90),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2131,(R Z5647 u112 112),Z2131,Z2131⟩,⟨Z3002,Z6658,Z3002,Z3002⟩,⟨Z3861,(R Z7338 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R Z7546 u88 88),(R u65 Z118 65)⟩,⟨Z1402,(R Z5294 u112 112),Z1402,Z1402⟩,⟨Z2358,Z6134,Z2358,Z2358⟩,⟨Z3212,(R Z6864 u44 44),Z3212,Z3212⟩⟩,⟨⟨Z568,(R Z4694 u112 112),(R Z7713 u44 44),Z568⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5400 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6320,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3434,(R Z7132 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R Z885 u26 26),(R Z5009 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z5525 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R Z6516 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7238 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z1136,(R Z5145 u78 78),Z1136,Z1136⟩,⟨Z2164,(R Z5749 u112 112),Z2164,Z2164⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R Z4060 u76 76) u86 86),Z7382,(R (R Z4060 u76 76) u86 86),(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z4404 u26 26) u90 90),(R Z7600 u44 44),(R u15 Z314 15)⟩,⟨(R Z1445 u76 76),(R Z5315 u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7042 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R Z4916 u76 76) u78 78),Z7740,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1654 u88 88),(R (R Z5418 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6364 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3498,(R Z7158 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z951,(R Z5054 u76 76),Z951,Z951⟩,⟨Z2002,(R (R (R Z5562 u26 26) u90 90) u112 112),Z2002,Z2002⟩,⟨(R u116 Z2897 116),Z6562,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3759,(R (R Z7260 u44 44) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z1187,(R Z5193 u86 86),Z1187,Z1187⟩,⟨Z2181,Z5856,Z2181,Z2181⟩,⟨(R u116 Z3099 116),Z6767,(R u116 Z3099 116),(R u116 Z3099 116)⟩,⟨(R Z4142 u78 78),(R Z7439 u44 44),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4456 u112 112),Z7653,(R u1 Z414 1)⟩,⟨Z1493,(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6212 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7075,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R Z7777 u44 44),(R u15 Z735 15)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,(R Z7190 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z982,(R (R Z5077 u78 78) u86 86),Z982,Z982⟩,⟨(R u102 (R u72 Z2072 72) 102),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨(R u113 Z2953 113),Z6624,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3826,(R (R Z7286 u44 44) u82 82),Z3826,Z3826⟩⟩,⟨⟨Z1273,Z5220,Z1273,Z1273⟩,⟨Z2224,(R Z5974 u88 88),Z2224,Z2224⟩,⟨Z3124,(R Z6797 u88 88),Z3124,Z3124⟩,⟨Z4196,(R Z7490 u88 88),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4282 u86 86),(R Z7521 u88 88),(R u1 Z38 1)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2340,(R Z6102 u82 82),Z2340,Z2340⟩,⟨Z3192,Z6838,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z4640,Z7684,(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5371 u86 86),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6278,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R Z7113 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z7823 u44 44),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5509 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z6472,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3632,(R Z7216 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z1078,(R (R (R Z5108 u26 26) u78 78) u90 90),Z1078,Z1078⟩,⟨Z2136,Z5662,Z2136,Z2136⟩,⟨Z3012,Z6672,Z3012,Z3012⟩,⟨Z3868,Z7354,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4354 u112 112),(R Z7551 u88 88),(R u65 Z129 65)⟩,⟨Z1412,(R Z5299 u112 112),Z1412,Z1412⟩,⟨Z2367,Z6144,Z2367,Z2367⟩,⟨Z3218,Z6870,Z3218,Z3218⟩⟩,⟨⟨(R Z588 u44 44),Z4706,Z7721,(R Z588 u44 44)⟩,⟨Z1617,(R (R Z5404 u86 86) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2634 113),(R Z6332 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩,⟨⟨(R Z889 u26 26),(R Z5033 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1961 102),(R (R Z5531 u26 26) u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2859,Z6536,Z2859,Z2859⟩,⟨Z3703,(R Z7242 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1154,(R (R Z5168 u78 78) u112 112),Z1154,Z1154⟩,⟨Z2169,Z5820,Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z4106 u76 76) u112 112),(R Z7401 u88 88),(R (R Z4106 u76 76) u112 112),(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R (R (R Z4408 u26 26) u90 90) u112 112),Z7636,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1464,(R Z5321 u86 86),Z1464,Z1464⟩,⟨(R Z2476 u44 44),(R Z6186 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3241 63),(R Z7047 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R (R Z4920 u76 76) u78 78),(R Z7749 u44 44),Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5424 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R Z6378 u88 88),Z2700,Z2700⟩,⟨Z3510,(R Z7165 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z965,(R Z5062 u78 78),Z965,Z965⟩,⟨Z2025,(R (R Z5566 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u49 Z2914 49),Z6574,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3763,(R Z7270 u82 82),Z3763,Z3763⟩⟩,⟨⟨Z1195,(R Z5200 u86 86),Z1195,Z1195⟩,⟨Z2185,Z5866,Z2185,Z2185⟩,⟨(R u116 Z3106 116),Z6775,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4164 u78 78),Z7446,(R Z4164 u78 78),(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4484,(R Z7662 u44 44),(R u65 Z437 65)⟩,⟨Z1497,(R Z5341 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z6226 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z7083 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4945 u76 76) u86 86),Z7786,(R u79 Z744 79)⟩,⟨Z1791,Z5461,Z1791,Z1791⟩,⟨Z2762,Z6426,Z2762,Z2762⟩,⟨Z3575,(R Z7195 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1004,(R (R Z5083 u78 78) u86 86),Z1004,Z1004⟩,⟨Z2107,(R (R Z5585 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2961,Z6632,Z2961,Z2961⟩,⟨Z3830,Z7296,Z3830,Z3830⟩⟩,⟨⟨(R Z1282 u90 90),(R (R Z5227 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z6804 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4210,(R Z7502 u88 88),Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4244,(R (R Z7507 u44 44) u88 88),(R u1 Z8 1)⟩,⟨Z1341,(R (R Z5232 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6000,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3154 127),Z6822,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4502,Z7669,(R u65 Z449 65)⟩,⟨Z1504,(R Z5349 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6242,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z7088 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4951 u76 76) u86 86),Z7796,(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5487,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2776 u38 38),Z6444,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3594,(R Z7201 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z1023,(R (R (R Z5088 u26 26) u78 78) u90 90),Z1023,Z1023⟩,⟨Z2115,(R Z5604 u112 112),Z2115,Z2115⟩,⟨(R Z2988 u26 26),Z6645,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3847,(R Z7311 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4298 u86 86) u112 112),(R Z7527 u88 88),Z88⟩,⟨Z1390,Z5267,Z1390,Z1390⟩,⟨Z2347,(R Z6114 u88 88),Z2347,Z2347⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),(R Z4660 u112 112),Z7695,(R u15 Z531 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R Z5393 u86 86) u112 112),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z6296 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7119,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4980 u76 76),Z7832,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R (R Z5516 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6490,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,(R Z7230 u82 82),Z3647,Z3647⟩⟩,⟨⟨Z1087,(R (R (R Z5114 u26 26) u78 78) u90 90),Z1087,Z1087⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨(R Z3017 u90 90),(R Z6688 u44 44),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z3880,Z7361,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4374 u26 26) u90 90),(R (R Z7557 u44 44) u88 88),(R Z162 u8 8)⟩,⟨Z1427,(R Z5308 u112 112),Z1427,Z1427⟩,⟨(R u102 Z2391 102),Z6164,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3224,Z6879,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),(R Z4718 u112 112),Z7732,(R u15 Z621 15)⟩,⟨Z1629,(R Z5411 u86 86),Z1629,Z1629⟩,⟨(R u116 Z2682 116),Z6348,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3467,(R Z7147 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z938,(R Z5046 u76 76),Z938,Z938⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R Z2882 u52 52),Z6543,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3719,(R Z7250 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z5183 u78 78) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2174,(R Z5833 u112 112),Z2174,Z2174⟩,⟨Z3075,(R Z6753 u82 82),Z3075,Z3075⟩,⟨(R (R Z4126 u78 78) u86 86),(R Z7409 u88 88),(R (R Z4126 u78 78) u86 86),(R (R Z4126 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z4414 u26 26) u90 90),Z7645,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1480,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7054 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4929 u76 76),Z7758,(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5430 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6394 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3539,(R Z7176 u82 82),Z3539,Z3539⟩⟩,⟨⟨Z971,(R (R Z5069 u78 78) u112 112),Z971,Z971⟩,⟨(R u36 Z2035 36),(R (R Z5571 u26 26) u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2930 49),Z6588,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3773,(R Z7277 u82 82),Z3773,Z3773⟩⟩,⟨⟨(R Z1205 u8 8),(R Z5206 u86 86),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R Z2211 u44 44),Z5915,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u116 Z3111 116),Z6783,(R u116 Z3111 116),(R u116 Z3111 116)⟩,⟨(R (R Z4176 u78 78) u112 112),Z7461,(R (R Z4176 u78 78) u112 112),(R (R Z4176 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7512 u88 88),(R u65 Z25 65)⟩,⟨Z1362,Z5239,Z1362,Z1362⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6012 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3165 127),Z6830,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,Z4536,Z7674,Z460⟩,⟨Z1514,(R Z5360 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6254,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7093 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4962 u76 76) u112 112),Z7807,(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),Z5498,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2781,Z6456,Z2781,Z2781⟩,⟨Z3614,(R (R Z7206 u82 82) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1048,(R (R Z5098 u78 78) u112 112),Z1048,Z1048⟩,⟨Z2122,Z5629,Z2122,Z2122⟩,⟨Z2992,Z6652,Z2992,Z2992⟩,⟨Z3858,Z7333,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4314 u26 26) u90 90),(R (R Z7534 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z1399,Z5289,Z1399,Z1399⟩,⟨Z2352,Z6126,Z2352,Z2352⟩,⟨Z3208,(R Z6851 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),Z4684,Z7705,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5397 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2619 u52 52),Z6310,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3420,Z7128,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4999 u76 76),(R Z7844 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u69 69),(R (R Z5520 u26 26) u90 90),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u127 Z2841 127),Z6510,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3656,(R Z7234 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z1129,(R Z5140 u78 78),Z1129,Z1129⟩,⟨Z2155,Z5746,Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6712,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R (R Z4050 u76 76) u78 78),(R Z7378 u44 44),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4392 u26 26) u90 90),(R Z7563 u88 88),(R u1 Z211 1)⟩,⟨(R Z1442 u90 90),Z5312,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,(R Z7038 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4906 u76 76) u78 78),(R Z7736 u44 44),(R u79 Z656 79)⟩,⟨Z1645,(R Z5415 u86 86),Z1645,Z1645⟩,⟨(R u116 Z2691 116),(R Z6358 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3493,Z7154,Z3493,Z3493⟩⟩,⟨⟨Z948,(R (R Z5051 u76 76) u112 112),Z948,Z948⟩,⟨Z1977,(R (R Z5559 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u116 Z2886 116),(R Z6552 u44 44),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3746,(R Z7255 u82 82),Z3746,Z3746⟩⟩,⟨⟨Z1183,(R Z5190 u78 78),Z1183,Z1183⟩,⟨Z2178,Z5846,Z2178,Z2178⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6762 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,⟨(R (R (R Z4134 u26 26) u78 78) u90 90),Z7434,(R (R (R Z4134 u26 26) u78 78) u90 90),(R (R (R Z4134 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),Z4426,Z7650,(R u72 (R u70 Z394 70) 72)⟩,⟨Z1490,(R (R (R Z5333 u26 26) u86 86) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z6204 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7063 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4935 u76 76),Z7768,(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),Z5440,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,(R Z7184 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z976,(R (R Z5073 u78 78) u86 86),Z976,Z976⟩,⟨(R u102 Z2059 102),(R (R Z5578 u26 26) u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2946 113),(R Z6610 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3813,(R Z7282 u82 82),Z3813,Z3813⟩⟩,⟨⟨(R Z1256 u26 26),Z5214,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2218,(R Z5964 u82 82),Z2218,Z2218⟩,⟨(R u116 Z3115 116),(R Z6794 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩,⟨(R Z4188 u78 78),Z7473,(R Z4188 u78 78),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4266 u86 86),(R (R Z7517 u44 44) u88 88),(R u65 Z32 65)⟩,⟨Z1370,(R Z5254 u112 112),Z1370,Z1370⟩,⟨Z2319,Z6024,Z2319,Z2319⟩,⟨Z3182,(R Z6834 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),Z4628,(R Z7680 u44 44),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R Z1522 u26 26),(R Z5368 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2548 49),Z6272,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7110,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z7818 u44 44),Z758⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5505 u112 112),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u102 Z2791 102),Z6464,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3618,(R (R Z7213 u82 82) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1074 u69 69) u86 86),(R (R (R Z5103 u26 26) u78 78) u90 90),(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨Z2133,Z5650,Z2133,Z2133⟩,⟨Z3003,Z6666,Z3003,Z3003⟩,⟨Z3863,Z7341,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4327,(R (R Z7547 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨Z2360,Z6136,Z2360,Z2360⟩,⟨Z3214,Z6867,Z3214,Z3214⟩⟩,⟨⟨Z577,(R Z4696 u112 112),Z7714,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5401 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6326,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3436,Z7133,Z3436,Z3436⟩⟩,⟨⟨(R Z886 u26 26),(R Z5010 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2850 127),Z6518,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,(R Z7239 u82 82),Z3683,Z3683⟩⟩,⟨⟨Z1141,(R Z5146 u78 78),Z1141,Z1141⟩,⟨Z2165,Z5750,Z2165,Z2165⟩,⟨(R u127 Z3050 127),Z6741,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4064 u76 76),(R Z7388 u44 44),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R (R Z4405 u26 26) u90 90) u112 112),Z7616,(R u15 Z318 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5316 u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6180 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7044 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z678,(R (R (R Z4917 u76 76) u78 78) u112 112),Z7741,Z678⟩,⟨(R Z1656 u88 88),(R (R Z5419 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6366 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3500,Z7159,Z3500,Z3500⟩⟩,⟨⟨Z960,(R Z5055 u76 76),Z960,Z960⟩,⟨Z2009,(R (R Z5563 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u116 Z2902 116),Z6564,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3760,(R Z7263 u82 82),Z3760,Z3760⟩⟩,⟨⟨Z1189,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1189,Z1189⟩,⟨Z2182,(R Z5859 u112 112),Z2182,Z2182⟩,⟨Z3100,Z6768,Z3100,Z3100⟩,⟨(R Z4146 u78 78),Z7440,(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4458,(R Z7655 u44 44),(R u1 Z415 1)⟩,⟨Z1494,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z7077 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4939 u76 76) u86 86),Z7780,(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),Z5457,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),Z6416,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R Z7191 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z984,(R (R Z5080 u78 78) u86 86),Z984,Z984⟩,⟨Z2083,(R (R (R Z5582 u26 26) u90 90) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6626,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3827,(R Z7288 u82 82),Z3827,Z3827⟩⟩,⟨⟨Z1274,Z5221,Z1274,Z1274⟩,⟨Z2230,(R Z5976 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R Z6799 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R (R Z4198 u26 26) u90 90),(R Z7494 u88 88),(R (R Z4198 u26 26) u90 90),(R (R Z4198 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4284 u86 86),(R Z7522 u88 88),(R u1 Z39 1)⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨Z2342,(R Z6104 u82 82),Z2342,Z2342⟩,⟨Z3194,Z6840,Z3194,Z3194⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),Z4648,Z7687,(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5372 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6288,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u127 Z3299 127),Z7114,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R Z7825 u44 44),(R u15 Z764 15)⟩,⟨Z1891,(R (R Z5510 u26 26) u90 90),Z1891,Z1891⟩,⟨Z2806,(R Z6474 u44 44),Z2806,Z2806⟩,⟨Z3635,(R (R Z7222 u44 44) u82 82),Z3635,Z3635⟩⟩,⟨⟨Z1080,(R (R (R Z5110 u26 26) u78 78) u90 90),Z1080,Z1080⟩,⟨Z2141,(R Z5728 u112 112),Z2141,Z2141⟩,⟨(R Z3013 u90 90),(R Z6674 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3873,Z7355,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4356 u112 112),(R (R Z7552 u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z1413,Z5302,Z1413,Z1413⟩,⟨(R Z2369 u38 38),Z6146,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3220,Z6873,Z3220,Z3220⟩⟩,⟨⟨(R Z590 u44 44),Z4708,(R Z7723 u44 44),(R Z590 u44 44)⟩,⟨Z1620,(R Z5406 u86 86),Z1620,Z1620⟩,⟨(R u113 Z2635 113),Z6334,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7140 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z917,(R Z5035 u76 76),Z917,Z917⟩,⟨(R u102 Z1962 102),(R (R Z5534 u26 26) u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2874,Z6538,Z2874,Z2874⟩,⟨Z3704,(R (R Z7243 u44 44) u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1167,(R Z5169 u78 78),Z1167,Z1167⟩,⟨Z2170,Z5827,Z2170,Z2170⟩,⟨(R u127 Z3061 127),(R Z6748 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4108 u76 76) u112 112),(R Z7402 u88 88),(R (R Z4108 u76 76) u112 112),(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z4409 u26 26) u90 90),Z7639,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1465,(R (R Z5323 u86 86) u112 112),Z1465,Z1465⟩,⟨(R Z2477 u44 44),(R Z6188 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4921 u76 76) u86 86),Z7752,(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5425 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6382 u44 44) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7166 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z966,(R Z5065 u78 78),Z966,Z966⟩,⟨Z2027,(R (R Z5567 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u49 Z2917 49),Z6578,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3764,(R Z7272 u82 82),Z3764,Z3764⟩⟩,⟨⟨Z1197,(R Z5201 u86 86),Z1197,Z1197⟩,⟨Z2186,Z5867,Z2186,Z2186⟩,⟨Z3107,Z6777,Z3107,Z3107⟩,⟨(R Z4168 u78 78),(R Z7448 u44 44),(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4488,Z7663,(R u65 Z440 65)⟩,⟨Z1499,(R Z5344 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7084 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4946 u76 76) u86 86),(R Z7787 u44 44),(R u79 Z745 79)⟩,⟨Z1809,Z5462,Z1809,Z1809⟩,⟨Z2768,Z6428,Z2768,Z2768⟩,⟨Z3579,(R Z7196 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u116 Z1005 116),(R (R (R Z5084 u78 78) u86 86) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2108,(R (R Z5586 u26 26) u90 90),Z2108,Z2108⟩,⟨Z2965,(R Z6634 u44 44),Z2965,Z2965⟩,⟨Z3831,Z7300,Z3831,Z3831⟩⟩,⟨⟨(R Z1283 u90 90),(R (R Z5228 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,Z5984,Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z6805 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4224,(R Z7503 u88 88),Z4224,Z4224⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31238 ok31238)
