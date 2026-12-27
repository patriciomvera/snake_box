import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 747687704002871332) (lf 57349)) (node (lf 88859811120682653817520134) (lf 102265520603188) (lf 9002956971651933814852) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 9298059825442386935848) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807456308923179341512744) (lf 1004418176765280294) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3260743) (lf 9003056033251550101540) (lf 11476770955)) (node (lf 1062944631225090188) (lf 963880284506996808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929206034056162730178) (lf 95662612316206) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449960527) (lf 1099000916571226162) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981046450943836164) (lf 3457393) (lf 115460666966066) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 102258474123280) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549287205854937160) (lf 7379562422871689527354) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16980549845) (lf 91268860657676) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312397) (lf 864780749122306076) (lf 9002893911361545863218) (lf 10537312397)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050869) (lf 7453232284685629177876) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597575) (lf 3309861) (lf 13959987236) (lf 1597575)) (node (lf 57728185999397) (lf 837769597188259894) (lf 114362766000202) (lf 57728185999397)) (node (lf 12249124504285601153092) (lf 9298239969427482083368) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638012073) (lf 1062972119015325738) (lf 15638012073) (lf 15638012073))) (node (node (lf 42334217707533) (lf 3457359) (lf 7231952430489609371686) (lf 42334217707533)) (node (lf 63225610018867) (lf 1135020366734786638) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133264076869) (lf 9298113871936450363438) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657395039200723052) (lf 1062972120760156228) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1237139) (lf 3416479) (lf 108864805060676) (lf 1237139)) (node (lf 67623924949035) (lf 109956263641104) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 927847081589702720) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577896681) (lf 127552744914956) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269911) (lf 92362466721827) (lf 8117513246216660074546) (lf 1269911)) (node (lf 1026930679425286276) (lf 774711498374479912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 1004396185324437524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 134150351650836) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1351813) (lf 3195187) (lf 7231952429390097743908) (lf 1351813)) (node (lf 32438613270539) (lf 102265520750650) (lf 1098993765584666706) (lf 32438613270539)) (node (lf 131405532717255) (lf 7822239236948668891180) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 14966997074) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3391835) (lf 1044926379995103270) (lf 5301739535)) (node (lf 31339638579221) (lf 1135039058432458864) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 109956263641140) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 1099000918181838922) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946378259) (lf 107213658325008) (lf 13960298570) (lf 1946378259)) (node (lf 12550774941) (lf 6420241642551826022428) (lf 12550774941) (lf 12550774941)) (node (lf 8389369941) (lf 9298122889031309770816) (lf 8389369941) (lf 8389369941)) (node (lf 8389615707) (lf 891789697939456012) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319069) (lf 1080971124227833896) (lf 8707755016679445807160) (lf 1319069)) (node (lf 118210990497927) (lf 9297942731852075089960) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 122605479329812) (lf 16443613413) (lf 16443613413)) (node (lf 1056893) (lf 882786896731209748) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 107215269232704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 954857684640301100) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057873069) (lf 891817741525762098) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570453523) (lf 3260771) (lf 7231952432688632627242) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 92364077334544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 981902372551442484) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944730714125) (lf 131952334995472) (lf 134154512400466) (lf 15944730714125)) (node (lf 516143) (lf 900805692213329948) (lf 516143) (lf 516143)) (node (lf 1135028616763703452) (lf 963886874261880908) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732019293) (lf 1044912086343942156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 55528894341157) (lf 95668450787374) (lf 9003074058645175894072) (lf 55528894341157)) (node (lf 128107132035271) (lf 837761894768394280) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1004413778584485924) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 945837291514511380) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3375389) (lf 6567806592340562624548) (lf 155655)) (node (lf 127005338443943) (lf 107215269134388) (lf 1098986069003272260) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 981877083783921704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145191) (lf 1099000915765919782) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3162443) (lf 101166210285606) (lf 11476885643)) (node (lf 96218744414351) (lf 113262784528460) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 7822257252446690033710) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194343) (lf 122609506648120) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645553156100) (lf 3391859) (lf 129754318340146) (lf 10182981059645553156100)) (node (lf 106115288719529) (lf 116553870114832) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398212635) (lf 8855301948771138011194) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 8117288054694580748428) (lf 85767007789084) (lf 9002902918560800620594) (lf 8117288054694580748428)) (node (lf 1728707) (lf 7822320292945868685340) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163)) (node (lf 139104664527069) (lf 93468420816916) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3309863) (lf 127554355527716) (lf 1335443)) (node (lf 101716168335525) (lf 927841589735833654) (lf 945866978328461386) (lf 101716168335525)) (node (lf 61028197556295) (lf 7822203208151649861676) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742795) (lf 12819300408) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3195219) (lf 8707691956389057855526) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 1080980466318344227) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 864793387331960884) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 122609506762822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 3383707) (lf 13154058308) (lf 14429642899)) (node (lf 12550824107) (lf 954876376337989648) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029675162) (lf 1080969471202000960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248985273) (lf 7231952416195958210572) (lf 17248985273) (lf 17248985273))) (node (node (lf 1237135) (lf 819747502097350696) (lf 1044932977064869938) (lf 1237135)) (node (lf 47834058006599) (lf 774711499985092648) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 936846588960456724) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8117396144929766834212) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 954870335869190202) (lf 1062970465587003480) (lf 90067113590792198824411146)) (node (lf 8191291231262545068174) (lf 8855274919476792344620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478765) (lf 14765514844) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222791) (lf 3277149) (lf 97867943788586) (lf 11745222791)) (node (lf 64324987412501) (lf 85765396856848) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1080973869248479284) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332435) (lf 129757339058284) (lf 8255332435) (lf 8255332435))) (node (node (lf 6107389979) (lf 100066497314832) (lf 129755928952906) (lf 6107389979)) (node (lf 16980123821) (lf 7379472334386467536924) (lf 16980123821) (lf 16980123821)) (node (lf 8389369885) (lf 927851479636213832) (lf 8389369885) (lf 8389369885)) (node (lf 16980599027) (lf 7748542315054057996300) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 819749701120606252) (lf 945857082723811384) (lf 303139)) (node (lf 8486430125394151096454) (lf 900812289283096616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1062954525352886292) (lf 16443547813) (lf 16443547813)) (node (lf 1056833) (lf 891794095985967124) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1646727) (lf 3473729) (lf 8117477209723059650596) (lf 1646727)) (node (lf 24741897609229) (lf 963875884313002048) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618214931) (lf 1135001672419475500) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104396091565) (lf 114362028539954) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 3211625) (lf 8707746001783609655338) (lf 14161191059)) (node (lf 135802102669479) (lf 981877083783626768) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788950) (lf 7084387493895012302902) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329415221) (lf 7231790286609372577804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164982626875817996) (lf 756694358065217564) (lf 16375513176) (lf 10478164982626875817996)) (node (lf 1564847) (lf 1080949679992504348) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 981902372551442508) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 8707908114877520871436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 936859786321412164) (lf 88255274414894044026257412)) (node (lf 14027399365) (lf 864783492532666408) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 122606553071652) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 9002956945263654748180) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 936842191987621924) (lf 1106053)) (node (lf 8486322024707362447522) (lf 116561319460916) (lf 8707908145663846449220) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 9298086847040151207976) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 1004400584847409194) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3293515) (lf 115459861659686) (lf 1155085)) (node (lf 855780147877691534) (lf 119857706909772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 8043645202929371578414) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 1099000916973879352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 3309941) (lf 111063023042616) (lf 10537312389)) (node (lf 12416639145) (lf 138546787024912) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388745191374874) (lf 1135009369000869946) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023655) (lf 97865930522636) (lf 2023655) (lf 2023655))) (node (node (lf 221199) (lf 963877533110681628) (lf 9002920932959310135346) (lf 221199)) (node (lf 97926090784102505085681668) (lf 981870486714155036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 108861583835156) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 7305712384087305895972) (lf 1409392645)) (node (lf 15637749927) (lf 963877534855512118) (lf 1098989367538155594) (lf 15637749927)) (node (lf 1504262753983479822) (lf 94563100688428) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846266603) (lf 13289119814) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567463469188) (lf 3391829) (lf 8560172046994641551398) (lf 94567463469188)) (node (lf 133603213631667) (lf 1135023667417153620) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 900825483422728244) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419347153) (lf 1062972120894373958) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416376981) (lf 3539327) (lf 134153572876356) (lf 12416376981)) (node (lf 16845856939) (lf 6420223628153316507676) (lf 16845856939) (lf 16845856939)) (node (lf 6241869909) (lf 8855365002464456196160) (lf 6241869909) (lf 6241869909)) (node (lf 1153056760913526968) (lf 7453367388276404027404) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1826959) (lf 92369916100648) (lf 9003056040948131495986) (lf 1826959)) (node (lf 47834057990151) (lf 8043555127638289121320) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 1004411578487455764) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3506487) (lf 7748515306650433257508) (lf 1105927)) (node (lf 96218878664843) (lf 1080966176089964602) (lf 9003056064037875679324) (lf 96218878664843)) (node (lf 132505178595529) (lf 8043645201829859950636) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722466349) (lf 15571083368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1224996691971784716) (lf 3440993) (lf 111062083518506) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 954848888546885648) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 131948912148532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 1044950575089516626) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698127515) (lf 109964249595920) (lf 14765654108) (lf 14698127515)) (node (lf 138551351525548) (lf 7895981168451274506268) (lf 138551351525548) (lf 138551351525548)) (node (lf 139103053766869) (lf 1080973869248512072) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 114358605250572) (lf 16846315739) (lf 16846315739))) (node (node (lf 1351843) (lf 94568939356204) (lf 9002956965054864048184) (lf 1351843)) (node (lf 48933166964805) (lf 981877083783725096) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1004393987374891044) (lf 7449944167) (lf 7449944167)) (node (lf 2105585) (lf 936859783100186644) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1646761) (lf 3178821) (lf 8117513238520078680100) (lf 1646761)) (node (lf 11611234469) (lf 1080969474624847936) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020455122562727954) (lf 9298113870836938735660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1080994218402152620) (lf 105015306551346) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161240211) (lf 3195245) (lf 1062942977796276266) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 819749693805658128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 7822284278442500816950) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936101522781798484) (lf 6789140486433576091660) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361557) (lf 878297595318222876) (lf 129757942218856) (lf 10537361557)) (node (lf 1441222253865320480) (lf 7822239228152575868956) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 193522637176864) (lf 8855392031758801862734) (lf 193522637176864) (lf 193522637176864)) (node (lf 14020102025498824900700) (lf 7231862348601457147924) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1026913085091496068) (lf 954858789453594670) (lf 8707773037675025088580) (lf 1026913085091496068)) (node (lf 1663051) (lf 8043645199630836695080) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004396186532397094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 1098959680724205588) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 101166076067876) (lf 1597573)) (node (lf 1384489) (lf 131952334995508) (lf 8707773038774536716358) (lf 1384489)) (node (lf 59929625468997) (lf 8855401018067335692328) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241481) (lf 1004418177033715754) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559941) (lf 3457357) (lf 129753513033766) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 138551552344140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 954858784151928878) (lf 51132995624981) (lf 51132995624981)) (node (lf 8855513644349823500462) (lf 122609506746436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 3187075) (lf 120958627840056) (lf 954848892909928580)) (node (lf 1581241) (lf 954868679756480528) (lf 1581241) (lf 1581241)) (node (lf 121510733439131) (lf 7822320312737077985344) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 13959790604) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319063) (lf 1134996726765027356) (lf 1044949474705473586) (lf 1319063)) (node (lf 125908377215173) (lf 8855392004271011168284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1099000914021089292) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 9932832788) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 801730899531415588) (lf 4630683653)) (node (lf 15637881001) (lf 1135007172595253302) (lf 1044956073788506204) (lf 15637881001)) (node (lf 114912858300559) (lf 1080958476085526572) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 1703999) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3473751) (lf 909818390100131878) (lf 1171471)) (node (lf 1089971177395601554) (lf 1135024766928781398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 963875879145439284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837136) (lf 122609103208522) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1515669) (lf 107215269134371) (lf 120959567364166) (lf 1515669)) (node (lf 9224227823600260169882) (lf 7822176177757792567324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 8855392024062220468288) (lf 51133398294557) (lf 51133398294557)) (node (lf 140753864818872) (lf 8117450174931155845132) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 270365) (lf 954870334661230632) (lf 8117450199120411656248) (lf 270365)) (node (lf 98531217821732469624815622) (lf 7084333443002902364200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 122609506353172) (lf 15906709733) (lf 15906709733)) (node (lf 1827007) (lf 8560117993903508357140) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1368199) (lf 3391803) (lf 8707745998485074772004) (lf 1368199)) (node (lf 102816082649227) (lf 900827140743299136) (lf 102816082649227) (lf 102816082649227)) (node (lf 16107839694) (lf 7822320301741961707564) (lf 16107839694) (lf 16107839694)) (node (lf 110016824881924623630630988) (lf 16376389748) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149535729000460) (lf 3539297) (lf 127554758180906) (lf 149535729000460)) (node (lf 30239992635415) (lf 819747494782369808) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 963886874261880884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 129757338239064) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111115) (lf 116559171977232) (lf 14093582418) (lf 14698111115)) (node (lf 138551351410844) (lf 7084333436405832597532) (lf 138551351410844) (lf 138551351410844)) (node (lf 138553297944788) (lf 8855392028460266979400) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846119099) (lf 8117513225325939146764) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 963864889196724268) (lf 8560280143281303289912) (lf 1351717)) (node (lf 1477229061188665412) (lf 7379517376979811090472) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449927751) (lf 1004400584444756004) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 8707773011286746021908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033271307) (lf 3293509) (lf 1098968476817227812) (lf 5033271307)) (node (lf 11611185293) (lf 109962102145096) (lf 11611185293) (lf 11611185293)) (node (lf 133605361361107) (lf 9298140892434703007788) (lf 133605361361107) (lf 133605361361107)) (node (lf 1957999) (lf 1044940128856637490) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 3342701) (lf 101167015591986) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 94563100622864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 954863182198439990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101521842143284) (lf 936838891842076684) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88521223348365) (lf 878301993364799516) (lf 828760193877082162) (lf 88521223348365)) (node (lf 1597507) (lf 864776895462899740) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 16980599021) (lf 738671708655091732) (lf 16980599021) (lf 16980599021))) (node (node (lf 30239321546759) (lf 981880387217866798) (lf 1098992671441977412) (lf 30239321546759)) (node (lf 99740291179273090748661770) (lf 7600959370658021179432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 1004403883113906214) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457297) (lf 9003074038853966594068) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8707610890496253411364) (lf 90117)) (node (lf 88859811120685952352403462) (lf 105557411659811) (lf 990899676335767620) (lf 88859811120685952352403462)) (node (lf 1053962173398212802) (lf 927833887450169384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282128667113555558440) (lf 122606687289382) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3293511) (lf 9003074047650059616292) (lf 13624254603)) (node (lf 1433647) (lf 1080973872671359048) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 954858784151732270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449927727) (lf 1004411580903374904) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645553156114) (lf 3482023) (lf 11946098738) (lf 10182981059645553156114)) (node (lf 35737953542185) (lf 105557411659792) (lf 35737953542185) (lf 35737953542185)) (node (lf 1794139) (lf 864793388137316410) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 93467883945996) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572181645) (lf 878307490923020316) (lf 936857586090164274) (lf 121506572181645)) (node (lf 1614019) (lf 8855301932278463594524) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 14966423564) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 7748380189865518874644) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3326245) (lf 115459727441956) (lf 1204363)) (node (lf 1333096278779019300) (lf 864791194952532022) (lf 990906280787542090) (lf 1333096278779019300)) (node (lf 12249124504285601153036) (lf 783720896652492844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8855486620552901755048) (lf 1099000916034355242) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217805837) (lf 3490127) (lf 7453313359374526644262) (lf 42334217805837)) (node (lf 32439150206995) (lf 1135020368882270286) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672078421) (lf 864791188308672564) (lf 64327672078421) (lf 64327672078421)) (node (lf 1657395039200723048) (lf 1098986074036666436) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237127) (lf 3506557) (lf 111063828348996) (lf 1237127)) (node (lf 11585104751532957909034) (lf 954873077803057168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138003407790235) (lf 954868679756578880) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577896633) (lf 129751768203276) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269903) (lf 92369915904040) (lf 8560235103986494619698) (lf 1269903)) (node (lf 8412670170696942895236) (lf 6715389554328785485864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 12819005460) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1613957) (lf 3309875) (lf 7453313358275015016484) (lf 1613957)) (node (lf 58827831877675) (lf 107214866579514) (lf 9003002015344788996178) (lf 58827831877675)) (node (lf 113813078204559) (lf 8855256905078282829868) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 720959) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3473755) (lf 8707854085975643488294) (lf 5301985295)) (node (lf 64325255864371) (lf 1135039060579942512) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 954873077803057204) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255348851) (lf 122609641062482) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959660571) (lf 94568939094032) (lf 13556711498) (lf 3959660571)) (node (lf 16980074669) (lf 774704901304713244) (lf 16980074669) (lf 16980074669)) (node (lf 6241820701) (lf 8855419045659984740416) (lf 6241820701) (lf 6241820701)) (node (lf 8389615675) (lf 8117459182130410602508) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329821) (lf 1134999476013858856) (lf 909828285704781880) (lf 12953329821)) (node (lf 118211393151111) (lf 819747494782468136) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 990896931314827284) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 8117450179329202356244) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 927847087293972544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 963864884029259820) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104127639725) (lf 1004411580500721714) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 3309923) (lf 7453313361573549899818) (lf 10134659219)) (node (lf 101717107957927) (lf 927833887449874448) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1080981565829988404) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143888187405) (lf 131954482479120) (lf 14764703832) (lf 18143888187405)) (node (lf 1581247) (lf 85767007666204) (lf 1581247) (lf 1581247)) (node (lf 138553297895580) (lf 981901273039798348) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889558109) (lf 1062926485121859596) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88255274414894044227608610) (lf 819750800632234030) (lf 7453376426261984362564) (lf 88255274414894044227608610)) (node (lf 14027399367) (lf 7822257249148155150376) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 114362028425252) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 6789167521225479897124) (lf 155659)) (node (lf 100617059360903) (lf 10939367476) (lf 8560280149878373056580) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1080956277062467624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 12819185706) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 3195211) (lf 107763280150566) (lf 13624369291)) (node (lf 131403384971431) (lf 116553870311459) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 7379562416274619760686) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 1004418177973239864) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3178869) (lf 134152364916786) (lf 10537312403)) (node (lf 12953526455) (lf 117653515960336) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 9298023806540972556346) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 936842190377009164) (lf 7986798647) (lf 7986798647))) (node (node (lf 270363) (lf 107212853313564) (lf 936859785113452594) (lf 270363)) (node (lf 1613893) (lf 927827290380402716) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131)) (node (lf 16980549869) (lf 97866467393556) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597587) (lf 3424553) (lf 129753378816036) (lf 1597587)) (node (lf 11342766245) (lf 954863187500105782) (lf 8707809069770579001418) (lf 11342766245)) (node (lf 43435743043599) (lf 819749693805723692) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742763) (lf 14966784056) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293049477) (lf 3227987) (lf 7305793449980110340134) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 1080980469741125716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 102259682132020) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642887) (lf 3408255) (lf 120959433146436) (lf 14429642887)) (node (lf 12550824091) (lf 981901273039798288) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956933029609626) (lf 1135012667535753280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443580601) (lf 7453313345080875483148) (lf 16443580601) (lf 16443580601))) (node (node (lf 1564823) (lf 878301994170105896) (lf 1098976173398622258) (lf 1564823)) (node (lf 43435608825863) (lf 7600833269868454576168) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047258149) (lf 860288693830090772) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 7748434233061047418900) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 8707691955289546227748) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 963872585778118714) (lf 1098999263142838360) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 864785691555921964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 14967079004) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3318163) (lf 101166478721066) (lf 13892706439)) (node (lf 31339638464533) (lf 864776894657298448) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 113254932774964) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255332403) (lf 134155385569396) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537361555) (lf 102265520603152) (lf 134153975529546) (lf 10537361555)) (node (lf 16980123805) (lf 774704902915325980) (lf 16980123805) (lf 16980123805)) (node (lf 68725718556701) (lf 954873077803089992) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 909804096448970764) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 837764099630121004) (lf 8117513249515194957880) (lf 319523)) (node (lf 8486466154191170060422) (lf 92364077432872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1062972117538930708) (lf 15369543845) (lf 15369543845)) (node (lf 2105597) (lf 8117459186528457113620) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13490266247) (lf 3506497) (lf 1044949473765949476) (lf 13490266247)) (node (lf 59926403964965) (lf 963877535526600768) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 8855364991469339918380) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104127590573) (lf 122609506598962) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3260777) (lf 8707755008982864412714) (lf 12013723795)) (node (lf 100617327796375) (lf 1080956277062172688) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713690646) (lf 7822257256844736544822) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329300565) (lf 666609716570521612) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164980977407000588) (lf 878294296783290396) (lf 127558113624156) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1134992876326256668) (lf 1581121) (lf 1581121)) (node (lf 193522637176920) (lf 1135024762163740748) (lf 193522637176920) (lf 193522637176920)) (node (lf 14020102025499227619436) (lf 9003056020057410568204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 774711505958748292) (lf 900827139535339566) (lf 7748542345840383574084) (lf 774711505958748292)) (node (lf 15638012101) (lf 7600923341861002149928) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 1004423674189283364) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 990873288056700948) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 765702102512386084) (lf 1138821)) (node (lf 8486285992611741450374) (lf 117660831105076) (lf 9003056050843736145988) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 7896161319033439420456) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175145189) (lf 1004410480452206634) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559947) (lf 3342667) (lf 11140792358) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 119859854393420) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 9298023799943902789678) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 3342709) (lf 13960151096) (lf 14295474325)) (node (lf 1515703) (lf 864791188308672528) (lf 1515703) (lf 1515703)) (node (lf 12765696388745191309338) (lf 8043735281518988918842) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023639) (lf 101164465455116) (lf 2023639) (lf 2023639))) (node (node (lf 188431) (lf 981874339434151964) (lf 945870282903142450) (lf 188431)) (node (lf 97926681079912863791333380) (lf 1080949679992700956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 105012756414476) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 111060607123476) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 7453286336677250744356) (lf 2483134469)) (node (lf 12416524453) (lf 981884785264377910) (lf 8707854105766852788298) (lf 12416524453)) (node (lf 1504262753983447054) (lf 927836086473228332) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 15906726091) (lf 14966898758) (lf 15906726091) (lf 15906726091))) (node (node (lf 94568470126730) (lf 3424597) (lf 9002893904764476096550) (lf 94568470126730)) (node (lf 133603213598867) (lf 981902379597906006) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 105558217064500) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 1099000917913403462) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1515671) (lf 10939293712) (lf 13960265798) (lf 1515671)) (node (lf 16845856923) (lf 7084306414808068325404) (lf 16845856923) (lf 16845856923)) (node (lf 6241869901) (lf 9298086860234290741312) (lf 6241869901) (lf 6241869901)) (node (lf 140753999134904) (lf 936856484028383244) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8191210140627507527822) (lf 107213658619944) (lf 7453367412465659838520) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 8855211866882985787432) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564549) (lf 909832138022010900) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 9002812830075578630164) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 882795692824231972) (lf 4765048839)) (node (lf 129204361732267) (lf 1135009371618508858) (lf 9003074085033454960744) (lf 129204361732267)) (node (lf 131955422773448) (lf 8855301941074556616748) (lf 131955422773448) (lf 131955422773448)) (node (lf 68726792429645) (lf 15839256684) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 149534722342924) (lf 3473761) (lf 13960036394) (lf 149534722342924)) (node (lf 11363716797751741530132) (lf 774711497837576208) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269653364884) (lf 138546787221556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332147) (lf 1062972121699680338) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 10939367440) (lf 15570960488) (lf 12550627475)) (node (lf 138551351525532) (lf 8043555121041219354652) (lf 138551351525532) (lf 138551351525532)) (node (lf 121510733455517) (lf 1135017065582264392) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 990906276626792460) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368227) (lf 107213927055404) (lf 990893079266000952) (lf 1368227)) (node (lf 57729259987013) (lf 1080956277062271016) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1004396186398179364) (lf 7986815079) (lf 7986815079)) (node (lf 2105537) (lf 7748542319452104507412) (lf 2105537) (lf 2105537)))) (node (node (node (lf 109962438164612) (lf 3195205) (lf 990882084149723172) (lf 109962438164612)) (node (lf 11611234445) (lf 1080971125838446656) (lf 11611234445) (lf 11611234445)) (node (lf 120410953392339) (lf 8855401020266358947884) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399415980) (lf 122607492595762) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161436819) (lf 3244397) (lf 1098971775352111146) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 837764092583575568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 8043645207327418089526) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936101522781667380) (lf 7231862344203410636812) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10537361549) (lf 89620667072540) (lf 134155988795496) (lf 10537361549)) (node (lf 11806492703664705568800) (lf 7084387479601361141788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 193522637144096) (lf 8855419056655101018196) (lf 193522637144096) (lf 193522637144096)) (node (lf 139105067245805) (lf 7305649324896429572116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026915284114751620) (lf 954858784151855150) (lf 114362363347012) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8855301938875533361192) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 12819152934) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8560280123490093989908) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 107763145932836) (lf 1138823)) (node (lf 31338833174565) (lf 131948912074804) (lf 945864779305205830) (lf 31338833174565)) (node (lf 51132458639373) (lf 9298122875837170237480) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241449) (lf 122606955724842) (lf 15638241449) (lf 15638241449))) (node (node (lf 42332338626565) (lf 3359055) (lf 134151559610406) (lf 42332338626565)) (node (lf 1466419) (lf 954876383787122766) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 7822347324439237607470) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3219847) (lf 127555697705016) (lf 1237015)) (node (lf 1515689) (lf 981890277923356688) (lf 1515689) (lf 1515689)) (node (lf 138003542139083) (lf 7896107289032050409536) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 115458116829196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319055) (lf 1135014318951071772) (lf 1062963873214988338) (lf 1319055)) (node (lf 125908377182341) (lf 8043744272225569259548) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 1004392886789505044) (lf 1990851) (lf 1990851)) (node (lf 14093889000144529899582) (lf 120956211920916) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 8117369123332002562084) (lf 4630814725)) (node (lf 1044936279962468516) (lf 1135014320695902262) (lf 990907372917162066) (lf 1044936279962468516)) (node (lf 131405666967751) (lf 7084369473998944649260) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 1704127) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3211609) (lf 945847187119161382) (lf 1140973579)) (node (lf 1089973376418857106) (lf 1080983768276009050) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 981890277923356724) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731804368) (lf 1004423676739420234) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1515681) (lf 105564055560256) (lf 127556637229126) (lf 1515681)) (node (lf 12953542829) (lf 8043537106642709839900) (lf 12953542829) (lf 12953542829)) (node (lf 68725718605901) (lf 9298113881832055013440) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 8560172032700990390284) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 963877533915988008) (lf 8707746009480191049784) (lf 4362346513)) (node (lf 118211393167559) (lf 783718699239850024) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 945860935041040404) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 7453367392674450538516) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1630343) (lf 3440955) (lf 9002893903664964468772) (lf 1630343)) (node (lf 129205167022219) (lf 105558217064483) (lf 129205167022219) (lf 129205167022219)) (node (lf 131955422773448) (lf 8855337969871575646252) (lf 131955422773448) (lf 131955422773448)) (node (lf 110016382146554406048989228) (lf 860288695843356722) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 3162467) (lf 129753781469226) (lf 1204243)) (node (lf 65424633258023) (lf 837761893560287248) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 981901273039798324) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 134155384815704) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373275) (lf 116561319460880) (lf 120960372670546) (lf 14698373275)) (node (lf 532543) (lf 783712102170083356) (lf 532543) (lf 532543)) (node (lf 121510666338460) (lf 9298113886230101524552) (lf 121510666338460) (lf 121510666338460)) (node (lf 9298289549712696230074) (lf 8560235083095773691916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29140078370853) (lf 981879287706239020) (lf 8707854095871248138296) (lf 29140078370853)) (node (lf 1477237858288345156) (lf 7822239234749645635624) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7986798663) (lf 1004403882979688484) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 114359142121492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033517067) (lf 3342661) (lf 8560280132286187012132) (lf 5033517067)) (node (lf 15906218149) (lf 927851487487967304) (lf 15906218149) (lf 15906218149)) (node (lf 120410819158163) (lf 9298239971626505338924) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211051) (lf 1062954527366152242) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004465157) (lf 3285391) (lf 107764085456946) (lf 29139004465157)) (node (lf 1515577) (lf 963864884028997648) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 981884780365316150) (lf 5973401685) (lf 5973401685)) (node (lf 16980549875) (lf 738667310608580620) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805813397) (lf 837759151358033948) (lf 8117396152626348228658) (lf 10805813397)) (node (lf 565315) (lf 7600923335263932383260) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1004392886252634124) (lf 942183) (lf 942183)) (node (lf 16980599005) (lf 8560027921910960783380) (lf 16980599005) (lf 16980599005))) (node (node (lf 56628540153895) (lf 1080959579020197934) (lf 945863679793578052) (lf 56628540153895)) (node (lf 99740291233316286277107722) (lf 7822320299542938452008) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129453998121) (lf 1004410480183771174) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 9002758795676143108132) (lf 155653)) (node (lf 100617059377319) (lf 105564055535668) (lf 1044942872669519940) (lf 100617059377319)) (node (lf 981897982089117834) (lf 954855485617045544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960348811304) (lf 1004423674323501094) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476787339) (lf 3342663) (lf 93469628776486) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1135017070347386952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 1135002771930906670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449731119) (lf 1004413779926663224) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645083369476) (lf 3506545) (lf 120958225186866) (lf 10182981059645083369476)) (node (lf 1405154423445291048) (lf 109955995041808) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 51133398278219) (lf 7822284280641524072506) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664461525) (lf 6789167508031340363788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345237) (lf 900827138327379996) (lf 7748524321546269409330) (lf 14832345237)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 860285394758287372) (lf 1925349) (lf 1925349)) (node (lf 17249050861) (lf 8560036929110215540756) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1335435) (lf 3162407) (lf 11006574628) (lf 1335435)) (node (lf 1333122668064743462) (lf 864791188510081078) (lf 1044949476316086346) (lf 1333122668064743462)) (node (lf 12249124504285601103884) (lf 6862972516317008347180) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1925227) (lf 12819251250) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3539279) (lf 7748461264554416341030) (lf 81000834017446539126980612)) (node (lf 63225878454323) (lf 963886881576763476) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133264076821) (lf 954863182198259764) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657395039200706664) (lf 1099000917779185732) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1499287) (lf 3539325) (lf 13960249412) (lf 1499287)) (node (lf 11585104751532957909018) (lf 116553870311440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675210) (lf 963875879145537600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577798329) (lf 134149814779916) (lf 16577798329) (lf 16577798329))) (node (node (lf 1564827) (lf 92363473453096) (lf 9002956961756329164850) (lf 1564827)) (node (lf 1026937276495052932) (lf 6862963506918730334248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 7305712375291212873748) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 936849888569131044) (lf 10000375941)) (node (lf 32438747488267) (lf 927843788759089210) (lf 9003056058540317540434) (lf 32438747488267)) (node (lf 131405532717199) (lf 7084387488397454164012) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930667) (lf 1564760) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3490139) (lf 8707908129171172032550) (lf 11745222795)) (node (lf 29140480991253) (lf 756690501989793808) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 963880277192015924) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 14966980696) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107144219) (lf 95668450738192) (lf 120959835799626) (lf 6107144219)) (node (lf 16980074653) (lf 6715389547731715719196) (lf 16980074653) (lf 16980074653)) (node (lf 8389369933) (lf 9298140903429819285568) (lf 8389369933) (lf 8389369933)) (node (lf 8255266907) (lf 8707754992490189996044) (lf 8255266907) (lf 8255266907))) (node (node (lf 1581217) (lf 1135014319756378152) (lf 8707773031077955321912) (lf 1581217)) (node (lf 8486466157489772093634) (lf 837761893560385576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676901) (lf 1004423673115541524) (lf 15906676901) (lf 15906676901)) (node (lf 1056881) (lf 8707745989688981749780) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 9002902910864219226148) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 927848738507571264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 981879282807177260) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104396091621) (lf 909832140035276850) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3342691) (lf 828755795830571050) (lf 10403094675)) (node (lf 135802102669491) (lf 954855485616750608) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 1135026961187029044) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 138549404860432) (lf 15570108504) (lf 51129237020685)) (node (lf 1564859) (lf 954848888547082268) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1080980466318344268) (lf 1827035) (lf 1827035)) (node (lf 70926889492573) (lf 8560280119092047478796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274378863047984037892) (lf 837765199141748782) (lf 891820484265033796) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 8855274917277769089064) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 122609506484260) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 8560235087493820203028) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 7231889378995314442276) (lf 286739)) (node (lf 127005875364007) (lf 13086851124) (lf 8707854102468317904964) (lf 127005875364007)) (node (lf 51132458688581) (lf 1134999473396219944) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 14966669354) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3244363) (lf 108862791794726) (lf 13624500363)) (node (lf 131403384971407) (lf 116559171977292) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 864786791067549742) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194287) (lf 122607895248952) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 3195253) (lf 107764488110136) (lf 14295408787)) (node (lf 12953526455) (lf 119852807651344) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191374922) (lf 900822185156345914) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7986667575) (lf 765688908372852748) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 927831143905607708) (lf 7748542335944778924082) (lf 270351)) (node (lf 46734412161093) (lf 954848888547278876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 16980549853) (lf 101165002326036) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 134151425392676) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 954870335600754742) (lf 990902974870650954) (lf 12416524455)) (node (lf 1504262753983479878) (lf 864785690750517292) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7181262891) (lf 13154902084) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 3277139) (lf 7748515307749944885286) (lf 774704907278172292)) (node (lf 92487031319406406267060242) (lf 1080980466318344259) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045637) (lf 954865381221548084) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347177) (lf 122608834773062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429905047) (lf 3473791) (lf 127556503011396) (lf 14429905047)) (node (lf 16845856947) (lf 1080980466318344208) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956382669815962) (lf 7822347334334842257472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248886969) (lf 8707691942095406694412) (lf 17248886969) (lf 17248886969))) (node (node (lf 1826967) (lf 837761900606865448) (lf 8560280139982768406578) (lf 1826967)) (node (lf 56630687899719) (lf 7822194198753371848744) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 1004410478975811604) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 801722103438393364) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 963877535123947578) (lf 1062977062656868440) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 7822284272944942678060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 15570108479) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892968591) (lf 3375457) (lf 107763548586026) (lf 13892968591)) (node (lf 64325255864357) (lf 900805692213133328) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 116553870311476) (lf 134704470204565) (lf 134704470204565)) (node (lf 7718199347) (lf 122609640079442) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361547) (lf 105564055535632) (lf 14094565458) (lf 10537361547)) (node (lf 16979959965) (lf 7600833263271384809500) (lf 16979959965) (lf 16979959965)) (node (lf 68725718491165) (lf 963880277192048712) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 8117477196528920117260) (lf 16980599003) (lf 16980599003))) (node (node (lf 352291) (lf 864785697394393132) (lf 8560235107285029503032) (lf 352291)) (node (lf 8486466157489704943750) (lf 954855485616848936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 1098983322371915796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050865) (lf 8560181044298291658772) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1384581) (lf 3522881) (lf 1098992669294493732) (lf 1384581)) (node (lf 59926403964941) (lf 981890282822516800) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 8043735273822407524396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399416036) (lf 945860937054306354) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161207443) (lf 3309929) (lf 909820589123387434) (lf 14161207443)) (node (lf 135801968418983) (lf 1134999473395925008) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 7379562420672666271798) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300533) (lf 8559955859918876213260) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164982626875768844) (lf 774708756574732316) (lf 129757136912476) (lf 10478164982626875768844)) (node (lf 1441187619047669792) (lf 7084369465202851627036) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 193520221224992) (lf 1135026961187029068) (lf 193520221224992) (lf 193520221224992)) (node (lf 14020102025499227619420) (lf 90169885884436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1026915284316102818) (lf 95668450983982) (lf 909834882774548548) (lf 1026915284316102818)) (node (lf 15638077641) (lf 7822284270745919422504) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 1062972118612672548) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1044916484390453268) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 8560054952304818077732) (lf 1204357)) (node (lf 8486322021408760414342) (lf 119857706909748) (lf 9003074065242245660740) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 8855392010868080934952) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789388489) (lf 1004411579963850794) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42332338626571) (lf 3375437) (lf 120957419880486) (lf 42332338626571)) (node (lf 1071961176664260750) (lf 131952334995532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 900815588086579246) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 3252619) (lf 115461069619256) (lf 14295408773)) (node (lf 12953526441) (lf 864793387331960848) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439179) (lf 8855392020763685584954) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023607) (lf 107761535320076) (lf 2023607) (lf 2023607))) (node (node (lf 10551816850932691550222) (lf 981891931620196380) (lf 114361155387442) (lf 10551816850932691550222)) (node (lf 97926681115941660810297348) (lf 1134992876326453276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 122604942458892) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 13959856148) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 936846590034198564) (lf 4630618117)) (node (lf 128105521160357) (lf 1080963977066709046) (lf 129756331606104) (lf 128105521160357)) (node (lf 114912858300615) (lf 954857684640104492) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 13557555274) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 3359063) (lf 7748524314949199642662) (lf 774704907278172292)) (node (lf 837769598262853778) (lf 1080981569252753494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 927847081589604404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 122609506795594) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1319061) (lf 94568939282476) (lf 115462009143366) (lf 1319061)) (node (lf 102816351084699) (lf 756690504405811228) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 7896161332227578953792) (lf 8389369947) (lf 8389369947)) (node (lf 135256306679992) (lf 7748515293456293724172) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2214830097) (lf 927848736896958504) (lf 7748515317645549535288) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 9297933724652820332584) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 1004413777510744084) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 936849887495389204) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1171591) (lf 3277113) (lf 8117450188125295378468) (lf 1171591)) (node (lf 102815948431499) (lf 1135014320964337722) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027440328) (lf 9298023798844391161900) (lf 14027440328) (lf 14027440328)) (node (lf 68726792429613) (lf 15839518828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1224996691971784716) (lf 3490145) (lf 11409227818) (lf 1224996691971784716)) (node (lf 1499191) (lf 783718697226534928) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 954876376337989684) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111123) (lf 13086851088) (lf 15839395948) (lf 14698111123)) (node (lf 1135012671697289372) (lf 8855211860285916020764) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 139103053766813) (lf 7896161336625625464904) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 1044949472155336716) (lf 16846250203) (lf 16846250203))) (node (node (lf 1400995) (lf 927836092177694764) (lf 1062950674377670712) (lf 1400995)) (node (lf 57730333745223) (lf 1134999473396023336) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 12819136548) (lf 7047274567) (lf 7047274567)) (node (lf 17248952513) (lf 909808494495481876) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1138699) (lf 3227973) (lf 1044925280483475492) (lf 1138699)) (node (lf 15906218155) (lf 1135012670153392192) (lf 15906218155) (lf 15906218155)) (node (lf 133605092925651) (lf 9298122878036193493036) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135037413930598572) (lf 990896933328093234) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 8560280135584721895466) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 864785690750451728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 8855301946572114755638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 7305649320498383061004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 121506572230797) (lf 107212853116956) (lf 134156257230956) (lf 121506572230797)) (node (lf 17248559289) (lf 7822257242551085383708) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 9298239993616737894484) (lf 843877) (lf 843877)) (node (lf 16980599029) (lf 936838892378947604) (lf 16980599029) (lf 16980599029))) (node (node (lf 1368103) (lf 954870335063883822) (lf 990906280384888900) (lf 1368103)) (node (lf 58829979639883) (lf 9298023796645367906344) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243881) (lf 14966636582) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375377) (lf 8707854076080038838292) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 108862657576996) (lf 1204359)) (node (lf 57727112241189) (lf 138549404860468) (lf 1044943972181147718) (lf 57727112241189)) (node (lf 59928551661581) (lf 8855419032465845207080) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 990896932791222314) (lf 16175145161) (lf 16175145161))) (node (node (lf 24740957921293) (lf 3408207) (lf 6789203551122010554406) (lf 24740957921293)) (node (lf 32439284441139) (lf 981897979403911246) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 7896161322331974303790) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 122608700555332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 3375485) (lf 129754720993336) (lf 3691175955)) (node (lf 1531963) (lf 1080969471201902608) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 8043681241621995257920) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 9395961868) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564833) (lf 774711505823563816) (lf 1098992670234017842) (lf 1564833)) (node (lf 1026937276696404162) (lf 9298140883638609985564) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990819) (lf 1004393986301149204) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 127553281785876) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1155205) (lf 3522863) (lf 8560090981101837107236) (lf 1155205)) (node (lf 1400875) (lf 864793393975787578) (lf 1044950569250914386) (lf 1400875)) (node (lf 114912858267791) (lf 819749695282135084) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 1827024) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3277145) (lf 8560235097389424853030) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 1135026963804553306) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206611) (lf 1080969471201902644) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011597586640) (lf 1062960575552520266) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101165808402580) (lf 89620666875920) (lf 129755660517446) (lf 101165808402580)) (node (lf 12953542813) (lf 8855193845887406506012) (lf 12953542813) (lf 12953542813)) (node (lf 68725718605853) (lf 8043744292016778559552) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 8707745985290935238668) (lf 8389615731) (lf 8389615731))) (node (node (lf 270353) (lf 981877088682983464) (lf 9002893914660080746552) (lf 270353)) (node (lf 113812943986823) (lf 7600842277067709333544) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 1004418175557320724) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 936856484565254164) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 891802892078989348) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 105564055633984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16107839688) (lf 9298059827641410191404) (lf 16107839688) (lf 16107839688)) (node (lf 110016824868412175078228012) (lf 882810542271004722) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3422724115) (lf 3195235) (lf 134151828045866) (lf 3422724115)) (node (lf 65424633159703) (lf 864783491727163408) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 1080980466318344244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 1044956072647655516) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 117658683621392) (lf 127557442535506) (lf 8043618171440365453450)) (node (lf 516155) (lf 7822203199355556839452) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 9298239987019668127816) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2072701) (lf 8707809035685718540300) (lf 2072701) (lf 2072701))) (node (node (lf 29139809902597) (lf 1080958479508570156) (lf 8707908139066776682552) (lf 29139809902597)) (node (lf 114912455614661) (lf 8855256902879259574312) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1004410480049553444) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1062963871201722388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597722763) (lf 3162439) (lf 8707854084876131860516) (lf 9597722763)) (node (lf 130303739076749) (lf 954873083104755784) (lf 130303739076749) (lf 130303739076749)) (node (lf 133605361377491) (lf 819750793317351470) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211023) (lf 1062972119552196658) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 3375473) (lf 108863597101106) (lf 46732801187861)) (node (lf 35737953558581) (lf 1080958476085461008) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 1135007169977614390) (lf 5973401673) (lf 5973401673)) (node (lf 16443662549) (lf 8117306059743079727116) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805813389) (lf 878304192388087836) (lf 8707691962986127622194) (lf 10805813389)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1004393985764278284) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 91269397528596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724199943) (lf 1080971124630487086) (lf 8117513256112264724548) (lf 30239724199943)) (node (lf 129207314800843) (lf 7896107275837910876200) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040712) (lf 1004411579695415334) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 6567788577942053109796) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 93469494558756) (lf 90119)) (node (lf 96218610196615) (lf 105557613084724) (lf 1062957271447437380) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 963862685006004264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282160193960214593576) (lf 1062972118746890278) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624270987) (lf 3424585) (lf 97867675353126) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 113260637044812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206032956583854226) (lf 7822239238048180518958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194347) (lf 114362028589112) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371454885892) (lf 3539313) (lf 127555295051826) (lf 83418980840616371454885892)) (node (lf 1405158271937314856) (lf 5100699664) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 67626206978123) (lf 8043645209526441345082) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135041812513980628) (lf 7231889365801174908940) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14832345229) (lf 89620667269148) (lf 8117459203021131530290) (lf 14832345229)) (node (lf 1663171) (lf 900805692481929244) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1004400582834143244) (lf 1990885) (lf 1990885)) (node (lf 17249050845) (lf 9002758786880050085908) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597579) (lf 3211559) (lf 120957285662756) (lf 1597579)) (node (lf 1333122668064743460) (lf 878307492667850806) (lf 1062963874825601098) (lf 1333122668064743460)) (node (lf 1695823) (lf 7084333445201925619756) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 14966734898) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 3162451) (lf 8117396146029278461990) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 981901280086278228) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610181) (lf 1080963973643681844) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 1004413780866187334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1761431) (lf 3359103) (lf 115461874925636) (lf 1761431)) (node (lf 11585104751532957843482) (lf 119852807847952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8191345281055680184474) (lf 981890277923455040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248985321) (lf 936846588423585804) (lf 17248985321) (lf 17248985321))) (node (node (lf 1826971) (lf 107213658423336) (lf 990889780731117618) (lf 1826971)) (node (lf 1630279) (lf 7084324435803647606824) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 860285395295158292) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 7453286327881157722132) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 828752497295687716) (lf 11074117765)) (node (lf 58827831894059) (lf 954865386523361338) (lf 1044956066809086040) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 7822257251347178405932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792478797) (lf 1826904) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892706443) (lf 3244381) (lf 9003056034351061729318) (lf 13892706443)) (node (lf 64324987412517) (lf 774704900767711248) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 981894675969933364) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 122610312151132) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107127827) (lf 10939170832) (lf 127556905664586) (lf 6107127827)) (node (lf 12953428125) (lf 7084324429206577840156) (lf 12953428125) (lf 12953428125)) (node (lf 6241755165) (lf 9298239982621621616704) (lf 6241755165) (lf 6241755165)) (node (lf 8255135803) (lf 936859782563315724) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 94568939159596) (lf 1098992670636671032) (lf 1335331)) (node (lf 7896134315035445444742) (lf 864783491727261736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 1044940126843371540) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1384583) (lf 3440961) (lf 909817290588504100) (lf 1384583)) (node (lf 1417261) (lf 954870336271843392) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 1080958476085723180) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507057823917) (lf 1004413779524010034) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 3178857) (lf 8707691958588081111082) (lf 12013707411)) (node (lf 101717107859607) (lf 963862685005709328) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617969311018801217558) (lf 1135039055815114804) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727329415253) (lf 81373255860236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164982626875818004) (lf 138551552344080) (lf 15838576728) (lf 10478164982626875818004)) (node (lf 1564855) (lf 981870486713958428) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1135023662652096588) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 8707854071681992327180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414891845003001860) (lf 864786796906020910) (lf 8707755023276515573828) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 7379562412976084877352) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1004418176631062564) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 8707809040083765051412) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 7305676355290286866468) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 116559171977268) (lf 9003002007648207601732) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 8855364989270316662824) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 860285396771553322) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 13960003622) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 116561319460940) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 7822284274044454305838) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943823) (lf 1062972119954849848) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670547) (lf 3277173) (lf 108863999754296) (lf 117108525670547)) (node (lf 12416639145) (lf 131948911951888) (lf 12416639145) (lf 12416639145)) (node (lf 12765561280206010400794) (lf 981886979388571706) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2023667) (lf 8560054939110678544396) (lf 2023667) (lf 2023667))) (node (node (lf 221207) (lf 954870333855924252) (lf 8117477217419641045042) (lf 221207)) (node (lf 97926681115943860034904130) (lf 963856087936237596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 122609506287628) (lf 1990887) (lf 1990887)) (node (lf 16980484317) (lf 107762072190996) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3162411) (lf 7231925407792333471780) (lf 1089541)) (node (lf 128105521160359) (lf 963870386754863158) (lf 1062960569982320714) (lf 128105521160359)) (node (lf 1504245711217672206) (lf 900814488306352172) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040960235) (lf 14966882372) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 3342675) (lf 882796792335859750) (lf 85771370446980)) (node (lf 102816619585683) (lf 1080980471888609364) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1080966172666970164) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 1004423676470984774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237141) (lf 3506559) (lf 129755526299716) (lf 1237141)) (node (lf 12550758555) (lf 6346436651858344083484) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 8043708263219759530048) (lf 1810525) (lf 1810525)) (node (lf 140753999134952) (lf 7305793435686459179020) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1564815) (lf 864783498371137576) (lf 9003001997752602951730) (lf 1564815)) (node (lf 47833655336967) (lf 7895981175048344272936) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693637) (lf 891817739512496148) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 8117369114535909539860) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 7453367401470543560740) (lf 13221798021)) (node (lf 102816082665643) (lf 981886984287633466) (lf 1099008059235991640) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 7896071249239915102252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 15570821224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837190347636870) (lf 3408225) (lf 108863060230186) (lf 927837190347636870)) (node (lf 64325255864341) (lf 85767007469584) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 119852807847988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395719213236274) (lf 1004423677276291154) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550643867) (lf 107215269134352) (lf 1704024) (lf 12550643867)) (node (lf 105565599924380) (lf 7822194192156302082076) (lf 105565599924380) (lf 105565599924380)) (node (lf 105181121517887267174711324) (lf 981894675969966152) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980598971) (lf 8707773006888699510796) (lf 16980598971) (lf 16980598971))) (node (node (lf 417827) (lf 878307491996762156) (lf 8707809059874974351416) (lf 417827)) (node (lf 1646665) (lf 963862685005807656) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1099000914557960212) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 9002902902068126203924) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1646725) (lf 3547567) (lf 945846087607533604) (lf 1646725)) (node (lf 59926403915789) (lf 981891934036115520) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8855392013067104190508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 1004418177570586674) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013756563) (lf 3178861) (lf 8560235099588448108586) (lf 12013756563)) (node (lf 135801968320663) (lf 94561490010128) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 864791189114060854) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86322065875085) (lf 783715955829489692) (lf 134155183489116) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 819740899189112860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1585337443753328672) (lf 1135039055815114828) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 14020102025499227553884) (lf 6567779561946705330196) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8412490009117514285188) (lf 107214061273134) (lf 8117477227315245695044) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 7896071247040891846696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 1099000915631702052) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 1062930883168370708) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 97867541135396) (lf 1335429)) (node (lf 8486322024707295297670) (lf 131948911951907) (lf 909835982286176326) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 9298113868637915480104) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388457) (lf 1004413778987139114) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143932939) (lf 3391821) (lf 127554489745446) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 138549404860492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 7822320302841473335342) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040714415) (lf 114362363183167) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108525670533) (lf 3449251) (lf 12348751928) (lf 117108525670533)) (node (lf 12953526441) (lf 105558217064464) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 900825483691229248) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 111060070252556) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319067) (lf 1080953531236483100) (lf 990906279176929330) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 8043735265026314502172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1062972117002059788) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 115458653700116) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 7748434241857140441124) (lf 2483200005)) (node (lf 15637749925) (lf 1080971125167358006) (lf 134154378182744) (lf 15637749925)) (node (lf 131405666967755) (lf 981879282806980652) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 14966931530) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470126724) (lf 3424599) (lf 891803991590617126) (lf 94568470126724)) (node (lf 1089973376620322978) (lf 1080981571400237142) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762089264516544363790356) (lf 954868679756480564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 1004418179181199434) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416458901) (lf 102265520676922) (lf 13288276038) (lf 12416458901)) (node (lf 138001260109995) (lf 7600815248872875294748) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 8043735284817523802176) (lf 6241869853) (lf 6241869853)) (node (lf 140753999036600) (lf 882782498684698636) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 4362346525) (lf 954855490918711336) (lf 882806687940509752) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 783718697629237288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 114362028294164) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 828743701202665492) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1237127) (lf 3359035) (lf 8560172045895129923620) (lf 1237127)) (node (lf 129204227498123) (lf 900825489529700416) (lf 129204227498123) (lf 129204227498123)) (node (lf 131955422773448) (lf 900814488574951468) (lf 131955422773448) (lf 131955422773448)) (node (lf 68726792233005) (lf 16376127604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 149535729000462) (lf 3514795) (lf 120957688315946) (lf 149535729000462)) (node (lf 31339772796967) (lf 92362466721808) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 963883575726948404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 122610311200856) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 113260637044752) (lf 16376266868) (lf 12550627467)) (node (lf 138550948757660) (lf 9297933718055750565916) (lf 138550948757660) (lf 138550948757660)) (node (lf 139103053717661) (lf 8043735289215570313288) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 1062963870664851468) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 954870334929666092) (lf 1098979471933505592) (lf 1466531)) (node (lf 57730333745221) (lf 7084369471799921393704) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 14966620196) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 8117477200926966628372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885787659) (lf 3260741) (lf 1062939679261392932) (lf 2885787659)) (node (lf 130303739125901) (lf 1135014321366990912) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211795902611) (lf 8855419034664868462636) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135039063399366828) (lf 1004423675128807474) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1220629) (lf 3309933) (lf 8707908131370195288106) (lf 1220629)) (node (lf 9076653869361651826838) (lf 900814488306286608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 7822320307239519846454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676543674628493180980) (lf 7453223273088327909388) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14832345243) (lf 819744752848519196) (lf 936849889508655154) (lf 14832345243)) (node (lf 1153027620231119008) (lf 7379562406379015110684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942181) (lf 9298140915524447191126) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 7748371182666264117268) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30239724216359) (lf 963865988708352046) (lf 1062963874422947908) (lf 30239724216359)) (node (lf 50033081278475) (lf 900812289551695912) (lf 50033081278475) (lf 50033081278475)) (node (lf 57731273269289) (lf 1004400584578973734) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408145) (lf 9003056024455457079316) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 111061680865316) (lf 1335431)) (node (lf 57728185999399) (lf 138551552344116) (lf 1062958370959065158) (lf 57728185999399)) (node (lf 59929625468941) (lf 9298140890235679752232) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145129) (lf 1004423674591936554) (lf 16175145129) (lf 16175145129))) (node (node (lf 42333143965709) (lf 3440975) (lf 9002812839971183280166) (lf 42333143965709)) (node (lf 30240126951443) (lf 1080977171206242382) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158293) (lf 8855392014166615818286) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657386792662171752) (lf 1004423676336767044) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5838921751) (lf 3391869) (lf 134152767569976) (lf 5838921751)) (node (lf 32439015923739) (lf 1135012667535654928) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 9298059838636526469184) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 120955675049996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826977) (lf 878297596123529256) (lf 945853784188928050) (lf 1826977)) (node (lf 954873085387358340) (lf 6420241649148895789096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1597603) (lf 860280997248581652) (lf 1597603) (lf 1597603)) (node (lf 2105591) (lf 129752305074196) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1220741) (lf 3162419) (lf 9002812838871671652388) (lf 1220741)) (node (lf 32438747504683) (lf 878307492936286266) (lf 1062964968028831826) (lf 32438747504683)) (node (lf 131405666967695) (lf 7600878308063751618604) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 14094426194) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3359067) (lf 9002956955159259398182) (lf 3154255887)) (node (lf 31339638579237) (lf 1135026965952036954) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 1135012667535654964) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 1062972121162809418) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 92369915805712) (lf 134153707094086) (lf 1269787)) (node (lf 16980123835) (lf 9297915703657241051164) (lf 16980123835) (lf 16980123835)) (node (lf 6241820749) (lf 8855401031261475225664) (lf 6241820749) (lf 6241820749)) (node (lf 8389615723) (lf 7453376395475658784780) (lf 8389615723) (lf 8389615723))) (node (node (lf 532513) (lf 1080956280485314600) (lf 8117459206319666413624) (lf 532513)) (node (lf 127008023060679) (lf 7822203205952626606120) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 105013293285396) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 8117459195324550135844) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 105558217089088) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 927836086473424940) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 1004410480989077554) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3228003) (lf 936846590436851754) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 900812289282998288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1135023662652096564) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 1062972122370768988) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 119857706909712) (lf 129756465823826) (lf 1286173)) (node (lf 516151) (lf 864776894657495068) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 954876376337989708) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084829) (lf 990868890010189836) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29140078338053) (lf 1135001675037114412) (lf 9003056044246666379320) (lf 29140078338053)) (node (lf 13490512069) (lf 7084387486198430908456) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 1004411579561197604) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1098992668220751892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 8707908128071660404772) (lf 10403029131)) (node (lf 15906218125) (lf 954873085252239432) (lf 15906218125) (lf 15906218125)) (node (lf 120410953375891) (lf 900815587817979950) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584210991) (lf 1098983324385181746) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931262867980292) (lf 3441009) (lf 13960101938) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 954858784151683088) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385289) (lf 8043735279319965663286) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 8560027917512914272268) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378013) (lf 864776894657355804) (lf 882803389405626418) (lf 14832378013)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 942147) (lf 860280996711710732) (lf 942147) (lf 942147)) (node (lf 141304224719069) (lf 7231871355800711905300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 56628540203047) (lf 1135002774548742190) (lf 8707809066472044118084) (lf 56628540203047)) (node (lf 120410416439435) (lf 8855337967672552390696) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 1004413778718703654) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178773) (lf 6789149506826970382372) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c0b353c3837223640b3881190de20429d7c1bf275d4f060a48747277f118428853bd8d121a1c2d053bb86ce049417853b99f8e48242499200a76f1e7c3d38790a76b0dec01c810526ce0e52242c6e109094ece1c4838309a942fe2b3871b077e13da859c567244e4e7c38d84f69f0f3e1c85f849d21654ec68988fa1093a4582242c0f309094ebe3e4856f26260dc29d6c3870c7e16829d5c59100420852419c86110654ea602783a4a74f03a424353a5a7364e7a9d1d3a3092a123482953a3a0de128482853a19bd6379c2468de8a73f016410a539d8aca159c240539b8bda17a43dd42a9839e0aa29ccc38901d21212984c7cd26114e5e1c48484a72b049417b531f83a61794108529b817e0d7c33f87c5263e1a8c41ad29b10694e4e05f8286a72318fc0468262852f0da414b41f383a217240f9538f8b52180a9c6c29327171a5434885a0a7131374280439186f60e429bac1cd00ee09327b3cb21170e027462b4f4f84da4dd2798cf311e9e3ce42078f669e9f3cc47a7840d1e794e1e0e8822905ea085a7a7c4131e633d3c7a684191e614e163d3879d0e6d4e0e3df876ca703049c27a537f86ca1b4c36b8338a41b1054208920ca6fb00d49bb537b839a01ec126537983a209e49b553778b5e0e5a9bac41d0b5e18ac1bd81cd00ee00d4126882f072d21e6465887883e3172c02781f0a6e7037c01b82d1093e4ae49625371919620129b7c04703d54db60eb812301d608542c782b8a6d7011c0f9536986f6106c0b292cd26024d9e43d880790c2201a9b2c58d0b1e1d6a913c5ef244d4d8e07e8166a6c306f49afc0bf26bb234c3fcc9030ff2035a9adc67f06c202fc14253598cfe193c35053578f860dba9aac7c50ae14d4e94b8818a6a31b1c25580dd020a0aa49a7c83f0ffd4d3699487cb0f754d2e1c285690ace0f329a4c7250e5a1eea9a3c07b049520fe48c883ea68b074402581f0a6874d0c2da85b124294d0e82c85ad20b54d062d086fb0cd94cfe079848885bf0d7c16f533d8b7e02da1b9c35b06e54cee1c2805f019a0f3286fc1cd039e437a99cc2e3244d4cde8f9841d1ea14cd60418404a6670d6c3e29311263e4cc6431932f925220d2996c8cf2657248440553298e961d242d053238a6e31920f7c6370d3102de0e881ee816702cc00980b68427074c109526d8106101a913c1d324d947de8aa840f22813d5e7ab91f7264647a27abd2270822103c7ab5227a44e10747a3437786c60dda993c19101a94c960a28512a647105c2078f32a64319fc351531f8cfe07dc143444b8ad20334225531d8106102298dc75108f214a298cc5b90c6619c298bc1bf06e64c562b8931390d6235646b88d4a6230d7c1808373837e0dca987c35f03ee19fc143819305c14c363a3814906494c2e1b2875726131a1c3dd53078aca0d943ac87baa60b01341d053038dc203cc15c52ef8b024bbc32e5301859212cc06e8106a5ff16ac0f352fd8bba014c1dc52fb87da01ca97cc68d0d714bde01e80ae8e731d3c3dd47358e721e7c39a52f58f9a1e42979c8f310394bc63b3841f0cb94bbe477891911b54bb62458104a5d70724019826f03d14ba6314865aa5cf18ac136865a9007070409e47df90ee1f7c4018100a5cb010405a52e3830202b20bcc0ad02de05e40d952e1865e06ca96fc39325bb197496dc87511e7245447952d982e602b2969c17d015920be969882ea5af060c96ac045015d222644492d3923221c2968c889123220620f2c035039a09a42db81e4a59f04d409781b2a59b16cc01c84b3072d4b2e35686a70f754b2636f875905754b1e24f80df020d4b162da82d103d14b0e38f812d09e94b061c086c501be11c295fc107257b207c95dc8fb10054ae640f87df1006041295bc7210e4e1eea95ac04907414ace0cd8199052e1ebc17b52b18d1a0a5a957c74d0a514ab62df81eca557020405640e5870e0392954c5e5045e0b9c03082148d7b04c40d946b78d6e1e8435e52a78c52104c32e40e58c7e023420340e381ca038c0d952a5907e2464485444b8d2e112a951c36905294a862b48697089d46ee0eb91baa53f15a422548839196220a94ec79b0d46249c94dc92911f921f648c88888fb31f6443e529983a207c244cc903113122461c18890a52f246441752878c564a1a94ac41322554a4e09381b2a523239c485928c915b1f7c456528f8baa0eda474c6030fb71f6c474528d8c0615ec37852818b7a4a02945c6af0c4521fe3ed887ea513172c93f528791de1972942c65d2507222448c88ee904f246c413528187060f9c1d048918b8e13341d2429186d20a423f1c7e31121209648c8824a4ff07440f9527d8bae180a93dc0d924f3234c93bc9030ff119de094812b005919ce33b85850ce549d60918121005949ce3a681510a5149c605f80d6a4df195c0508422a4db019410a47e990ae24a448e437186b60dc23f3c67f0f8a02fc0de8571119a234c3f487e7117e1fe4480851301aa105c350526b81ce0ae286dcf0304de436a934ceef205609b4803526783a60a2412e526584de3c92931d263091a12848da5263a36e12548e451bb81ce1b5c15c51b3a376471420e91b2a377105c20891baa4c307240f2525f8f4a1e8c92ec05d00c206ca92dc049074949660228118a4af123c2508fe2a4ab49547b1841b2491495620e84191ebd) (ReplayFast.packedGroup 6 0x406c80e942b808650a602d8072a7633e0c9d8542784f24dbaa12c5bd0739508e06b94218ffa1a8aa0fc16901b2507693b880ca83722b443b54198e821442a0bc11309b150563b79413921e233aa08d35d27ed503e43c8814a81b20cc40b540b809650262df9298a80f4c541b85405821a04f2a01d11d219644347a78f12a8031f94466527b837a028493d8570a7ff015402b81b2a7fb1f8440a53fba4f64fda9ebc19511c54ee606a86a10ffb1ff448353a58b664f7a9cac68b0d654e4e1dd84f6a71b030406b53878d161aea9bec04103d54dde80d85b320594dce3e085490add4db60628290a6d31a34149485f90be23629acc0f30dc20aea9abc04125314d46008801d02314d1e3b685ad0edd0a3e1b4828e82f301140bc5341a70e084a98bc5c126814b7e1bd92dea5c70114971528d8b4e4a323f3c5330fcd0a560e98294a6230d9c9ca530986d24e32980c1d327494bfe0e79350a523169c94852fb83a64f5a859c1d321654bc67c193b8a5a71efc9ac52c58b5a4bc2959c35b262d483620b920ca51f10749be49318e964c221d2c387074924be1b09392925b04949b6492b86b64d5a494c1c926e5249e1bd9376924300e49b4491f8c5a4d1a48dc19d256524661be928e922f00dc962491583924bfa481c7c92621235e01e92d2919700e498048c5807a4bea142c361050909360e6824c84970734125486f837649c21dac37d07690ee61be83b885c30d7c170420183960802101c1cb04050a1e1b0828687f30dfc1fc432386ba0c8a0f3c1c903cd078e0e481e28493073412441e9839207a2156c1cf05590aae0e782aa86df0d6c1b7436d86b60db21c9c37b07250e3e1bd838e872f0dec1cb446f870211ba1dbc37d076d11ae1c0846a88db0e04236486d90de21b242fc86f10bd20f6437883c8ffb21bc3fe419591ae0652407c8d7101d228e46b88a290c3235c46247fb91ae1fea007c861001d208e43088228fe721843f9484590c221123f0c8cb0fc11fc646587f09203240c48048a19206228241cc903107120b6481882c9167245c4594849922e212245bc917116d221e48b88868d9f2484367490f9242247a460c921118122c649088b0912f248444b485992422162423c921108d238649488e08fcb24a43f248bf925222fa45ac9291169226e494889a90af24a442b484b9252212a47dc8fb121d232647d88c8917b23ec45e485591f62152463c915118d223648a888c8fdb24543f648bb923622ea429c91b10a5236e48c88da8faf24643eb48a79232229a3cdc92d0f352426498879a91cb24ac3cd48e3925e1e6a470c9270f351b3e48486ce8b0323842c048df91be160246ec8dd0b01236e46d8580902f23942c0481591c616020cac8170329204e40a81948fcb204c0ca400f8fca003a3f0c7e1001d1f763ee800e8faf1f5c007480b837215c446789211016050c0b3891f0e861db4466892910ae0b2419253f9809a13249e7432586ba0c92193c35d064d0fee1bf83fa88e30e0423852578952495a9eac38327a94f462b293d0a15b06fc85652af8aca4aba9cfc1d3273d496e1c1925aa7530e0c9d453818ace4e029d6c1d527594e9e1c493a6a67317bc99c536b83a24daa9b7c1d126dd4fde0de9354a7eb1f241b9537b8c5a4dea99ac38726694cfe370933ea63b0e1c98e52cd86f64b32975c5b125d54b260eb92c8a61b0d7498652ad83a24ab2936c38724d94bf61be92fca60b0e0c98252b587064ad298dc56526354ac61b492b0a4e71554939429386d20a4a14cc369053107ae0e881ea83db07440f6444f8ad2113a12ec1d504b909860ea826084bf075412f43a387060e8a1d0c383074114962b28524873f0e0c1cf53cf87060e921cec3830739102e1c3840a880b0e1c2024403870e100a935c1d724d511262b48448888f15a4223444d8ad21132179c36705e50bde1b382f685f30d9c17c44818712120219cc365067108560e982148423074c108421783a6085a131c1d504c5499e0429266856b075c15a42b983ae0ae2244c3890911120e1c48482841f074c10743cb870a0f2a27cc56709f113de2b384f689eb159c27a42f186ce0bc217ac36705e90af60eb82bc856f075c15b42bb83ae0aea132c1d504c90f361c283cc87930e141e443c5870a0f121e3c385078d101e1c3840688130e1c20444878712121a278c56709e113ce2b384f28a5b159429645298aca14a2293c5650a4d14ae2b2852aa7930e149e753ab86264f229cec38927394e460ea93908b3f167c9d553f38b924d120f8c1d103e14b0e2b392c2a607075c98153f180924a02954c1d3255122460268890852b083c10a85e905294fbe0748118a7db14bc26753eb80720e529f4c10727cf4d9c1ca480591962014082482b922e20aa426c91710994f9602e81b2a54b4a9415453e3a7b61bd29f0c68d0d694f7e37a93dd872a4f6e43c89109f0f03749da4f7f9efe3e1a9ecd37112214f5e02e93cd04254f562e183a4a7a7197c33285a0a7a30564957428f8f760a3c0d953cf80ca17bc1e653cd81920314016439586f60e529e5c5910042084a9e4c3670e2a049417a50ad8f9215ba7c1cf83092212ac2538fbe9f073e0c24f849b1f813e0e7f084b323f512161c484849eff3dfc7c184b321593dfe24f849b1efd42fe09390be816f0744020939f0b0602da9e3c1b7278b)) (q (ReplayFast.packedGroup 6 0x3f02ae1d38129b71e7c3d786b4917314d43a087c10372554ca6d48b5818222e445a88a1119a10cc3ca95b0ab830f5c9c755bf82b61d6429455bd8f961c0439955558f825552addd45b06dd56e60a18743064956de3e085350ae156d63e495b0a4bf1e8492f8296ab6706f4a8b55b1837a15caad7c70d023e0b82ad3c3172b4d56b62a48168ab57213442d55a98b6e0e52a09d4130ee1569e3e98376ab4b40ac1109170ab47240440655a19e4209bc814559f9e2609bc80c4c79ab3e31e429b8b56ab3f14d42a48b52ab3b40948b3826f1e3948ce09684f8a3df1d04a4340f19e6248348f7841d246503b607880ed0365566e23d855eab3348bc7b18411240d2e762a285470a662e72acbc47309e1495692a9202ab2b0fa4a9155939e6219349069232ab230d940a781b2877b032c34583bcab1f1a5c066844ca7b74f6c378558d84d23752aa5c11f2a95524e11f9492a8b308fc3a3814928b2562e193885910c954b6a968392ab1318d41304285a6620a12ac3c1bf28b156163a3948eab0706ec9ad87c7265e218c1b75581828a14e49b1553f8e8e54faa87c1b50f7e027ca87550791c2541a993c1b50ff6203c993557d813e55f2abfc0c12afb06d4abdd4db2af349e406a55779f36060478f53b98f8a06f49dc5575823e1c340ca885105bd55ce08681150059204e40980d4aae300f4056556f88e613d2ab0d56102aa0ad2ab6c2750ce5553634b954caad70a440d482f8aac34c0cab082b6aad318f413155678372536aab2c7410edd558eaa08166aac31b7c294555f9142234aaaec29d2619556e14e8324aab3039c15a5557825a13daaaac56f2aa7504c3b654878f82521aaa8d3cd052d553e1c483870a4d55360668296aa7f08fc9ad953f064d552e38682deaa93112c9c89430aa130564295540580ce01b493a94050059227e33e87f50ff6226c482950889d713ac44f554782aa06caa1ad43501ad551606b941d02cd54de18483770f3e1e84a9b5543902205a2aa0c80f10b954fe42c8836a92f050c3a1949702d154f602280ac90171524405553b84a24a8aa9cc127272554de102829703520bdaa9ac1f705fe4222a18c0cd286154ce3f9887aaa631f84418414181f20502a97c88d0fb954b6301952b8fb621caa94c04927a9549e01f93ff00595496a09856eaa47010c1cf5521a3ee4492a8fc5c903d95266130825d0c7e5262a8ec1eb03da004c2c28260aa370104a8cc5c524fd0ef61de844c91832304467551781820352a8ac0812a2700f40585511a9820e529dcc67d01824ee2a87c64d29c1535e0a194d6aa1b052c0a6802caa17049c27b550988660f543514813a4ee204a44ec8c11139541e47e86a0aa0b044c09e54f38cfe02fc46688d3265e49dc480935b29e6035247cc7f311f1540e78f8f15081a3c5aa80c89b086153fe208912ea9fb1c5c3dd54fb87e653e63428430a9ef1b6c3dd54f58d0a0a129fdc1bd27f553ce13686a0a9e3012c93f54ef8c0653b63ed881aa9d721ac46a8572a9d300d405354e7a9ce106c20a9122a9cf44ac2089144a9cb18f413254e388e614a43d384f4a9c302fc33f93b8a9bf02fc06a54dd8a8e4fdc4699277119e4cac04f81b5264d536e2a494d98f8215c2a6bc743064d535631a825ea527159c94954d386e21dbca68c90f10c9533e0dd80a129495336088810b0059532e11f832689d722dc27554c9837e501aa20d4410d41531e2399380a82b1f14a0a93f6a97b0274a5e54c580920e7aa61c291052e1a4413154c1904621eaa5fd2790ae552f605f823f01aa4d6ca5dd32f0fe952e63a383f30a2552de1298640a96b11ec95754b3818610caa58c549295552be3ea8314a95b1d642964315838a0c520a0c14102cd52ae0dc809d27ee5154469819124ee03529a3c6670b4123be27e83a90e171c3408f84ea8d071d0c0a1835d0a921f040dc88cd119e215c995890f064e0c940b381690ede1db49a380770c561b1c06e809f0cb623bc94b883f11b6092c154870b0d062382a54c12505e9514633e9450a94f02fca52c37128b60352a51c75302a60acc19c549d8cfe5272a50c24f2545527e9818338a93b5184a4dd4450d410c5618a8376a933056c29554978ede20464088924a92b08e435d4f0b84de3c2aa49c1490e8e0c9a786cf0d04de43c2a48c169283a0352a47c1490a25523602c8212a91709ac84254898f82151432b9487a82a15c2993d32702d152162f28212a907170c1ce54818f860dc2a3fc5c503d951f60a8852aa8f711cc2925479832219f421854778bde0f2aa3ac1450a7a1d0428954738f161362a38c5b104de4baca37d2f30cb951560dc9454a8db07040898188a8d706f4060867d286f50dc35054698ff6035aa1fc74325a619fc11f88fd265e215ca1f8284a8cf2414351546582b61d6429546a58f5e13da34fc6a50f2a1a7aa31c1b90ae151860db945f8f8e0dc2a2ec0d728b71fec43554598f920dc2a2bc1651f3951569fb932d02d1501e3e49406a8a7049409e5451818210c2a27c9010d4551360a18168a897020c05a544982d24cb42b854478cfa0ea4219544590da241aa21c04128115106a1c8572a87f0644193543da7fe01ca9dfc1450e824efaa1dc5712873235448254378ffa035aa1ac89b0fe950ce34692a2a8631a5c9515315a62a0dbaa17c685050d50b61e783d707aa) (q (ReplayFast.packedGroup 6 0x369c6cf8dc91b9a09ac31586c703d2206441088db10f2173c2ee8397072a36bc20783cf1b6e36cc0418435080a55bc1e24245848e0a9c121848b0ac2394c12185b700760914b4781e88ac30a9c2db803b091637cc0e58e0f1cf639fc13589172d3e20847368879072e0e5420c840f1cea39a47328515266a39c421a83d11cc10a9e2b08da705a239fa123c24309165af415382471b920b1473d42478b6e00ec123839710f6208c6758da71b3e09ac6d54ceb858a35e4707424799d6091c1628e5a854f16dc01d848b054e20849b88879072e33ac97680dd1c1e39ec6bcc26b1cb533ae6e184191b910a9e1b2836303d2099c3808350848f09ac20c8e1c84830d941b195ea83fb07f471641ff804602c20fecdd51cba09046bc8d931cba36140fe8d7f01ba0b142db803b06f637cc1b2836706d232946568c83054e07dc0f38819104607fa0fdc1cb03f207ec9fe41fd81ba0b146c98df306ca0d9c1b48ca5195a07f46414241848233ac257824699d709046758dbf89523912675cdc32d7a37342538dbe848f12846df42418482382c121c2732c19090671282471b46158412082471cad090606e85b700760dec6f981cb06ca0da43638245122e079c1338ceb03f207ec0fb8c890482090c9fe424581ba4ae20fec24503f9158616382c51b99091e2db803b06ca0d8c12385611b4e5af46e1840d072e21ec4118dab04ce09ac1a8878b1b91158603d8df306d2158473c82c501ba5abc6758c8303fb16dc01d837b039607dc0fe965e99d70d941b3836919d6321c11f8c409cf30d941b192c71cf515862db803b04d6103c1cb887b104607a416296bd1cb5091e2b085b700760dec7328db3058a39e475e826b048d39e61b28363258d15862b08e791ca55abe2db803b06f6099c1234e798f1609fcb5745618b6e00ec1358e791b4e36ac40c8821114e21e41cb84191b86061c3c685610a0614546dd96b981c25ae26d5c5b7007637cc0f49261057e08746d5872b1b8d39e613585b700760decb5e8e5b058a091e0f482471031396e2db803b1be639d420c839710f6208c0f492610596087472d872b1cf15af61b28363030e5aee3c68352ad731b3423856b78f125ad62e08706848f37cc0e5836506ce0da46528cad19060a9c12356b3881e18a432e41ff9be6072c1b2836903fe07f440b87d70c4a01d41324d938952364ab58c2d706095abe2e096ad8c6619d2b08c5c12c215aae47d88f4ad4710644935699900e0412963c78b04fe0d4272ece5d258e3752b11d531123d4b1e1b28367056e161c9bc8d809cbb0a6c96385b70b6a3972963ce2d2ab236046d196992c620b44259803b1be6072c96382672d46245a963c0b31c7e057c3629623258d5aa6315865aad4f006c05856a5872e4b6c32d55e585f65792b4cc36506ce5a62b51d69f1c7d5a8606d93b4ad3f127c06f92b8aab30d941b39558848f07fc12388daad3b126c37a569b802a008c0575699856e1b5c72b569784de4982962c62b25895a5628283faad274bcc32d5691814e14f4953568f84d6382ab46c07907f15a2e41887f12c395a160619332acdf1b549cb4df39be65a14b3756898daa1682b43c2cd03cd5a161b3836904624c7ab41c88310295036316940d26f5025e04b87d6ad0320bc1c9567fa52e0932b3ec58d0ce959beb378df2acf7163433656798fb617fab3bd5db106a24bab3ac8770d8e23ec37a566f8f4a1eccb3787369f0f12cc7c356738f4a1ecc3985669807659a40f356718daa03a42629396acdf08b4aef566d807a020c0c380ae8c8f191c46d4ea3aa22079a72ec36506ce3a8cb108e5cacd701dc052566990361f6cb025667884e2462b32c63f011a0992b31c62b11b5598631683f8acbf1f5c40c81e6acbb1634203565b86ca0d9cb1056518b4e0b24b285659915a2202a77c5ab29de24523f3c1490e8e1f9ab2bc5a70c0623ac47d85450de159563e485332565594e0618194ac170374162960aaca31b1cb1b564f8fb22462b26c5ef00ca085ab25c61d0e5d59261ef839cac8f006c05756458b7a4fe2b21c07910421fc405356418a2a4c72b1fc05b079558f603d862d07f558ee3c7818706a958e695c81e8ac6f12ac37a56338b8e58cab1ac3eb284958ce263925aac630d941b3962f81e61b8415e562d8c6619b2b15c5bd07ce58a602183a0ac1b0d941b4960cac4f0d941b494d4ac4b0414b11d3d90de9588636b82b6ac3f171413e936aac3b01dc053561b86361cdab0cc083015d585e3ae8706ac2b1fb440e55f9abf2079ab09c18324b1584636a87890e0d583e3c78352ac1b020412e560b820a4af448a56098b8e0e72afec0372bf9581e3d287b30e6d58161e985d5271d580e2f183caac031b34070846eabff1e943d98732abfb4ae40f355fb83d257e637a88fb103d57de3ae95f582be0d4aaf9c04307d60e82af8c5c72bdf010c9e755ed8d8e1bd2af5c78b06a157a65e68301196d579e36a93a6abcb06ac0ce813cabc71e943d9872eabc301042e49298abbf0d9c1b495dd80b2083aaedc67f0d4157661ae874311c1575e08f870d053a0bf416f892b1096218aaeac7c7294b06eca5255d3a9824982ae8c1d503a60a4aae7c7d10c3e1ad2a7bc6df29ed57363a1876eab973ed48e382d1208954ee01693cd2a75572604f81b502d153e606194f8ab8f22b42c055c5883a) (ReplayFast.packedGroup 6 0x5b7c767807906fe159c2b285691cee35846b18d5f15160e5c233846907ea21c43eb88db00a20ec44194e77adbe3b3c2478ed68afb399c3d58ea70b523adc2be96df09423b322bec4152dbe15f473b8ed29d6f12549d34ea7882a5b7c3d585651d3614149d385410a8635b45c8878b069a3a8463296fb04de3772742c6350cdd399eb6f8eb71d763a5420d84951cce3afc73bc5651ac614d43c58d669ccf5b7c75b8ebb1d2a125420d85652e86358c63085350a6e359c1a68b8c9bff5b7c048819f034e15946e28db5031236f42828dff172e12346e04dff9b6a3714b6f8dbd0f56150c9d341e583ca3692447c5052d7111ae3ed85fc83cb122c0488e510362069c26684c5258e023c23581e51d0a09b4315888f271e0c749ba8f4f10623a6c74a8e9f0fc65a52447c62b0b4a01dc0e684c5099a122c725841f111e3adc74a8e670d9a00d41cb887110f6229c753488f8afa3a6c2829695111e22b4b5c8e5e8afb107c01a839710e221ec43a887d0fe623ccb4841e59ca2122c26684c5258e11ac03b81cd03ca3b5c7678ebb1d3e0e0431685a9006a10441cb887110f64a5c453857d271e39dc07086cd08de003c46d84dd00a220ce2e7934b1d5d15f618e93752da609a46f541e59ca2122c26684c5258e11ac03b81cd0122069c0d8808f0f461ec44198eb71d723a542d4803508360e5c438887b114e208cba2857d1d4e5b4c6f0873703ca0bec10e8dfe9d4f131475b83811d72122c070846f001e13740288ea726960e142c99572ae8b229c94b838100ee0734ba2938f1cce0384366846f001e236c26e80510b9e4d2c7535745863a4dd4b6982691bc120ce31697451d361414b4a8893111e20cc45696b91cbe4e3c18e93752da609a46ee57458c5a10542d48035072e21c443e96951c814e3e36b8e1781ce0aea235c5670ad2384c70b8e191c36387c2d48035082214141eb972710e221ec439887510fa229c3f987db11e65a54b4885790afa388423584dd1c2a5b4c9e48dd31be208749c752c7898a133424587a30f624b1c74297451d363a5474f85050c525a5444788ad0e6e0c4cb5c91bb1cbd5d16725837b251e21d4479887b0fe621c443e841d006a39442d296911c6d5d0e133826f2df63782b48c0790c525a541fd969104ce09bcb7d8de6ad2301e4b484e859ca21e8c3d88ebf1dbe3b4c75084110a0a16a401a839710e2229c39b83132d7246ec73e4dff9bfe3a1473382e323754b1e2e0878b258d5d0611993569af316dc6bc573f8b925cf272dc6d71cb55cf6020927eae775874a998926ae7315942b49334ae6f1e342ac573580a617741db47dd8fba22346db4003881e18a445588ad111a21dc1fd8003124d5cce115830eae6309e49b5572f80b64d2ab96c4c12dbd0f1e2b38569078d59f62c1967cae572d8c29b8cce878f016c1ef83c6ae53170c9fc572788220e5ab92c5c32e470fa4b14572189865b82b8fc27b24fd5c761cb94c11af14b1613692c4ae37159c2b28569080a100c011859509115a66b4c887aae330a9446d571782725c563d187b10e6d5c4e2b285692e23023431f840a89cb1e342ae442b8dae0aea214c4e509c610ac21493d6ad97159c2b496caae1f15942b484050806004c2c293ceae1b1e542b8570b921e1daa9b5c5c926d55c261948350ae0f159c2b296daae0b159c2b28569078a0f1c2c6801b08155c0e194834eae0300ecae98396adff0414b7ed3d90ded53d606194f49ad7159c2b28d690a6a35aab7dc04b03e55be6b758570adef532469a56f58f920dcc142c0c30d0a0a12b79c5c32c515bc63da87a30d695bbea27836eaddb1f149fb96eba8721a8ab74c7c706e5513ea278868adcf06fc3e487410a6a24aca68d4d10ed95b960748488adc71a6c33756e18ace1594b6e56df8daa4e72b6ec0e909055b6e1c4933eadb31e3c0c2855cadaf09eca3f56d585a2079a6becd8b279235f2b69c27b2da31714a7856cf8aca15a4b66c63308055b2e1e796c980b60f1a3b8c7c10ee1534e3e1874129a55b1e31496a58b5e5a92a81d4e72a055b167738f9308223e3a365c6cb0e860aaab61c1c506320ddab60c1d303a208eaa3bc06528ed5afe3e887368e731f3439c430f861e0bda9a7c0dd0d8e0b24082934f05555af6a958600ad770f5c2d496af843e180ab1bc5a72c6d5a7e2f28dccad2b01e420a9694ad1f09bc48b565f8afa11c2b2cc5e3079158ee1949390abd74afc97553a788be14bc9d354ed8e9a14929d3c5250a0a10546b152ed8a0a358a963c63504ea19d295cc6350ce14a162c78214a46718cc2034ebd84ce4c6273fc6f11cf719342fe4e7984c216341094e758c7e1022738d4ed24c139b62138db69ccb01e420b80a49cc315640a885629cbb05442964e5b86520aea70ec5590ab60d1415d4db780f218a46db4e0f8c5609b49ba4dcd85c608526e4c46d0769370e48c846dacb211b26dbc41707f136ce17182b89b5f5a644574daba5724baa6d3c12709e5367e20e83929b271c7c9194d858b0a160c21a83c90036101a6bfc05b079935e601d81e899d701e43148417250a0fe205ac02301691586a0d8396854f0d941b181852d75091e28a93a6848b08e409e42438f9215c20fecd811baa38b40fe8e5d048609fc12084d904fe0d941b1963a8487090c2db803b06f6122c6f981cb03561ecc12382a7048a)))) (q (q (ReplayFast.packedGroup 6 0x1eac3d183b10a161e442e493791b05142e6d281e51b061e8c13c8181284e0c541ac446985720ce21d8c1e52c3e360a0f2c1e52d9e15fc6e087a30f621cbc0f297130afe3684728850b0b4a0ec43f68dbd0eca5c3c6d6803508d2123c2ae83948ecb5c4c6d0862b04da01dc2d284c71b5a00d420e84690ec91fb625e96de876315fc28581e52e2636847288dc5076236f4b6f84c11b5a11a474743b18a1615fc6e2841f0122067c0d381890762366c2e4845f0fda13440278db90ace15941d083dd1b6213746b48537171d1fb6285841f076215fc6cd85c903ca5c4c6d0862b04da39446ce85a52e1e36b401a84690fda4b7c35f96168aff142c1d881e52e2639442bf8dd3107a37ac6af8ddd2e42379c9d08df118c637ba6f8c5a50d8a4b14b5589089abf37a401a841f0c5609b403b85a507ae4b7c1c9887b0fe61524053483dae26374c315826d00ee1694b5c8ddd006a10746f483d70ec9191632285fc8aff142c0f2857f0f461ec4272872e8ecb4b7c3ae8e648abb18ac1368077083a00d42ae457f9c0e3944b89857f1c36384c01a8e1f083e16942b3856907ae12841c9887710e623ec3ed87651212388c9f98219107a58142eb8e15279237c2484c7670de11d9670980351c3e107c2d2857b0d7e20f46af82191c324fcc3628e588aff381c72885a5039a1d942bf857b0d7e357c7108e5927e608644848e9d1d365b644738603079e0f54b828e9292131afc6af857b0b4a00d420e883d1d9a1b34739938f1dae125446fc31d1e9d20f61eb95c12a560e4a3b2ce071ca21e8c3d8872f0c5607342d293f30432237c6af87651d36399c74f83812db25c1447383cf0c051d96315826d00ee169401a841d1d9e17442e985d70baa0fd470183d709420e4c96f8f4f10e221ec3b2876106ba4a5c3f98909049659ac41e892e91bf086431581cd0b4a5c4c3dc87b5036206b43d885650ad2163c2ca86d50dae102c00d934b1d3e3b3c2eb85d511bd3b3e1bd862b039a169446e87ed0fb6570476b4e9f9d36399c74e8e93070223741ea88e891bf37f495193408fdb107401a837b0c5609b40e688df11b64bbc3f688712c3a152c9474e218c5607342d28e9f06f638841fa8ecf09361b14a07928e9d3f18ac13681cd0b4a3a6c7338e9f0702107c3b386c525dd3a3e315826d083a00d42d292df072621ec3f985492c3938861bd84ad258a4b6c9474e078b965c8c71e4c63899a5c3a285c3b103ca39446e58ded2e363b4c63185a90a163a82631ce5103ca372c1d88ded2e363b4cb898e2118c6381c2b28569080618942c2850b1d4200d4747887107260e5420d849b1dbe13947714e8f839a4dd413394f08a1715942b484050036100c2c6934b1d6216147288c631c0e1eac3d1970f11224fe42458ee30f223b7c0f88ed90d8a086426e96571ad50ec60f28e510a1655141d88dcb1c0e3a3cb8d8ed29c0f159c2b485d70baa381a747ce8f2e2654cc2d581c90aca15a49ba862508053a3eb899533006616ac40c9261044204e4747537587024a5c46d93750d9a1b1418e8e7d271e3b8a631c3cf2e0a3ac41ea8ed887630ec46d24469ad960f4c6d843b1aa8a18ac03b81e52e26142ca9980331ca216ac0ec81c901220a042b285692e3610142018e41003616342c2934b1c6617541d8841f083a392c9fc8e2e87630e042b385650ad2319462f8c6308d20ec423393fcadb318ac94b88db1c1e1b34362831d1cbe4e3c75256b989925c3aaa2c1e52e263832a99c26f04d23882285d6cf03cb07946d2850b2a8a00cc72885ab039238dc72a826f2a66105c31480792dca5d1424584c909965c9aa99d697044254caaa2d5450aca5b62aa2ce510916132cb9480331c5e396472383d72dca39042d586c527be0b34a99c1391c55142e0f28da50a1654cc01a8e2eaa6713246eb93a98b964ea2285c50b1caa3694b698dd6a7ab54ac1ca4e658aca15642af848b02be0e5ca9980a68a1736940f28e510a1639942658e589ccb169471b8e591bae5bec025826727aa399471796b91c8d4f562e593ce9ccb105c31480790abb159443d88750fe61572285c50b1b4a07942b281850ab5142e3728e510b4a07946d296e509161324732850b04ce38bc71b8e471c82375c9ea83d70d8a012c43b887303d623ec3ed82190de2193c3034e658c5238da235c46b10e5142e71b81e51b4a132472896e50a5e38bc20b80790dca16949ea887110f621f43f98e411b6e0fec73280a70a1603040da9544ae4f0dfc40c882110f25c9c74d8ea51cce1b1446d57458aca208440e87f10abb23cc053865d02be1d742ae57438ad21162703ceb12792381a272c1850aca132c27257378c6a098ab72c4bf2dc137462eb85d51ba24f246ef56918dae5a429ead3d52d7310441eb8392ad23132cb5b54bf837e1f241b7931321594f5674e8eb91db63b3424d9726a74f54cc1c952c78aca131cb9b4ebb8ad2115275bc78d0e0d36762b385690bae17546ce93c91b613abe23483b10fad3a9e06081bd1cef52fc06b4e678ace15a42eb85d51bf64f247494e098a12141c9eb4e038ace15a470193c91d59381609c8e909bff159c2b48e0927923aca6afc5670aca5b920f2c1e510652a2e02693d490671e8c2bec7b10e5d0fd62b385690bae175470293c91d5d079672881e51bfe2244733857d1d3e104401a8e510b52) (q (ReplayFast.packedGroup 6 0x5686ad09170ab5b06e4ad6549d8f8e5272a53c1bb294d4c06aef9300a5ff0b2497f56ab8b5e5aaab31c5df2cc54f060de93c0a73b16dc9ce52a58a6e4a92b4bc0332d2d3a7e01b8e9e9aef16a46bb4dd18592374239cc3650e715a3e0e4968ead77175cb5d56b38b5e5acab29c3612ca5497e064925ea9f7030ca7d54b9829252e2a03c1bb29bd4efe0de94068a7314e49df574b8b6e5d2ab9cc26d2e71584625e9610ae9b1f541bb52bf89164afa187c125061d52060db9480a51f0dec947491f839a247a48bc1c9122d4cf6020933c876303dc1d855e7898a579a1dec451077949ce2b29272ae9700ec1c9574986a20d640a78338ae8f005c00c93bcae8b16dc257939cae7301dc315824aae5f14542045727a9860972b90c04b2e3b061408c571781c60462b8ac03f099a171c1ef83a2aaaf1c7caab57058bbe17843dd56b184360afcb5855f38b7a57cab6cc5bd25695ae62a996b8ad97020403e92a2ad8715c4aaf8432ad7311ccb505413a826559ab55c40f071d4cf611b933cad4305442945695834206640c456638c5e16e42d0565f8bce0f2202fc05f036510be060842ea6630db4998892e9dbf037476f5657acae0b14168919cacaf3f7c1638fa89f9f595c16382c51f9d595e7d282d123113fde7fb91b105a23ec27fbc2c7058a3fdaa21c2372885585e5e495f989fe2f32af4d39b24ba0852ae3d4f70575551e14e82d2aa8b18fc0468555081154ce060945ca7bf1a3c2d053c1817e55e49fb52b38f924aca9d0c0c10cfa10ca28ec08b0a3a10229cec03b2e394dd60408262a6831e843d48790a67f1f2c39752ef8aca551a976c7d32d854b1e29993f6a58b19f4b7652bf892612ac2548ea52dbe3a6a952c1451d5d496e27d93c1118215b276bc1b902cd3ae60de95b69d5f06e40b44e8d8aae062270dc2d1059237626bbc3d327d506c66ce837d033e069c2b285690be606c4b968d771d1a365476681e5006203dc96381891dae05945cd925b1d725c4c20296cf1c3601d476c81cd04da107c0538b9117163abc3f5525b8a0a10545c84e8d9d1a06c4763c5c7258e3b1a746cd9d1aee06c40cf81a70a5e3a3426e889103122e6c6b4c5670aca151c29b8d689737159c2b28b8f0a662e6a746c1b12e5a171c92d4d7783625cb42e38d9d1d1a35dc92dd7231d8535de2e396331d8e5ce42b3856509ba5c8c75a85051ad2104c2a28ec90f1635da763d7231d8d3a360d885c71d193b8e13b80b09d1b5c8c76241b18be606c46e24dfd89ba58026fac181010209cca9e4debaa5657020d8cdeb1bfa38bc2d48d9d0afe37d40d88e7301ba4ed41628e031bd106c66fa8e2f1bfa36742bf85a92e0e380c7668de901be4ed416581b11d19399e06e82c527693806185813c9bd738bc6fe8d9d0afe16a401c839510ee22f42808deb0fda367426e8e409bd738bc6fe8d9d0afe16a401c839510f6201c07b8df5035a159c0cf8565027a380c7718e0107124cfc92d80db276a0404733969b1bd538066fe8e2f007236742bf85a9072a21dc45e8e011c813b8e0af810101b6037c06e925b1dc639ba92dc5670aca496636a84889dc71b5c6d94edf806e4afc0f34deb9af605946f54e9f8596079a733c2c51c4d399611580729c6757a46524e218a0a597cb4a4e0187aa4e226ffd5c708dd374606e86c7254a59423dcc1c9122e4d4c48f41b180b208b41718dcd0b1e0adc17187b9036237426fecdfd1bfe380475284ab1d39380625984a91db537fe6ff8dfd09165b7c74d84a91d9937fe6fe849d09263a726fecdfd0916161c9ce8043073e0fa476284931d8537f6245839d07d23b1425584931d865b7c7654df981ce04626fbc5c724b536766ce8e329ba30ca414a4d9d8ad2159c9e48df49abf00f404080ae9087037c249810487eb173c2eb85d52e5e0fd46d288431bee367409c8df8908717cc2e785d70baa5c54b978d5e87eb175c2ea83f50b9e37f44218dd104564d5c70185871bfe0b3c1648df91c0237da421c2c5059637dc4218df89c0708acaf04d9d87ea17cc15f82c11b3938063da81b11bfa0b8c15c82b7003a0ca495182169bef159c2b48df687eb17542eb83f51c0517de2ba857b27be15d42bd85f72bf136762ae8dd09abf37f4421c22d00b237321fac5d70baa0fd47328dfe87eb0fd42ea85d70aea159c2b288431c02357cb6f84c10daa3674733848907ae5a82631c70106b1210e71083f51d3e17542eb857b0b9e0f1c6fe8e23045a01646e682d503e2398c6e880e10552210c9b88c631d9f00dc0824ea382721342710ce6707ae0fd474f8e210aea037c9da4d7d8306156a1fac5d50bae122c1fa8dff2dbe35f4700848f1ccd0fd62ea85d70922128c2558e0107ea5b946d24d7d891617542eb85f32dbe3804249848d03ca0fd4b198d7c9d3f17ccb8a4e8f80760f5c7514e83835a067c07b813c9bef398c9e48df69c03159c2b48e0127923aaa732c6e50f461ec42f9872e9bf3159c2b48e83279237e26bec5670ad235f2711c22d273d388609c8da49c3f16542c386749c3300ec7514dd18ace15a46e84e1581020982703c18124b137c62b385692d913716b8b8da49b43125420692ec9abf1314b704c639122369241ec2e3056d1d962e192b48abb36941d8c3b10aba060c13c80b28aff0f541e98e9c8abb07946c1450b839a1694b3143b183ca) (ReplayFast.packedGroup 6 0x43da220c26b1e1907be22081eeb0cb00e425993a4a8df09bca37582b8dc260aac31c5af26856186810826f1e31617ec2f986122760f44896586187aa0f5c890585fa26e44a41e99164b0bb40a486c826b22e1616e866826b2035433e80e826b219d6166892913307a6454ab75c7c52dd5513e3e3944f28c1615eaaf94f8b0ab14dc6b1585381da120ac28c1450a6e3b5ac27c7c706dd613678e912922864094208978b8b6e5e2ac25c5471e3d61263e386a0a87350e434f54418f8a5102c23c1bf0f9215cc9899586b08b5114a2f561584d25852c21c0f309a9535e44b88ce90bf559c42f94d6b08355bc2af580b82aa602abffd7ff306d550698695412b0160fe2a28570b07b06840d4808f24e951263db87b50c72099464280850365063e0c78324a41b15443c851f182a251b2798c1bd289103c679880f1241a107c20d91f0a893027c2a39448b077014c10058398c9a5732c1bc62f0cd960d629a8b80b06706fc2b958318a8e5722c17c66b0b4160b64878768afd708ec0338216a7cb1edc3da97eb27ca085a98ac7c92629364e34783bb1b2560ae0798486b0531f04b6158278032009c0575825a3e648d42079220b04703a42675821802e009405756478022591ac0fd69b057560760a197a2aa4b1524a92581b8b8219b2c0ccff320f60b148d6425584aa023ac0bc42b2f5532160449808990332143268c80b02b00ec01b8fc0b02714dc69343cd8bce0f32c08c64d23dd602ec05852cb01f1934a43580d8dae0ae2c05c52b08f6158abf5c0612fd546a68d49074b01318e41324d578a6e150c6ab580780460aeabffc5832ffd60165c285371a89211e4238864a16f175c85b580385020d0413257e78dae5f9ac00c1d503a20a02bffc5850d311c163829340afd71edc3d487b50f425faabfec33906a55fee31b8406aff301fc03e81b2af2f1edc3da828b051a5e5a970c7b70f6a5f84bd792e0afef004400980ce865703bc19582b4afeb18e413057f3853a552abf8c54718095fbe04481b2afdb179cba957eba736085abf4c3890706133abf3c30909a95f960ea81d714da5dcc51e42f385e6288abf1c5450a6a333abf0c63904bd530e00d80c929855a862a996a0aad707540e981d72ad55f7e6bf83eeafbb07dcad757db8f161c1abecc7a10f5e592abeac3a92faa15cabebc5df0c455f56aaf94b2afa706dc1b757d18f1219d223ec47d0dc55f3e2a094beaf9b163c2ca8698af97154498d57c98a8e319abe3c55709055f160a19362af8718bc33742f383a6075c1794e158c72385248ed5d90e8624743b65563ab72050cab157c18c5e19c29efc69327bd3f9e7f3848f1f895a8623c96a0af7f0bf4a754d938612364aa9bc31b2f7d246eaaf842c8613075c1c486e10b4108161849537040a246abdfc7a10f5e188439b57bd8e8e05242885745858a5d1223ac475270157167f795c51dd55eee18d96beaf730c0c495561b8f421ebcb0d5787824e5e1abdbc0cf03655ed60dc8acaa62b06fc98a44b98dde03f425c4f7f83ee3dfabd9c53f0a8231a2bd1d7a30ad95ec620f8f36af3b13dcbce84f0af5f0214130489da9722274a7d44eb8186047c27548118e8205143b6881102cd0c8e3a18322aa4b5494ae644eb87521c3427557ad909a0b7abd5d35909a910961c68424af531554a3e5579aaf215c2bd3c09f16915e96011801d019d04b609682f8af43150c2b65413aa4a1dc2274c11f09d14f0e2a49412a6db4db4a614ff7a78615c27bdcff71ef65e848405657acae41b47ba82c920695e8e9968eaeaf430b24168903caf3f1f042a0856e89d713ac219579d8252121abcdcfc11f920f4c7f657998a5614940aa9396a62b151c98a4fcf8f8a15ca7bdcff71ef53dce7e78f72af2f5d940d951b38baa53ba795c03b072d31c6638854518c13ca68d98f2d1e52103c795579582b6054c2435793825a0bdabc8c03b03cd5e3e3d08314af1700ecbc551a99fda0b148d4576d81de5db2bc6c1b712555e2eae9974aac2b00ccb35961524c14b4696883fa82db22fca5c416b82d6062c0b65789813e2ea2bc3c3a709ed5e0e1689782af0b1524ab3932d02d95e0e259939c90171f044055781897e584abbfc0610429419609981b29ee741947b982c920615df604180b0aef705340ab8356aef335943278d66aeef193c69557758c9e19446a9577382b60ce26aecd5d0cae3542bb8c06504250b9e03082e6aedf193c3288c0ca6db03149b6576583465d94148576d86560aeabb5c7a10f5e1cdabb4d06d058640d27fec2c91ff9220e374940e905320a444192fc85cf0b9c10a4c5d98ba193462b5767882e10c2a75c1bf29d54b6603f92d8aecb0cbc04494c2aec70cbc131482fae7220bc947536d81020a4221bc43701ca4db2a75c7c929d64fd2bb0c69708b15d7e119937caebb061c059575b8f421ebc397430f840a0c3abacc3e500b659625dacbb50c9a2ea262acc5318aa1934625536d8d324db4203575781d60ae2baacbb31816195c6104f8785923e1aba9c05b07910aae41f82aaad7b5af41c95751809607aaba7c14b01e957ae01995ea9b5700cc6d5540d86fe5032a9dd5d12a754b7e2d792dead8f169c37a533183764cc292dc53124b517de01d85f6921316b44844e8f8b523a3ab3bc40f2d8d47be29a91eeac1700dcb0556698cfe59daaefc5a92cd1))) (q (ReplayFast.packedGroup 6 0x1682cc7c3690d2a1eeacc6d3bd0d750f162f183c4b31700fc08c597582b265d2cacc03d32b1662638987d30e6d661e2ca8706b30b021c203598382a207040c45543aa861db2cc0c7510b420ff4295597f8ac656fa9c9c713272557beaf783eeb2fb171c1d180170b4165ee36a9380b2c30e1c2e09960b2f3187435d5977809a4f3acbac155005965ce3e8861f0f7663743a859718f421a2cbeb82390e6565be2f1963eb1eb63d42d0596d8d16631c3dd54ad8e9a14b23aac15b29591d463a887550b4165ae1338916b2d301341d1596781161022cb2c5e10e2e16821d2c4bb00860e92cb1c6310c661492cb0c6330b415b1e16796c6b2bf1f44c8748eb917a23aab43c2212d0d6536022994cb2bb060cb0c595b89660b440025619807a58626d7c0371b5d6566041802cb2af172c1d0595580860fac11c8072b2a7088474f595181d200b2ca7c713270165360c0944a85531b34154594b892a4e72ca4c62907f54a260279288b28f15249df5945a6ae650e2c1948c9ccb010402c8e64b2831bec37f93deb27f0d9c38a87bab27b1c243d782e103ea0a5a9a3c661268d64ee31a86749ceb023473a593380ca64cac9cc6130c121682c9bc7130e6107fe00a81feb26b005c01280b0a4bb497410b502fa05e0b441638fa29e833cdc7a083d31ec15e9e05097a6b26717bc1e459318e3613daab4c3312ad164be7c7934f21f540be7b882c9205d57eea7b82b6a56304e47c14ff58b6a57ea7eccff51f8a10347ec46dd8036031410a92b08db31b7436c87ba89f31c5c3dd86dd09f164b613f975cb2570314951563981ba0b14b1c59298d1a5b2ca895927846a4ab2aa0c29d2a81649609c8ff0b247061c97b59218da61b443dd591f87ae45a20b4c1b5013a05a2c8ec5c90e0d646e3a78338b23306ec06b59178fa24be2aa9c7c10a821bbc3a195530ad550be061942eb22b1a140fb892eb2271c4438785a0b2231f1c43787fd264160be331982eab7706ecadd5423837603043e3867d28454c461899310b21f1c4c397590d8c3a5afaaddd5bb01ad642e18d823ab2131c541875907853e0b7ac7dc60f31f55e763a687490f4e4cfc38086ff2f3a0efc99459058e221c3cc81d3d30d696406380933eb1ff1f14ad858fd87fe113ac7dc619265163e63e58790b1ef0f8ca1458f5804a1022c79c6fb267d63c60c4809103f963be38984f6918f12c496688c70a9d5bf62d988cb0d8e5bf2b9dc41d2e7563b68b4916f094244c2c57d8af2cbf597c110821f1ff563ae2f587bab1d35becb688790b1cf08cc0f858e58b960e8ac71c11102160da49e681b3029a5332c70d5d1005a4f3402c8296b1bf074c14c58dd802e007c03958db8376624a92cc4d924b21342c52c1bb06e14af601b81e701ff4af407f58718daa1202c37d8a530e261bac47d88f225645bc2598f9ab1b3160c2c6866eb1af01cc02a805b089962be88d98af203163568ae912d093a3e72c69d12b22b612747cd58d1809a0e7ac67c63b08056336318866e831f219c431884d10ae063c16f58cb8f521e7435a460b8c16185499458c98f3a1e9c39758c78c2618249944617a9ea53e4451883a8c1b183430b9328836306c4728549b8f8e526c1b958c58c3e04263e886ba8207010c03940058212001408158c38bc60f9431158c18c624d22b7cc7c503725be2a2bd4571e4149a61c29268b17f0a2cc3c58bd8f8a1f046a358bb8a8614c45c058b989665442c5bcf2104d24362c5ad12d1e4210448a35459837e5162c3ec5b730f9618e3219862a9671a14a5956978b625a5ab50c7512d415ea63a697a888eb1c5c23a57938e3e5e4abb8c5ef2ee162ce06f8804b163446c88683d3221d5baeb758fceacbf425c10d9028887710ecb2f45df8d4e177ac57c21d211162b6c568221043e4002c56d07504364302c55d11d221a107478958a9a15e086c82952698bce1682805c26f20153d7e9018f5f082248b286dd2691df6436c1348f22b14f087484c58a5b0de403625384a91f413c1e783826f04da4032783cf0704d63bca910c2251056219a7b4c63708053c3683f8f0d1ed13d467a89221082247ca978d0212a2244927f4d2f11f0612a42478fe8b14740948b2821d212562862dc8670b13f2df429b8d36b0f30164c3c48c7918e21d27a3c40d1e8d4f762d9803909664f7437c589d9e420874780589b88364492c47d88f1f4212b47c7588f896212bc89850f1a042454c10e908e88831104878543b8bd20842871c7c528761a82808d88f309d3c2e314862b21c53be677c826b1e153be677c826d202162669598be6b12f412c796826921cd3bee934826b21b536ae06e8daa88831104809826d1df562569598be8a1e343c47b1826920ed624ec47945eb12353ac5d3588fa88a6122b30c07b2cc1623624984a52485622e25584a309223f8ac44d3d12465621e2e197c0a7fb014c9fe55119af216dc01d9510a10316cc840588584d64322c41c0df093a4ed2c40cd7929825d2ac3fc5b522e961f62d785a920fd61ee2d585b10b6e4842c3cc5e9042561de2eb9875843a53ba9bbd3770b6a16dc89846f78d8e1bdac39c26b1f11435686a826b22cd61c68b484b31f3161be898912909563e3ac36c87110fa0fea05ac015016961ae36286f6b0d3455413590d2b0cf06e4bd145df8bbe43de2dc86229eff3dfc6764f0d84d2) (q (ReplayFast.packedGroup 6 0x3e827b7cfc720b539feb458e0e9cf745d4792826d21b937fe3ab83389b87094c9844af7853a5574ad5954a91bb175cb57400d883a003487d48a9af4e2bda43fc63b0a361022323c6133225160673a943108090ece28d98ce848f085498f805d2545025e01f8072801b107c04b800d048e548c1d995f31f610ece98284c90b7a46b2123c00d0766025c20f95230b02091c26483d5234d16062d28faf098e12ec7d98fad1f560f5400442478b4a2244c6884c9098646bc8d38009234100361d98097082e107c1e783e9232e3ea48c593f909922244b2285a30b0e46748cc824723264654004c4dd0baa0df424886c50c8e003400483b911021f6443f88fb11ce237432286f08767025c20b841f0b020fa420f8417012e0ecc2c0c58111520e6c8cb83b51f5122a67d283b5230d16068c78fa7076b1324c68439b9b0a10d41d08011002659741e4409787360fa41cd809707670f7c8c1439b883e105ccf1839b0026025c1d9848b006203dc04899570742171c454808d076a36148ce90352cae3be42c043b589160ed48188f730d8a09bc7fa48a98062665a2c0c6c51fe90ece1d983a10b0212ec8c291931b0a46322c0d9eb232d0ece1d984bb33ce465a1d9d18507ba464a04bd9e30916370c25d8dff012e0ecccab858111520fa48c948a9879e037c32383e92329191e36285d50b5a137423788a9114e1f6c4858e7e8b0357cc1f49198812f37fccf18dc309760e6c009848b039209bc168968f012e206440f88fb0b0224a47b7458186fa17541ea8647233d0ece6ff85ad33c6370c25d837d0736122c20b9037207240cc06f86c509ba02342379009115a57cc0e6862b0b02175481e40979bfe678c6e184bb06fa0e6c009848b03920b44b478819103e206c45388fb0fb639ec7b780df0d8a025c32383b308dd3dbe8c99281234539ee2d699ee8c8f16b4362864730d537fecf18dc3098e442a6e1c41f1bfe46bc2e38dc29bff107ccf1848b0b5a370c2e585bd207646b4168968f0baa207c40d88fb0fb6469c1ea8e7a876b461c263918887370e6c2c2862533c6122c20b841f1b86131c25d8dff231646548c9919d2be658a41ef863f0702037c2d686c52332460c86f83b49bff0e6c6e4c5852e450ed626e85d51bfd0e6e20b841f07360ed4b9199e4876b0e6c20f83b51b875c8c8cb43b581be0e6ccf1848b082e131c6e19723079e462c8ca919d2be60f7c20484072332460c28184270baa13741da999a9b8758a41cdd9e309160e0c20b841f0b16171c2de839b0732372401680511ede46448ce91b12e5e10242038d85234a140c21391892356037c1ea84dd1b853dbe1c199e30736162c6e4802d00a20e642de85cb082e107c7b799e52bd65a3c40c87d933da12ec8c791ad234e67ac20383d52ccd67b61cc85bd231a468c2038d85084e46148cf83d5123167ae8c78d85230d57aecf590369edf0e0ccf1839b0b1637240168051073216f42e385cb091603dc20b845f012e40cc81a8409080e361428184271edd025e06f838100620724168968f2bd6025c40c4dc9b3c60e642de85c70b96168c2c1848b0062105c20f99ed1b924634ccbd03323221b1413782d11fe9372600e80db01ee10242038503332e109c09483cb1ede67c48d291ab236246241ea85d509ba37227b7d03d207240c481b8f6f07aa175426e83b5876a22a2cf8c2d12d1e206440f881b114e23ec3ed999b2346467c8c283d533df175473d59ed897611ec204918eae5f4644b9791aeb3d740ecb979032b3d3171c38359e787ba461acf2d19723165cbc8c959e381ee107ca9199e333c90ed643f83b4b3cb0f3c9d4841f2be6565402183df232e40d48cc918333a216c42ea9657233a4bac40f881b11f61f6c73dce7b0df1678eaca8043232e4654ce884ab23394c4638a9310b3c3150c959545ba8b6034acefc1b90a6e4d544608510b30f1614cc3560f830a583aceec5152bcd676e1b2836306a55a6601c9698a9fb159ca7e59d9a9ee0af2cebc5870cd967562e08670b3a71364b9784d4ac4b1b1406f962482ab055423d8526b3a3131cca8c5c7279d06362e0971e81b300fcca840d381a6063406c59cf894a128c7d048b19162233ace6c0c12ba9672e29983f3338d672606094352741671e2b888c10a254a562079294ab1751840a1958ab38b0b2481658398f7e60e2ce1c5830b1e1c1aa1cd43927ed5fbe12e80852fdd67060fb80bf0cfe24bca5d80d6b37f0c3438a8736b37b1f14a7998fea97b06d4a5e59bb94c2297401642a981c20aa2cdcc7af30f20bdacdbc633081166d6308861b0b4166ce2cc858b0ce966c60ea90db13a14606cd698009f8f07648179181058a3f1a929c5af0b5216cc92950818b524202cd7c6510cae35d2cd6c5990b1619b2cd5c5970b1219b2c6fc1d531bd66a6aab97712f25669e34687baa1d3187c3e883110e6d3cf69de86b49e0f3c1c874905904d23cf2b49c5b12d265a5a300c5d70c0148fe13a96269fcf3f9c7f79207093a48fa7f3cfe70952124c8ff44eb8d0a13aacd2c30103ee4222cd1c62b0cb966865c685491acd655e0279956b33f073403b87d6a7fb072c9fe599d8b965c8aa09c3ed08a94b8e04092e2a07f1f04a094f6f9ede40fc81b80df093e666e3628470b333170cb16599782aa03d2ccac54903725552cc9d8ff2626613acc8c7030dfa) (ReplayFast.packedGroup 6 0x1f9e05080d282db190c77d40d182da29dc44e850d14de1f9c048814701a229cc4f4894f005600840138019278214cccdd489d8fce02440688a73129e051c4f4852f27811f9e0688a73129e051c4f4889d0a5e4f044a7816d14ee0e243f38a6f24e622d23f3c94f1182140c0a389e901a229cc4a7816d14ee29842ad87e7068a28fa460c16d14ee155c45aca61013e260a44ec0d114e605b453b8383071214347a18a6f0c8623042988a670e02133a068c02b0042009c00c99bb02da29dc0a389e9129e02fc992852f037a22745329a0924de11440d18a59341e15b44699277139e22d453385571306027c06849cf870e0e24a5648b582da29dc1c6878d0916156c0b68a770b3600ac2c4838300320d340c28e1d141249fc7b7489d929e4c9429792a502da29dc0a389e9116a273c537889d068628fa4e7c16d14ee19a40de852f028e00ac013859707060e1c1c4875524e615441328a3f1306299c04f82810f1a5c847f4981c916b253c0de814713d20e1c1c489cf0142537ccfb87f5047e226c51f94fb11694c96d0992a582da29dc0138019015e0d34058416d82da1f044a781bd0ae2234c93b814724e227a20b6c16d130614bc29a9a10a4df0e141c399fc9183051c4f4867f0d06253a29cc54903721f0427d8539118215ba0b6c16d0c8629842a6838707121f040dc894f013e525c2b88a3f119e1d549959a0c82db06e43e08a610a9a057c3ae8027070600641c38389129e02bc07885710abe233c3aa932b02da28fa7a6c1db20553d0e1c1838701e2298279cc0c114d706f4a084a2788b2408249cc3ed08b5225605690da8ed30ba410a4683837a438a340d41d2549051e97681468387070cad345d9a20a45bc16390268a1b0e1c1c494ec885f027c0da8383070a0e1c1c485471e623d347ac8f391e865e8c3e083f309ba123c55f8ab915621c4cacb43abaace202c341435d8a9215044c74147828e1a34a35416d813e51320a3d46b004200640a3861d0c3e01ca0a3d46b342a14bc4a781bd02da29dc3e08571119e243c1c48387028e29bc3aa8a3f0fa2573432193e082db0e241c3814714de1d5451f835d0aca6854297894f037a23bc532946b01820da43e692730e9a15444c187bb14ce050cc9f8713144e29ac27d811f280215b20a3da150a5e253c0de88ef14ca2984a3580c112720de428183f302da190c44a84230842028404a809b139e19a453b85590f8256dc3a0848b119a233cce5889b117e243c0a3842f086214343b485d90d021b142d9881510f21f841d58394912b225444c889b11a65c34218416d91de299453083f3342a14bc4a781bd28d603041c1838702da3d5c22a9a190ae22334467889b117e685c44b84312972273c9378797147e29dc9928345130568663de861d27c1685e4778a6507e6226c45f843129721e5c51f93250682260a0b6c94f037a23bc530946b004e006405880af02da4be4a0993e0b42b23bc5328a61004e00641c39a13015e67ec537853307e645120b6c53311de29943de8571068223340b68a3eb4270e0c1c39502b42367ec5375a0f871213f4ca78a6ab41b4a945375579812255e2d05c09f2af151ae530894f11de29945398383070e11643e2946b0c865482bf4c7012fd123be34b9a0a916b1d5453743a9875223bc27e88b4b4170e141c380cd089d68261c283870d16113ad03d23b2406126c9255a05870a0e246d35a0387060e2491d9203093a3faad00c23f33ed67fe3e495b526274c4cc5259fd8d16111acfdc1512a9d67e61c1838701e22a3acfbd5b3297653d2950c0cd254167d62c1858f0c123cf2cf9c61d32bd67c61899452b3df193487159eda44e5532ac8c1c12b2167ae01e94288fab07143ea830b06ed679e0a499c69a3f2ddc68f885f1a016796a3b954d2d91678e3a69901090d677eca79359275566fe02094288f071e0c3bb87bab08361042b1599b8b82599accbc6d9090d17ae2f5871f2c7d65b618593bab1a3436c4ce5237a59e062212ac15704a947ce8f9923709663f6ac59c1b90a6e3fdac3ec5330a8e14fc5cb54878a9206e4a43587b8bd61c4cb1f580b8c7a0cc413256898a8a14fc60b502f871a0f624dbc9b70a7e26c27b7d02f1edd0efe1c283bf2d12437abdbc62f0c621eeabd3c07f015d5cbebfc97b6acf7160cb3d52818b6e4a02b57c5c12d171b543835667a716168431a92a2abd71c54ade55d38f961cdaad5d56906ea1eeaacdc0712ee1557e829906f093a3de2a23c2cb0952386223bc47727f304a486f53e78e6e4c7e3e58706a6131b542435059b0f661f482c85a520ad4aae37d86ff0b414a0601d95d30729493e3e999bea37b0704c71813ca36b066c09e51b1a36a12448de4ff984e25d7a7f7d1b11fde129c7fc51b1895212cc92751af80e24fca8d3c2332bc146960388bbea33f061c955519dab36158a8ccd80b0abd462e31a918aa32f09d4ac44dc38b2a370a8cac5d7214d464e2079234a3231b54cb0518f8f3e1ebc35d518d892662ca8c5d73704be021414b4e198b6e38628c4d30321fd0f3634583cca30b1c4c39b5183a2ae453c2539124a1bf1c4c27a503d828a677a81dc0c109fa511caaf98fea06706e429b85709f8f3f1c99f42778c6a09dc9ba50098f9665b27e3d9410dfe4d327d9d991321d3ebe9f38004825b1c7c0964fad87d201ca7b9d10b058a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b2214c7150e650de63a087c30ed90d7603c8411006616dc134862d072e59fc43842ad836a558a154c385071240dc26e903083c3435481241df834e1eea070c03b0b6e0de2001c56f0706038400181df03c2411c8db85b7007610a20f0c1e107060e247518a1083c304e41c1838906ba680c24c84af23f5077e0ef81e1207e07840018139276628420f0c00301c215bc1c18389208e46dc8e491d70b6e00ec366849b0dea4e94489882303c221020efc0e103be445a0f0c2191ebd077e09c8f9907121e3444e872b03be4564001856f070616441c29129226e4594aef8d77314621c4711883f05aa0aa20efc1cf0ade0e2483786cd0559000e070829b046e0e0c1c2800303be076c0f082c5058e15842cf89a70f1a3f047db8fc9113a1cac7f683d327aa58122cfd9251f05158600182c5046e07840ef80e106ba04e4214c383070e0e248db91c92386474c931837886bb0e0c1c383891f8213447ea8fe11fd6141424a835c86f310342b0888e80070e242b7906f0d9a038482381cf00060ab483c82c91c390ab62b78a89070a41741c390670706414c11b82670b12165c1bc89a70f1a3de439590751df616a42ea8d7710e221cc46d87db0c5217f4b719076800715bc544838920de0e1c8338de90706414c11b82670b12009c2cb8e4520e629cc206888f06ba22ac00184cf111a41dcb1e878b20261c8c394866f232e55a4cd340e18ade08dc13380270b2e0e0c1c383890852167c16082bf1ef2414c833906f20f22a2407086cd134e41cc539840d111e22bc4558003108a223483b963d2026465c1318147063a0bf415649a7899629da2cfc59f043215bc11b80210b121644812822122ca453c46283ed25165672420c5b72f21167e537856f070a0e248129159226e16dcaef979122ca206441f82a905aa0b5c84982310b3d10a61c182c3085221042cf82d51412269c8944a09871245624d3c5b30d8e269a420c84105861b1c2b78383071262a42d9909305ae086c83789a785522114489969c908310a416189a6885321041618383070a0e2410c8a0923ca47ec9028231215e0b5c21482a89413086442082c30d8e15bc2d98a0909361bd44858913107e208c15482d72f2240041189074941308642b783850712486c837923d007608c40f390bb10320b5c41288c090831b9417d88278be61cd22b7c23704ce162400c927e8853210441388c0846f0e0c8948237070e450a11bc56f046e162400c971e846f15bc11b85af0b5236da11bc56f07060e148b38429141208dcc2f44298c523fc403c8411006a15bc2c4801907264b7c438887b10ea1f6443e87f311e60fe4ca480a5014e4ba43a08145036a1efc94c8385071208ac89b91591c86424c21492fc9b6f510c9264889911236da504ca090add3fc62b7858926f23c727f4c383070a617a2b7c56f079e008400c80730636445c2b78383070a617c2b78a6f0b3600ac1c29025226e16dc01d8f5f043208c493090931032014c2ee882504020b5416b82b922053d7e1e78f51804200640394efba0ba0f4c83a4a6f870644a24e9c5b72e010d76553850d33f60d74558456f804e0e0c1c3856f13a629bc77d8f51240648b4207924904fe544a7a8d9fb07060e24299853f154e3cde08984d09df729bc0c389d2913b166c2c4848b0e0e2272537c9d30ade16242cb8383070e262c532878f0cea0d1c0688383070e262c29793ae93a715bc1c1838713a629bcc138a651df60e241c184d5027204d426785890b2e0e1c3c7866d0d620ddc506ca0d06a53bee1c183871ea129be2b78027003202bc1c18387131629943c7856293a715bc2cd8383070e274cc13898b14cf5adc5324a0d8eaa157a4e9c389070615bc4e98a0d09a12996acc8a6723da105c79b4a43a5da0342506c78d070e0e247f4855e93a7009c1c18019070e132c057898b9ebe29bc8f684151e6d15be812859b00560e0c1c489d3141a3fc44c58a650dca43942458a4309a203dc2b7813915320d241a1878b01a20aec77d4a438dca262c1c383890f1a2a642af99950eaa1d0c52150e5931628342cd802b0b12006454781190e0e03f42a1878d1fd529967f88a0d07060e2453290e502721352872c02b00322a3c08c889ca07f04e444e4ff193a60d3454c834114861d0c1a380d1037e3fc437295550a5e14d4cfd8a929fe3274c1a380d1069a2a6450683830712299417d97cf297e4fb45474efb87063bec8db82bf22fd3beebc5974b060621d477d91d511e65aca7f4c7551edf4bb41a9456f83720e0c1c383890a921f04cca903f240648ec91688110ade1b240018471119e4cac0a04a658b3600ac1c183871ede0b3415f91ab2462482415d974b063a0ca44388a6521e53dbe2cd802b07060e1c7c191b705765d2c18e832910e24a5c7b74f83a2f20b1c8eb4f6fa3864dec8724f4ba59214927a1c31305713bee1c391c302723f5270ec1391ef12a26015838300320e2424593a32abe04640c2907294ef00ac00c971c94cf103c5334a73870e0e24833850520dd29be206841b1e95299e20e8f4a94cb4a5c9bd4a6189aa1e342684a598e2a43a251fc4111e3928262c48019253127be2db926093d327bc4778a88939f44a4207914293071e9c3ce8732929f1414b1e48c18bba60ea03dc07b0c5a61b245ac5970ce122761c183891f0648247f8849d2481) (ReplayFast.packedGroup 6 0x14ac2968551272d166e0eb81d50eb20ce22cbc017063606a49c9942931dd164618c83528b1325244a6894712ca252caeb895c87131a2c3e881af0ad210e41c493490d7515be0dc854734150e2618c874d0eb20d4a1c1c0030352031c06580d902790c5e78b9123083a452211bc7c72ddd03462dc866c800703440018236804f54ccc2740198b660e52001c2670006162400c869b1169000e068800304ce009c2cb831704c60ca4881431781a20e220a3c1bd29c100ae18b861f047500863e893e080330e0c2cd802b05720344001802100320c6c8bc40218fce00841c18591042a3d444228a3700420e0c2c882150fce3d4406888450ade17ccd028ab700060064aa5884f109620b4431822503ee27f448181468adf03442b798a2908b03442b7861d31451f9e1c189ab128200640689a05137608dc001954b10a226cc3fd87e6885f14fc95943878fa2592a1c1c3130032034488b401981a210bc1c1801912a2258c30f8fe9070d00660688027003208dc058884501423c72422ca4303760344422935d2b6925464a880d133fe290a4a8c69b12ce2552477c5432f890e1e1c18071148625440dd80d10f9215cc4ca88d314f649dc477886f13d50e0e010801900e6267c30e82fb01a200842c480270b2e0e0c2c88019070e08dc2b7990d0e6a099c38a8215016262b44d98a652fa2262a4cfc0d1046e269c4a089c1037a1f144088995133e23bc4da49a781a215bc812822122ca0fb48a7499b8fa2187c3984995818239da4c8c09d047e3c0a4c7c86f297624ba429c85310352616362849b1fe925f693c886e92f302747ac4975814256ca4b8d16d252a45124b5c86d3149259e0688589004e165c1c18387046e099c338951314c9256e34586b49247155c26b488da1964064135911c902306f4cde4561a19640641348f128a1f06f49ae450d8d0a5f52217c267046d0e262b781e0870b60b446740d1b40a0342154c2ff2fb9034628784fd09f60aa44d3859b005616241c18019070e0e241c28985131e01c426784d10ac24a644b586e501ee25d44cd842f028e03444b893cb06324c444bc82b905fe07dc853909d2146429485080e11ffd10be1c38389037e5ee418188672dce21244ca82d30eaa0a6c4be93ab053a25e21c2c50f09fa269c1c183890a1a14dc491888d099e134437280f710222a1428689a707120e0c44684cf0dca134407b88110a6e051476b932b119e248c154802700320e144ad8ac30c3a0fbc4b38451015e2a642178aa292b74fdc4b348118a6e06e43e08810911b143429b89230372143c27e84fb14fe22345448aaf30222a3a491c5610a1e13ec27e8a7f00e226e43e589a71c960aa42cd802b0b12006408c8a112532248c3a789c513220ae41898715327e643439b867912b62abc2f996ec938b269c1c28389138a13747f182c520e127167e582c520bd26464d383850712468426e9186924728442cd802b057629249d58a2d023e1c34aae829d132115864d397e88a1b06e428685610f92290a286c50f09f6269c1c183870712133c55387550a1a1494524888d13060c6418980d11422575c51645618a1e13ec4d385610a1a1c0455345618dca143c27e89a70b3616241c1838707121c1c26880f70ac21d54aa7852512464e3c09f873b0a924eac5428a1f14aa28ec038829d023e1c344e2832513230bfcbd6885a8ac306e42878abf2f0a4f0c04886430ac22a4a491c0f70dca0e1c1c487552a9e14949c7813f0e764eac76b8809101e215c491876d143e2954aad8a3a8a1f0aa44d38383070e0e244c8850f154a133c26886e501ee284c0dc8701157215243e0881115661d54526938f2ac64eac14e8a308a1f122c1548991005600642a18119134e0e0c1c489d68553269c1c1838933f629dc1548ab3154a14c428789d7a4ae3f0c24991fc8a1f29dc4d382a913d201c4cfd8ab3154a14c42878a311376284c17f8139134e0e0c1c491cb091e46e2287c07113764c449e5814714260c0c95942a9934e29dc2cd802b0b12165c28784fb055213f40c093ab06261c5453f99f9057664341a283410cdd143e0e099f109f60aa653b859b005600842c48591003228b427e8a7f00e208544dc850f068a0d3452482bb14224a644eb829d03b60aa2287ca77134e13f453f99fb154e22342878a898f8214d44d38383070a18741f7895b08a206f48f78a9b0c860304abc99f88a1f29dc54789a733f62a9c446853509fa29fc03889b90b120e0c1c38aaf3356143cac9864d21860c649bc907d0436476a540c67d312529de4d3838307123cda539c48d1f7d29be80c978b221928268d884a7091e47424fac1a1027927a655284ff1501269e97680d1115f14bca6448ab8f8656ea44ec1911e61223e3e386a2908b030405f89e88ac30e0c1c28389108a223c2b0841711563cd2422c3850712227442284111eba13747a248ab89ba3cba2b0c383070a0e1c1c48560911f1074207888e913b0e0c1c2838923fe13748f3488f870a0e1c1c48f3f09ba3d22446c4fb15611fe646980c10ff1143e06887c9037e2abc9aa88cd11a6226c45f9277120222344478a9b28f2143a447c0d1037e2abc9aa88d324ee23bc4fa927112b522361f98a9b11de27d44ad95db082e501a422c385070e0e2491584dd2431167e0a298b28ac347ac26e91e28a1f144c287879709ba)) (q (ReplayFast.packedGroup 6 0x574414887af0cf21ea40d181a92ad628d41ad82fb2d8201c4bac98ef15060ea455a435b8f920d6c9fa92b310d614bc451843308620e9c1f884f70a562ad455d870d023e382218fc31f0a210c864f581d303aa4da454f431f837a27aca6495872a6629142cd8a9d0a6e14d44c6834515410b6e3fd938c85b30d7c0eb81d303aa1f1c0dd90ff21a6423c18f832105b20b6c9eb4a1f83a607549b448ff8a22074c0ea936911fd284ec8d834e93671f0cc5248ffa5da1444ae887af2ad607540e98291017223fc4b08a71146a1f2418095ba91ff1f140e881d321e217cc0eb85112ba21ea40ea829103460ce43d7956b017219e44f59021211e1a8cbac821b11fe542c4d995bb109a29a451e8a232fe62812508c0c12b7526ce28889eb12ae26cc4a649ffa06a41141608f7493f71524a6449f9a152477410e904a93ef17ec11b40278376009a4f8c7430a760fcca4749ed83762a024f5c0cd0d2e637a4f3d801336125be1f184f6928b16642c5867103a20754c9a90da8a2327b497689e70a22532429785470a7e14cc4b789f123e227e2495c67d30911446c9a8945304224ac28849e98c866002288c9ff12de4bb4288492b925619a4c0049e5a65621941b649e38cd26084c004945928a0d3450989fe93c318749ca494593d64bb495989e6925724ac4a2834d12dd251697689e713d24efc4a2492ba5da27fc495896f0a23278428889f90b360d4a288d2ed13ce06dc5088865121e21ac430880f10ce21344f281d3028a14f43a0837902ce1444164845f2622653c4f1954b13ed24ae49589eb93c2279697689e703a60bf498889e2925727fc4fd92ed13ce279450f892a93cb27ac1a089e50e864bb44f387c710ca243c509876e943f06ec4a243798a7a0de2509c54513d9284697689e703ae074c49582fb05fa4eec4f149fd8a8e53224f5c64d13d927a62a389ec90970bfc425459b82b6166a4e2c69105312706389950b024e071418c813d007e50a24bec97d2b6926ee157833893731794118939e936b000c38087a731f64cfa4d9c1bf0cfa08da4d5c08325a9269e35486b13241267e81284932045262e2eb85ab043a180a4b3c5b70b5240a2322c1cb0bae191446d44438072110a416c82d1f3d258e7cc99cf1f3525464d889bf0c9a270a416d171213240ac88487df843a582a371c7110be1165e01c80df08871f7c1ca438980060c6418d80cb018e06bc0d481a30ad21f4434583890886163c2c3859d0e1e1b64c9094f70dc64ca43a894cd01ea1d4c016882d0ab201bc2cb482d8336068c0c480ab06a1165e08184d48887000c1c4868b0fa2033418980cb0636083c18c82fb018e06bc0cd81a30ad2110c2cb8451087a10e44168951022663740398103002a00f40c4852f0aa6122426a872b0e461c0c3dd85f10b421d5c9598cb11a3633b468e8af71a01254600187d106260c6c107831905f6066c0d1895112ce53340398015007a4e5c0c4852f2566346468b8d1b12c613ec533496794f2295c2178a7c92c734645f38f7f19152546a1294830d6920b618d810306360c640d7819b034604e40398015007a0624416855309121354395985e92831f0ca688372905b14bc3e882fb12821eec416877b2d6e156498392b312a2348c69a84fd14c9254627f8a651a5632ccaa98d0292831c94c2f482d80061f443dd872f0ef6182430999730ab1165e34587d10d76000c34580cb035e15a439293490c3a182430983cb088e18eccb998f488870c6c0d4939331ba110a2c8d14122a210348924443800606a4c77843d08860c4cca793030fa215a40d7868b0e261eec9c9838906320c6c17d80cb018e066c0d186bb299a1caca2199390c626554c6b803d1eae06242979657256632ca1c4c1a9071263bc21e85690d161f440d7994f0db21c4c18c82fb017216442cb895314ba1ce63e495ba8b2f000c3e88569035e1a2c3dd86bb327218c435c4591818e0e2497b868b035215a40d798ef087a164422187130b2e6104a8145979eae1e0ca8145918fa257cc35d43898d16032c18d85690712165c22884391282164441687390abe01cc021803d2a051ce600187d106361ce4388870f31ba640a416c5911282165c22883890d16032c2b480030fa20c6418d82fb31ba04e40398015008620b4c828738905b157c92c882d171a2e1c5bc84ff29d520b64a892b333c266822c8c9410b2e114434587d1035e15a42c887bb00061c3c38883190636637441693d306a51646189868b1282165c21e8451019a032c18d820f0f4e17c42c88003063606bc2b498dd1f8d25466938d2b16f2348c29c8d249283165c345831905f606bc2b487252692510c4a0895106a6255600187530eae64e24a8c2fb0632165c392944312821abcc10980106b1250600186af035e15a480481d53042436cc0099b112da4c544e648b58bba4ff2427c2c71fe92116253849123f91f9e25184a1091a48022cbc3890d16032c06381af0ad2165c9a4861d0c120f2c223863b0811165e345810887130e242cb87e7108a1d642c8484b909a5fca422c0030712165c3f3868b0fa20c640d781a30ad214b49a487bb0db21c44416934706b120b63e886b48fcf000c34587d10636032c0d781a30ad21d34295852d26921eec2a886d90e221c4c9e993970d66005422880728b2f0e240d180290b3a165c2cd85910e9a) (q (ReplayFast.packedGroup 6 0xd2c1a2834d14e229444ee9587047e0a1250ac961153e28545608a4914e216262c494c894930b641a4833f13ba294404e9a00942b55fc2a4809d29922774538833b1432202c5284861815e6002360c2d90d0a25cc0da8a1d06c20d641a98a0504ce0c742cd87c329022854435886310ca1d0429e94d310c2228c99788e1121e1db42d69475296653d42ed86c11491419e0e881d33216637282fd8a5208f21ac3fd886ea07f50fc4a55037834a0674c7850358b825f6a818c5bb0e0d404e66284fb1985018e2dc866e80bf018c02f50098c32183c2d050058f8a518a800c09f264d3ffe0a287c931653ff655b81889fef3a8c0c44ff1811a18fc1304fed81aa1e54a8087f49fd3032c0164fe3ab7a6404380934919164d027e5c1450372671a771c0811dc53f2611a93449f8f012405843b7ad060eda7dfc0df08e13ede30989550ea20572199c33306a53ece3df864d2ac923063d787a10e6120a625f93988c0f1514cf74605905223022bac6070aea18127d6c5e731d5000e00191bc9f07000cb334f7f8006666a7bdc00325553de6001982e9ebf000ccfa4f5d80065542323c0030c8d370e0018dc29eb3000c7d940d9800603627a8c00333693d2600199909e7f000ccbe4f3d8006656279bc00333011d4600187509e6b000ccb24f2f80063cf278bc00332e93bee001998c9daf000cc704ea380065432306c0030c1939de00198fa9c87000cbce4e1d8006631a704c0033225374600198e29b6f000cca0460b8006182a6c9c0033271346e00193469a03000cc1e4ced80064f7a645c0032cc52bde001953a9587000ca664abf800655ca55cc00327152ade00195269567000ca024ab180064bea557c00327792a9e001934c953b000c98b4a3380064ca2515c00324e919de0018676805b000c01645a1800616824a9c0e50b023da4c95483f80064adc31e999086f30aac36581d103a662bc81698a3095620fa155c2ab06f120fe09c8f6c86f307440e998af107e04e41bc483f83a2074cc5781391ef90aae0e881d3314620fc36582d903ae0aac0fb895303ae074481490171ba240b24a9c037043a441c97f917285570b640eb81d103a607547fd9097210e421484d80370d8e0374b28884f121608fc155483f81ee1b2c0eb81d1153a3dec10e882db38a405a365c1d103a662bc16c83730f1a04e4c5186cb204e3fec7b681f7094a1c041898a2a8d9707440e998af314604e41b9878d105a122c41f86cb06f120b60e881d3315e04e41b9878b03ae20b42d88953154e421c5198f7c954f07440e998af0272075c10e8379220e28ce01b963892a707440e981d530ba09ac10e90848d97075c10e91070d9645aa41fc1d703a2074c8438ffb212a3df4365c2c5094a283a1bccf6d043a3e721b9c58b0b3a1cac383848b05f61b9416c831325da04e41b981f706f228e451196e71466166c2a98a2133061d0c048895312810dce0eb81d103a6075484290871ff6425c7be80dd006e16ac1628105140a28743ff92bb0f8620fc40f83730d9607a4432826b2e152a961a1834d12f52a8e01b884e86f3288c1a9831d06f1213e363884e953b075c0e881d315364014162909e9537075c0e881d305a23ff24f0c7d113c12a6637785410ed9231e0b288c683bf06940ef4a5d8372297252bc58714ad23be0dc88ee908b128c42240e1892a038254ac67f111d2a4e0218fac93cf07444f34a918e9a4832547c1bf33252a262d59686823b0474c834a858182646252ad79714a913ae27e84ea9377054c4dd49ef807627ba541c7c930652a062db908094ff16acca94a7d8376613a53dc22b328929e638798f294ef1f24c5e439b87ba0e6a027c04f31c929a6001828305b24f32533c1b91fed29763e0952494af163cbf34a558c724b82526c6931b25143627e850c94930734a064a4386be55d251dc4ab311928de2f493e4946306dcac049eb93d629d2517d869204128b616c8a01047e271a0a4c1492a7d24be0dd87f524ee4cbc434892f0f2a0dba0a3c7c5028d274604f89d092ef02844c348358cfe1f149ad88350d4115362a685351325249639d87410e865f921bcca3906f225dc4928a2990da52021bcc97714420de42cd8a3292a71f0c16c94a712a5287e0a8855328d927ae2a28a5c93d300d4b0e454d8a9a14f454849538a8a254a47fc1d703a665b244ac09113d116260128599080e2a5429985470a8a2aec4cb97a91581144609398ee88671f1433e94212b650ea613381d1004a075400b88948643137c4ae4315933a533c4d842d985b214444f58a1f08b10b6647f851105b20c5218fc53729910c560eb81d303aa57449b48291127e1ebc33c87a10f52258405c81a3035255ac19c831503a207544a681bf063e250c869902104d6624a18fc94d037e252c4a4832112ca251c2c482fd256614d42a0831e864306fc1af834d128e24f417e829d02864accaba85430a6e257418fc9592ade257a16cc8ff0a22075c0e981d52ba20a443d787a9034655ac19c82d9135a26a419089a285b3144416c95d10f5e55ac3d0831f062a288a1adc4f7145d0c7e28895d103a6075416c831f03ae1ea414881a3067228f45028321853a43fa18fd78f2ba10b660de88ff0a2227ac0e981d5063e0c84ac395332ba20a443d78679017255ac16c8a2886430c8450f89bf018206f44f581d303aa) (ReplayFast.packedGroup 6 0x1a8c94e890511fa1c2426f9653265e046c16e8286855717cc2d285d507aa0aac95388e911e10c8e07c81bd00561f1434d82d903a2075440894f30ae2141c2988509064602441ad84591df10d6e1d382d90cfe0d840eb81d32cd21a84a8389050e12137cb29811b05bb0b7417c835a864706f416c80bf0f8a19fc1b095b30866204c3fa889f0be6138499788e105560a1c16e8604838f03e4015816b05b64e84a2882d9017e1f1433f81c7107624149ad82872bb61a8c2eb85f30b4a0c8cb1e83211116204413587db07aa0de430143238826105c9e04321b3464a0cb1e42db85b22a84531834906960cfc4ea898d297a29120e3c2d9037a02fca3440f982d600ac3e282d912ae259407c894d06960d2419f893d1286252c4a381b9028608fca7a883b11aa203c45196531f9e40cc47794b3023613844af8959074e25740c5c47309e503e60b5896512ae0b64015867f2992561c0df989310d6218c43488a3265e2404a7c94f5152a0fc420985a513d624f407c8537129658f411f887d250d05ae01587c505b219fc1b081c712ae05aca6498472b0e06fcc4985410a6a1d84435886312b2257c47088a30e1252cc1d384df2b2e25720b5c2d9129a05ac49e956711a6240496989430316251c405894a838f00ac3e282d90cfe02fc0de8997286e071c16c8549050b02fc53541c78c9e0b6433f80bf0f8a071c142946705b202fc0de943505b202fc14282d910764d6ca2893a1017e19fc14385d70be6192c0de86070f8a265453583d50a8214d4155963d11d2222a142c1bd28d1071e4c68a63068e27520cac1bd02db02fca2e416b85b20d1c19e903f128505064a2894281f70b6405f867f01f504b67d08f8b058e3db207dd8db112a575207cc15f05b2074401281d5002e25941a1833f015a250c4a6816d293900ae015812d01f605ac13382d9017e06f40ca828501f20d2419d8a01148a294c34285492ace60a446688cf265e226c99594f9028255fca178093013224dc16c81c700a61f84418937b29e903e60de82d9017e0d8449d8a63147a1a142cd834314da29d436081450a6e559c3e0892501f247ba142d4c90a92151c29b8a410b360d0c55e419592f62a942cd833b133226042a694c882d70b6407d80bf025a00ac0b5819512da26043e494cf130d06560de82d9032a0b6c04e94df24ee234c43495672b0e29d451e874f2fc9065629b8195299227320b4d32b02d105ae012802b002e02b407d812d03a207540de816b12da25ec2cd833f132626640b691ee82d706f416c828505b60274a6f87f50fee49dc44d932b11a6559c1908a4514a6293ccfb94f9145a0fc40b58547148105ae3a68eaf02d604fc07e852b0aa2291a190c59b067e2af216dc9cb0b36276a142c1bd05b202fc1b081450a6e06544e589d5126a0cfc34289df138e559c3e091ef0e8203e6c1488b9119a3f2cc59862911c21bb407c4195837a0b6404e868129bd03ee096802b05b20d8449e89571266252c0dc80c30d0a166c4af81450a6e062c4a18195067e25944a395670f8247bc3a09829117223347e598b30caa192447080f98dd22a6c1fb80fb01f2176c9fe4195a99225320c5c59b12be14dc0a2833b068625344b289470f924acc45c82cf316504b601582d906c204b4142893d12ae06e40a1818b01862534c239587299221ac29785490a6e150c451819512ca257c4ac94f9296613843a683f128f62572142c12d0056009400b82850692218432182db0fee49dc995890f11a60c844cc89870e861f042a2876e8643050cab39831152d0b6e0de927105b10a1618e802b06a604b401589e30509062e1a4894710162592096c12d00560b6449e8957128606e40a1823f0c2e53d41f8883b106e2354451965310b252cca6587930e761d1c2b8857312be14bc2a184e10a4a2564239895c825b00940158017015a0a1409682d903aa26344c889d4825b0c741a782d9025a25b40c5883b285e52bc4ce81f70641062e3fd89d12b6504b616c823f33ee02744bb402b85b216241a3833d069600ac4b289df14a62a8411f99f701422a5a015c589067a0d1c142818b067a0d1c16c81d703a2074c16d8a0113960c8c525812d144200ac4d681f703b63fea191c33d068e0b6c522859d005200942cc84db0f360c8c39d8741149e101ca3e8e5d0aa64e5a3cdc70d11fe2882191c2d90d0a1f040de836111c21fd49c642db837a1d0c16d89d529122a1a16dc7430f820b641b081d703a2074c34282db1076238ca7a823f0646276409689c9322a00ac4ce43238e1a0c8647f89c885b706f416d418b85b20d840eb81d312ae250c4a589470d0a1f043a1823f29ea20ec41b883911aa228c42c879b29660c8ca65829d031625242b9812d0641162616c858912ae253434287c9308e561ca64886b10c614bc45194f929660fc44f589650a8214d44ac895f02a2166c293894b08e60c84aec49eb85b20d141a697a91296250ca2c895e8b1316244cb82d914c629d41a2834d147a273411f861729ea0fc441b97a910b2524c536499792c20b622c4c2d90b12258682395868b13298c3e081bd0eba1fe44f58570850b258450a899705b22a7c3428361050a2b043e0858914e20d1c19e89dd14a228643a1823f29ea20ec41b883911aa228c487879b2b623ae4a598a990e12137c55d83a71556565c55a428585b2)))) (q (q (ReplayFast.packedGroup 6 0x15a422a94951d111d86274852f034e51b43b0876b807a5a9c03947618a5e069ca3681130aca192c3da87a30ace07fc92c95f307d21aea384cd270a6a34aa376cc0d0a6a3022324c1ad033e0bec324834b2a0a1b2a342c01b00e5192617d864b08a61ec42b286490d021bb42988d2305fa0c0c67c868518091bb617d87b10aca349c17e830319f63024342c99b2622187c0fa81b08d03333c2988ccc8c930bec0d6819f2a0913a6324864b08a613a43408b9b0f621c04ade8685070e0bec5bc8709170d192632584530f6215940af86490a6e35a427486ed1a4e1c04ade838705f6353c384c4fd29d51bb62b2845302be13a432487b10d091ba61638dda8d97114c2b286a08d8315946f38ddd1b423782350c6a10a8214c46b646a19ace14d46b14685863256f2340c4530aca19563248b950a6a2e42325d7431c79192629b85491ad9185e22985650bb75f8c669459b9daa0b446f345998a0a12646b145898aca36d46de8da11b5914262848dcf1b360b1c6d445099c363a041628dee89d3114c2b284e189c2150cc2a44e1972214c45c6446d8b2a161c33844538ad213a4270846d08a624e475a445389c213a42b48415081a166422985890a111666206846d2be614961f68e9888db13842748e37081a11b4ba18e9888db13a42368525078e3aa2292c5690b3111b629284e11c6e13a42b4846d0b330fa4229446d882a1e8c3d88d8f0eca54a41e7848b1d8a1cbc0d88dc52e5a3b0c28280df09ba11b497e45258a4a13862b285692d9e1384201452589d25d0c28445078b8619c2274c4e90a0e15a42b284031c6d13a62b485650a0e100c20a8413081a14942cc859b0d5e13a4b6c8ea08b371ed43d186b90b13162474c45998a4a103420a87b50f461ad42b4858908aa3a622c4c5690eca11546c745258a4a10341f48e2e8a4b10343da87a30b123a62283c7b50f46141c2928599082a103474c8d8f0b121d922ccc5070c66149475a458987d61aea292c5070c66149471b454d80225a9a292cdc9081a38ba283c7a309c213a428485070a4a3afc2068ea08a4b10642098e948a133b242098eb48a0f16142cc859527e23cba274c4e91b2e105475f44e9883e104c6c644e18b0a16342b285692e364cd420284e10026006c1d0970f26960f3c2748507083e362c6cc8d8f1b2216b41f38e5100123652283c4e10a5e365c76483e703ca03dc26944e989c214bc0cf81a7099a06242748ed91b963b4c6cb8eb109ba05945cd44e9883e5c8c6c744e189c23a8420f8d8889c3106420d8d9687ef1c4438787af1a36573a1d4c3130e2a4c4439b85e529190d8638684e885bb022409d906483a3151495941c78b7e3f220a0c0c701962afa03dc40f00f65d2a056c3d7071e21dc43988fb0fb64a32015d3030ea9005e0158947028200ac01281d5002e071c4e38a1d03a2281419f834b145a25cc056809d1e0507463e489c705b202fca678a0a838f00ac0a08a1d038e28641a48a05069a25cc16e8a0a838f0d344f1414180560504c9a875d336607440ea90db138d05060a082d9017e00ac50583232afa28141a38972828300ac4a340f9813a55ea015c1c731ba050401580f908a20d821bcc45132f1071e0e380f886e7107c89743238a8a532216ec7c705b2027ca5340fb8e261cca07cc0fb02820b640eb93ab129203e419181f705ba0c6c49f432381f2075c0e8832286c3075c0e8835ba1fe455c1639020862b3bbc78882c71e4903ee0a081d703a2074c97693ab01f203ec18d990b05ba17cc18a832385ae442c1669016862b0b645119911146903ee0a092ed01f2075c9d582d9017e0c8c0fb8a23146a06ec18a867f01f6560c80895d504da2722191c2d9017e26bc4df81bb062a19fc07d958320225754136899c81f3075c0e881d301f10c5618182fd13510bce3e395ba85bb075c0e8816ba23e406416390f8828305040b581c780561a2c30f98c508a2419a0b5d2ed0282007c00b816b0d961874039416b927e26bc372816b13861f0cc528865121e071c321876b0e821d0c4de859b1359071e16c94a7012202fcc00831482d7532438089b682830b640e881d50282071c3c582dd02d626fc49f89af0f8e529c07d809131a105ae16e82d903ae074c36585f30e561c849dd816b146a252417981bd0cfe0c0c11b42dd8282071c3c5834906960ea44ce86cb0e5623fc0b589c8838f050416c81d703a6071c36583730be64eec0b58a35129228e433f87bf0d46241c43698a525da288a0e3c2d90b1616644df893f138619fc0e3866f133a50fc32783a9135a636c19e89ae838f24fc16c89bf0cfe270c4d889512a1e636c4b48347135d05062ce81d703a2162c0a08707038e01c4089845d05b9071e0a081c685bb43fc81082c51f29071e97681c682831e343c58141075260844f3980112da250c16dc09f309505061a6878b028225144ee4141869a0d2c0a087c505b219fcc9a894513ce0b6c4e64141869a050216dd4c931b6107ca5342ab838251b408989f4850f1f1435141c7b04246041ac416b85b2074ca9a40f9a10e3fec163909a80570b6407c811b12c200aa08dc1bd017e50d2015c02b02d603e416d81bd05b21f1433f94512742071c191811b21c65104283850906b5046e16c80bf14d6141c2988509037a0b6405f87c5132a0e9c3e282d90cfe0d840eb81d30556) (q (ReplayFast.packedGroup 6 0x1eac708869b2ad915f60cf8e51076235dc43d882300720f4411784dd0afe06c42d4804f1daa379cc3293dd0d864baca438fae836339440c78e4b0fda06c42be8de68aff39441d8822f09ba067c1c5818f1c96157495f8d7710e61f6c41987ed0362469cb5d8e8a8ad3063c7258d910fda5c1c6cc96511b0d0fd60cf838b257e00e42d4804f031e392c2b2855f02be3eba1d8c19f0ad239441eb85a91b3a0fd475483b10afa377cba1855d0d3600e41ca88730fb617f21fac5691ca236740cf85a907ae37c41f183f50afa37941e3855c8afb067c027821d1c3115a62b497591d5214262b494128763067c1c5818f1c960ec42478508845f067c1e8857d009e063c2b387b1198a2c2c1178ce30afe64322cdc059046252122bec04f0ace15a466b44e9833e0e2c0c78e4b0762123c95f87ed09d10fd60cf838b031e392c1d8848f0fda3b0a0cfc3f52be61e8c0cf857c87eb3a740cf804f031e1e8c2b387b107ea13f4399857f86320bec9598cb88a4b163c2c3862287eb067c3d187b10e660fd402782fb063232c40c792b287eb067c3d187b10a4a1cba117c18f1e7106b62ee88da833f063c72581ad033e1594374822f1b120fd409e84cb1af90fd60c78e4b0fda1ba474d804f234e04e46ee8e9d1b5a037c95f80371d9e4aec40f872b0b3508be0c78e4b0fda1ba474d83f5099636b406f8031091615fc1c0804f035a067c09e8105234e1ffc95d8ddd114e207c0e487d7045e166e72881b1043a2452117c05111d2122c0c78e4b0fda1ba474d85692eb23a4c6fe8053045d0fd61fa81e50dd23a740c78e4b0fda3a6c2b497591d26137402785670a4a336427f901287eb013c3748e9d257e159c0c78e4b0fda3a6c2b483f52eb23a4c26e8cd887eb1ba474e8e51106e0fd40d8804f0f461ec439b8453234e37722bfc07900ee1fda285c76f30c914263f68eaa878f013c0c78e4b31063b0c3f697071d96071c73543b1831e392c95f83b11d4a373c24796e51da90ec695f818f1c96129c2488dad2dca3a6a0e3c5b31f0d013e45c83c7038e369402783b10ace159472c8e471c4e12acb6d8e4107021b1411994431ff207c4a1396d71ca238bc6c18e55083a14241fa850b1c19142643886cb1c5d08be72f822f1bf50f1e45c81391b4a1424027856901ee166c1e3857f2eb257cc26a864909ba3acc1688dde8c93013c284859b0926159c45c8895031e4acc18c8d348aff013c41943c7809e3b6c1688de8809f22e40c78e4b0fda23f41e3804f0dd21cac72881b107ea15fc6f38ddd093a00e42d4839510e61f6c324457fa34e22e2027c3c7031e392c3c683b1079e15fc26385c7009e1c1c36b8dd88aff22e42bf88370e56394241bc3cf07ae20da2bfc3c71172469c6f444e584de1074bc543c78afe38bc0c78e4b11fe39442bf8925036208742d583f50f1a13943f683b1098e171c1e387070c061b5c4738e6f1ce620e43ec8810924b063c72583cf106e192e26396088aff23fc728838b124a0f3c2bf83d70c952496723838b11fe06c472885ab11fa00dc95f839510e61f6c4c549078b82203a47fc72b117123f60c78e4b09ca3692474c18f1c96131c74e48e5891e4a02117c22f2d3d14260c78e4b08be1fb4b72850891c3008c13148b9912a38aa1d8c3b11d060ec41628dd707620b248d38e588dd3063c76343b19b4a22541d886e90272510c6ed46e9858e063c72584e5112a38121d8c18f1c96139444a83b102721ba47484895912a0bec3d187b10e65225617d81ad033e225409e489f84da5cea44ac18f09ca392a445ccbb0a6a32fa432c0dd05820412430c87d114e3882360c0dd0d81216613599a28f3716dc165879a9077179431141c7838e0ec22fec3f50bf920e66d882c51cc520de2bf85670ad25b2474946498c92180a409c0391f5d204626e92fc901f18d43c582750cdd202e0198ff48a1315942b385092db6166c6de46f78b6a0b1c37b47f79d2a5c4c709476f8d8a1b1c3b78de68f57159c2b28e7d2db63b4a3cdcf2b298221023b7d7071bb11d8616496fc8d9f008c24446cb8b5200e41cb46c1ad324b32340cb710a6e33fa325cdf11d59192610e8dd68c2f21042db94c11e5513a60f28d9088a700dcc3a41a78b664f8c795418f834e114c2b284e906820d1c1a687090d9635ac30b81bf031e35b468795d719f606b40cf8113062604f20c7c1a709d20d3436581ad033e063c17d9504831f14d40d384e9069a114c2b283470e1235ac30b81bf0f920d046888747031e33f41b7886310ae4c3414d93aa831f1c3417e829d031e0dba2ccc6cf11c91626c098b78834f114c29787ab0f46159427487610d421a04324876f034e5c3c9d4879b1bc21e44b6f88911bce16646cd41a78aca114c3b081a70a5e13a434086490ede067c32592ad0b120624b7086c11bba379c6bd9713092a374cb678c6104da37b23b7c76f0a6231940ed8c088edf31840ed8c048b1315942b493350302159c2b287f70a121dbcb6d85888fef06b40cf872b02791dbe22985670aca1424b6d86c10b360b443b7464b8c9215942298761034e14bc27486a10d02192c2b3819f0ad21fdc0c48da5266a4dbc0ff84830d820b44b78878b0b361dbe2cc8ec08c9313a4324876f0c951fde07b81e50302360a3cdc19f034e54a454581888ec313a4324864b0ec21dbe03887b50f46) (ReplayFast.packedGroup 6 0xce25cacb95106d3726704872e945b08ec02c8a2c9b8b1524c1a4a2d84765afc3d98a2c9b831e2c2e08dbd91d219ba6cdc63d1b3536e607589b69b6b1d64bb94db191d21d6a6d6c5c90e6936a63e686b49b4b38241c34da18b8224c43834d9d8d0e3d24bec4d9b8662097a6ccc6d9272d097612e825f0026161493f4d9780c2083a6cac5670f451c763bd871c9b231e9c19682f49b1f0da414992a300ba360a6c6c05d04292a5e00d8a969b17553422c4d898f961b2a6c3c68d05060b641b487d11c120f1a6c1c567042935f63a985a0952f004454b4d7ba9fa1c6c2d04d778a922d8a6b6c1910add35ae2ca82629ad335a482683d520ad35a61eb83d120c1358e346828305b20da43328a509abb528c19c8a9b8eae168223ec75108f91c763c383c68e331c7438c85a084b30a0c16c836904b20cbc54d4d578ea23c5c2954d1185060b6434a86911a1f3d24bad4cfd8f960a0c16c87230fee3dea67dc63b078d338e7f7920699b31c8c39483c699af4c0c6d348fd838223f2667d07520a60f4c82e4cc5807a3b8a65cd18b0525317631a85a0973b0cbc1a74b9b865e0224b9b4b95865e06ca5c8c7790f0a0f1a585c085019d1e963d287b70d692b3633a87490b412b066ab8b88957b38243984abb814602845664ab780e24df255ad76b2b9d2aae47487830ce92a9e0459232954b2304ae747698bda1da2550ca510cdd0bb60fa8df30bfa0bb447485a0953f650c0f64a9b945606ca54bc01d1dad2a1e3d3879d0e6129d64ec8f7494e312a42214a6d859657f2531c1c12525288633287cd12621dcc5104a538baa2902528ce090a15293e3e5873294971df43d54a49889e1162523cfc72f825b2a522c22d291929062d496bc947b04ec09987b0947304ec09981b2946b562416ec08505b928c63e8976b0d7528b630f87d1270a29642b3821694471ec40584a218ace168250ed6bf0e6a17047044a198b8219d250acea30365282e073802c93a305143a09542905b27444164a058b8e1304b454a0185960b3c816419f833e3d224f5c2cb2041279e3d8802c93cb28ac40149e3a05a49948ba49dfb0c245524eec08b0365276e78b852893b30b2c167906c93ab1eb429549d185a23dca4e6d0cf2279272e2da80372da92726acf911c938f3d240f249c38c524b424dfc08b010e1af24decf19204209a486949b78bfa0ae200fc01d003e006c3048fb6933326644db8f4504d243aa4dbc26b04de3c22290c52103bd26c6910836e935f1d4429549ad86ca25541e349a9a04a3e64162910290c3037c0b2803110c21ffc08349a7a6b25194b6d499d86321f4c399499b93360b2c15f8fa893373ed4162917693333bd4831826d201d265e0ab815300592656399870f0571264e27e8cb893231a2cbeb495d808a04bc09a87b112ba02bc0b7857c931b16e4b164981afda61624bdd8572acd25dea3b933b2b3524be18081f7125d25ce1b381250365259618987150f96574c399860f0c3218847bd850b0d220ea24b0c0c708b5257e194935892bb005c3d88045158602ba4acc1270279255e2db8f2a92a329a414c406180c201740d9494f81e61b846d9494d897a61c24a5c5a724f925262db8e66928f16cc9f548cb8966232c9b38018928b132cb094943881a253a49fc2fd27e924f604481b29277101462e8c5a92730b44c5c4405aeea357202fc407080a18ec294404f809e017a49bc04f1f590b7602782dc926b013c7fe4933809e3f8a498c04f134d20fe027883e924b013cafd48ff809e5cba47ec04f246d23a602797b69173013cccb4895809e56423c1c04f0f0520e602795aa8007013c0014837809e5fba419c04f33b11fde027998e8fdb013cc2944f9809e13e23ddc04f2b8d1ed60278dd08f63013cbfc46d9809e1b623d5c04f32411e8e027925c8edf013ca1e46e9809e6302365c04f327d1b0e02797168d7b013c9674655809e57a2324c04f2e0917f602794f681db013c076457f809e2ada2bec04f27fd0a3e027828e82f3013c0bc4569809e24c22b3c04f2735159602793008abb013c9a4450b809e2a9a284c04f256d13a602792ca87eb013c98543c9809e1af2071c04f01c50f1e02787ba8367013c0d943b1836e2794518422f83825a5409e41e59c121cca0d8c04f00be0f220cfc04f0c7220fa0c7cb9d0ca9013e0d8804f079e08ba027c1b1033e013c1d88ec507da39442d483c71d9a620c0c78e4b1b8207942ae8d951bd2060c27443c78362063c72596e51b82067c0c78e4b0fda5c1c76d81c71ce50ec60d8822f9d763b120d8c1b10a120ec411784dd1d860ec40cf83d1031e392c3f696e52e0e3b2c73581c71b7106c61d8819f07a2063c72587b50f4639440d8850b2dca36941e383f50aca5d0c33486b4878f063c725850b2dca36940cf8e510b520ec41e883c68acb063c72585670aca0fd405981ff2f8d142e0d8857f033e39442d483b1045e13741e8838b009e063c7258de7007613a40af81831b4a4afc7d744e9833e013c0c78e4b0aca156c059848b04ce54420d8c3b1045e13740c78e4b036236940f296e51b2106c60cf83b107a208bc26e857f09d206c4728804f1aee21dc47d85690afa5c1c2fe850b1bdd17f60cf83b11aee21ec41183d1009e544497582691cb2067c1d88d7710e61f6c43b88fb0b5208bc26e83d1009e4f74b2885fd0eba))) (q (ReplayFast.packedGroup 6 0x450420b9154a33f3c648a0841522a13ba601d8ee8a30f4344068518187a243f28bcc4352cba5d4a8a5c3e3149143a687494ff1e453de653c8f78a28b19ac76250e9881e43a2879d9ed2b1d43ae9cb93b0a1d3105c78a50e5a2523c7420e91668d8312cc36050d5a8624e44950477d80761df2868c58d0b0a188a744c0351d113ba601980371dd12a8e551939d072e40b4b3a9016a19f629c81550c39372489c1f750bb9fe2436a857c495248142a67be908b093a4242853d10d1f1a127488a50a5b1da429489484ad22c53b163e58ec4a14b129c251912a933f267c7b650a3b39e258c255916ea143384c5c8509fa12a45ac10e9026a13b16e4311858d3141420e37498a0a0ef41dc89650819e2a00c47c7477d806a3bba338c5c10efa19c283ed12521fe455c4658f94a0f34084c409124a0ef422c10e901aa0eb232c80b50738b2a675a752c48b1d4941a62358fb4a09f3e7481482c5220d3bf6898914b08223c92235c5a908d60e5277bcb63290e334a779cef71dfa415420a8ef29dfb10342088efc9def3bdc827841b20d141c66d88332a07f1c8c4748f48947f450c51f9128814f5874053807921a126b63e889ac92cb0d9c4b246c185921b027e5c5371f9512e62a584b88b2f12742cb4a998f822a621c1c19b07053ece3a4903e9f07005c7c14f7f802e3dfa004c3d500111ed60e087b49ee709cc8cf4d638cbe358a6cec6891b3936e60d58db892ef17bc4bb48cb8072232a42cc5b110b114ee29d8fb2938352bc4e04f5daba23d726e1c5851b85390e73b8e428ec312cc3b0489f806a227a52bc59514ad3be60258f729d873be471446df8dbe3b0a837c1b926e541b601d95a8a0cf0f7ca154b9b84ea2e6a832c3e532dd418e28a84bb0b0a10240118587090d4186194858704e21614c038262a0bb005c016504d8cca197c00b85a08acf07d42b346458b4a19121dfc3bf31dd40fe3d399e290730d8c41c5015893e5892004c5a70011404e3d799709cff09b473f500f84de5a4a374c62f0dd1402e7c6910d203224e488f4ffd83ee4cc27fad4eb1895114e2eb84529fc7199c00b8d1b155e17c27efd1252282104478c4fc9a03644bc1378f149f8f3db47cf826f1dcd3ede99b92349f6b3e3c80d82c521f51d5e00b87568113021404486bc9f5f44a47cc9025127245a27d6c4d509b2154c2444fa9a262406c1688f8e954744c487d901b15463e3a4ecc9d92b951a1600986849f0f10648a847199a5615245bc42f18e32074c17844218842535c2b84f7590e20e527a9d2231ea610448fa4f739c2e161c94c4f5f9e32449420e91549e8b0ca414048298ac6157c28c84d48a5b14b441489ae9e731b6427a4f2b84e25ff2787c5c72e451e9630f86690f493c261fb96be9e0b0d0c1324f039d4206ca77fc0ef03653be66f9821b1ba93bd6729841d1b013bc63e8873288d3008c0ab84689dcb049ca8587b309f13b8e1eb91069db7187c71046778cee13d23abcaaf0ead38863e68f5f0d6a1a1c7104ed98112099276ad449050103b607688b89da715142a38b84870b1f041c28570957b151429f8d3a954b5d642884a218e26574a460c61f11825b043d28a211da51e96b6087cd0f4a2a92460c7cd0d76230435b4aa5a9b63d7c55285691ef528860fa8df30f9a199432f8a21157923063c588c09da7546c11d4d7b9af60f1a766ce1d0ab93b2e3e88f5e905b03dc4164ec98d1a50ea763ce09267d3b167048dc90ee60f1a761c32d056d3b066208c4d334a30a275fc06104253aee7b6821d1ef93ae619687ba9b6305446d84eb58a2e1562759c1f718553ac6af984d89b6306940ef814f1b61284e50983589d5f56fc2428db49d5b07d410885679be6159a638d7b318e13aae3ce87a90d6527560d289d49d5362ecc4f48618932218259dc5330a8e2cea752c48527613a8678b99669d3b008c9194e9b847e432274cc2b92e913a56c238d229d2707dca1744e1b0fa1382748ce91166a14fc59c4e918a865fc227cc4f932621682745c5a908d60e3a744c0391dc90d560478ea302ae0d52742c68d30f1248678c912522ae3e5487f892122a13a0ec4e8eee9d0338244d64e7da04244948a78f95222639bca234e73a26644941e8914e9cdf4084847821b222539ae1b281b29ccf522c7fd4e6384d609bc7874e5f859a386272cca2b005a038c09e4e558c7a097a45ac37d1169300e5f48c032dea2eea5eccbc917ce0bf45ec4e519dfe09b480a4bfd97fa13ec5fd4e4bb08e2fd2723cd811ca609bc6ea4e41b342381271ed8971c7a09b48054e3d9de209ac7824e37a992345a717d85b225d1b7636e825e9c57155c26c4e1384ce589c7094e278ef218c433a4e219ef65d6a6a7cd4f192a345ca2c8d0c9c371f343328efa9c27382cac68d809c2316a42d2912e9c1b00e47b64e05a566348a6fdc5b130fd29d6788800d2211276653a89d9059a3f7a38cc71905e937c60e2974c9bdf1c64a544ded835246d26f4c1a925520a5a04bc19b0352032404b813c9bcf00f40394de581125d8a3abc6410b411d4e3ab8753201137862d985b730c6420a54dc3390ea62a6a6efc083089d203e31a8e85101e377670487850e6519c647486709bb7103491745bf8b7e4de26ecc7af0f421cca6ebc0d903fa03b26e9c5e3326137461b283c71afb0fd46be4dcf8f6606ac27b4dcb8ea6) (q (ReplayFast.packedGroup 6 0x5ccb096b5105a06bc524537985ca0cb41e35373a25a4a04814526986ca0ad28dec05b07c610ea6f1c27d04ce4d7409c831b2dae46f42f480172676378c90ccdf31c9e08746ea51bd8bd2099cb6b91d6a28b44b47ce9173038e441a6f1c01726764774716848b2502378a7bcd12d2036114c7c7433386a60d941994e05a4323e623f6ce2d1c8a0f5c727427d84fa0f3c22e85e9a29e46f4892427d8fda45143358267002e04e418d85e91ef21a14ba086e30d26117491990f104fa4cda3f6c017228a19ac53c85e907de3de43718ced08b1120e00a803f0905156e2ad87ed09c2634c702427d84ce16447ef878904fa475a932c22d32154516331866b002e45143db9264a28b49a422e8017228949a6331866b07c629e400b9269228b38ec8a2535d87c61172199c1b306660f1a244c4cf26ba122259ccbbf182a2ce45728bed0cfe06d4808402b80560ada702d5031c094d76c1184d8a1c71e5c871429194d20a42845cffb2a22422a907cbbf15ca2fb49078c14a69b50c473a92a0a697275cc699159092a44a26adcd5b1a322c8c2a293bea6932efc5f68c152b062b929a3c0a9015600b299dd67b105a47722f4c1f51be6198c33585e91ef11c667698718935f4e64b6e858f135d4cde810978b22493bf68a8989b1e3128fe84096c5147e62d477e81070b4e4aec9b8887712220e54b2890faa66b123489353319a220a4a994c4d53192527a60bcc1718094c9e53492a2a64b021c919531faee2083ca1d805d089d3fa60638fe88be31e842f852bfb1125b3274ec481272e3a74bcc4bbd8cfe19f45de4cc98a3a4afa63fcc7f19922c149078cb0a60319fca4d5243803216cc9ed520f83764c7a857ca810b6a16ac9094845803a37323f3c8450fce42bc2569300a15f1f9c8579208908b681c422920f091e490a98fc67f20214c5e6528c83179a337458481f70f8a59a298ac09f01a54c2e319996681df03bc15c4f0386d2116478192a0a603125c8fd4f038c6610e478152d1a4ba158a32dd2d10cb537be2c1858d0b1e385c6f7495b92b61ada45ac6cd1169256e4ad8454a5ff11449c352fb80365cda07cc1bd01f106c63a38fca809f013c0d981b1018e00b2385c70b17dd1d561b28d990ea924f6042893ca5d75ebc5ca4f678f6254f255dc0e70f7522a67b38abb11510f161e283cb0036032ccdb929e8c1b183497a52e9955e1ae2970c01d019e35a2952c71125494afe21c81b2a0a74a7c82980cb07950cde19b92be8147028c59a809d15c14b563e88017135a1eea6efc07d1bbd2b6e7cf8f8904da3b9a52ecac515da297456d52d38c565a92968d2db07254b3e04381b2a5971d3c1a752c9968e027c57a522b8f1e51ca79ccbe9166a302479ac537256502be3d880ae982748ac8864bfd9ba6168479a8f3897f3304c5fe49cf939e459a5dac68d1eb9214e5da8bb2860f0c1c42981e693db2b7c5f38bf913da2ffa8a4c5bd279d10362069148a57f18f43ad51778ace3afa6bdc183016513e60938d7b09f21ebccbd9268a08b41148bb4bdb97b62fb417e8bcca56f049caab99310429301e60384fb180920fe0ea883e982713f427f8c1282f3075402280812c1a28ac0bc52aba1d20d3a41fc83f25054aa638793aca54f19242d040a381460284562529d8d2e4a72952c713079548b6207922ca53b033414c42478bca091a945d92f22614a1e31c863d0a11203e0ea880e8df35ddc69446f38df215dc37951c78a6a56dc53588cd032222fca0c5045a38e0b1c82252838e4e1c8428587ab206113c6961922709e213cc2f6977e825766a41079771042204acc98526f8586405a92bcd69057545febb79754a0a733b4223451f8a3e134a539cfc120a60b148bf49d7a4ae275c2528a729ea71ca43d5926e9e8f351c29a8d428c0b13743024f339ea63d1c799527f91d2034212ac255005949d69598c4ca4df1d6c66c52659ef2179c76251458cc6451260bcc1706462fb27a3c41b1e8d49760bf8177036549668a983d52265146626c851909a949367c48f6d04d63e7a733ce67213135760a98d5ca47b05f40b981b2a46f0aecbe687baa4574a0480c4eff80724fa26b4c0eb1dfd333e6b48ccea4471c5439752218b06163c98f4521a9d62f1a076c52101d943f67c882c121f9486ea3293589cd7603436b80ef81de03ac73582b6a4330b448124a01940240647c682d1223d146628c8488a41b33ec20452059f1a447c16490f8a40340748118dfd202d080e2eb820286e7480478a837322554806900841908363c8a900d16d083a3c7a874c32921b50c5e87483168bd317a476247318f961cc26d6c041281236b49ab51ffa22e44348fec4a91f1947d680c8f8d058a43e28f8d7cd0f5533ee31b8cfaa177099c85d51e980866742840d081007200d47734f339e6610548f44a0194023db48f5c2cd1f41479e16290fe9ce3262c2d58e7093d727ac7ca51e5896633328f1cab9337140fe81f9028a3bb661cc0d51d7a24a40848ab89391f291fde3fb82e7051d475610e909aa3a31dd4c6451c98d96360a427c84f210d470e3808734a37b0f5c8a951b781ce610a241c483276146d67ca82d122ad46c631e863919b146ae10e8f7d058a421a81fcf9d05a245ca551c3670e2a23a2416c729207d1a969bb8aa3025b20b409646718ce61f2c338872e89f31a9427c51a19e32) (ReplayFast.packedGroup 6 0x427a51fd04d1e0528d60688a351d5e138237ec64330de483c335c78f09b100ae068802b2eb60424339402b81a219cc51f83e300de01a409d813901a20c64a3f98c906260f3c34d87d108a2159437e8e8b30de387ca3f801706a20d64335815f1fee3bcc0158558947f0f8c288813901a20c64a3f831305f60f3c24584d909aa14bc98186fd0ce659f470f869b08a24e7c1a883590cd6057c7d680db1de662540968a3e9de710fc0969145210241dc23588130baa3e42745d86f182d391e2a08aec9bbb50cc6c6829293774e04bef48618272378a1e6c3cd0d751bf609d809103fa4e8a335c63301ca100c919875908d119563218655124a04b498b465586d2363c65c8b9b0ca90efe70c90751ed90cce2548f9485573c648a08f9510c2454214ad18325e10346038801706660aac2dc80d10f16198c6ee40d185560ccc1e783eb00d201bc1f6861d25da16e413f827504f6099c00b80d12c5a60dc3188d01052a39bc6f74295852a166a155c01705561e2c331866b1d8d0aae4dd86fd06661cd42e0806f00d20efc13f827b04ce005cb1691dd1d16391c85782ab031e4542745c3cf1bdf3f7c99b49bb86661cd4bb583bf0b8201bc13f8275002e58b468091dd002e11648a5819b028204f237ec33304f61bf46dd429580064c9c1a989bb052936ee8a990210442444a6d2c7af25451bf6034833304f662bc1df82750df935b66b68f309aff52346f795dc8dfb59ec22c943104250efe19980170cc2287214ac365052a08540d1819b0352163c19c926b02790cce19983bf0cdb1cac33643bf8c3a0cce1df827f002e0ccc37e827d0cda22440e091dd098e4cec0d281888dfb04e46d28667077e005c6dd918f0dfa670cb5787d127021aecaf7868b1afd1bf63e886fd1df536ee6d28661077e0ccc1a0834704fe09ec00b86b10d523a2c6d096af1c8a0fa47169219182e12a42478dba9d171c8c1898f490dfa36c4a3685531ea61d6c1b48ead07c61b8a1dfc66921550cce1df827d0b863a2c00b983726760c643918729033a0cca745c66d077f005c33386611b4a3a2c09980690fa20efc77d86bb0dfa0f34af74e8b9b4a199c34d827f04f6190c1e780170d621aa4228831906261c8c1a9930706ca3744b668da1078e173c245873b0dbe04e41f4818f0abe3a2ca818ef69d1760647458ee920d13a2e82a8ef31d15369600b8da4a1571e2c336433383560cca7bbc48f1eed17c63cf85f099cb1c242998d448bb7176cbf1853319c92cfe2a28547167d02260448abe9b4b199c3308da49d733ae4666854119a53ae629f854519bd3a062998b809c8f131c3c491dc9abb175c2ea90ab091e42d263fc6131d0123061f191788f4b1e94460479d8f3a3ae2014c0291ab9017602e8c7e9c27384c7234ecb8b263b2a6e1c0171b854c2e31c930a9417075c50553c383aa31721aac01b06a94f062ef8a509baf00a46eb452d8ea214b2516c61f14594ef60da9490876f0df41db4e818fa23a0251ad6271469291e2e18a4693a314f44e84981879e2602176c1d705d93ae63d48eb89c37386c35b53b391f61bca4d7c9af0b0e4e6208bc0f30dc24e52087c117021e00b29d6cb4716aa2a3c56340ad8b4e129c0564449aa9a5ebc2244f03802e0f8c7814f799ef2426a985c28d2f5d4b3e98592cf336d4e8e099806f14454e6e2aa8486a72b29a49c5cab925454e1e5348f82a65301bc034802ca63f06f4581526587c2113a925c4592fbd48ee0de97b493b311644ec50afacf658b46ab4b679ad20ad2522d72b0a66151c5b3466d84fa5bcc13e85c3215e19b4318967b306e04e413d82752e4a66641e782671c76434c7ca9157228240842ae87b9050629146f150af84fa005c33187cb0b8657cc6e450a380b2040a4b1d0a312c645a425891629493292422e508ba44e4a8498f486190c2453282dcfe919da4a7a82bd76d03113de67be82d11ff5378e7ca91572042454c84782d108a5356e9ac84d2893f3fac925849f247526beb6e8151135d31fe144820e9503081c57b4a4987ba2922317c60522990fbe8ab9151092e453213ec27d0e5609f411c85b931860fbc1e7845d1ce50fbe13e83ef288604e4133845d23ad0fbe13e94430272099c1f691d684fb0c6431783ef04fa005c99d845d1c7518be31783ef1bc609f41338a80967336cc2c78dcc95035b5c09c864305f659ec59c8a8130be61bc63f812d1ef2356c6a54f7989aa0c4c9814b3986264e7a540d54d08ae61648eb4829b0de10fc8458f792a224ca2317c22d0466642a2adc17b02e215f221fd0af1502416c2d3905687df0c641f74437802e00b416e829087df2ce431787b70f521ebc00b8de304fa0becb3d9073303620a493297ff148a04e4099813b00d201bca8584d907de10dc21f979903663a8cbd3855a905309f459c862f303659ec00b8de3027204cc09d806900de0fbc41492650d3120a63db843f03663a8c41452659bc60fbc0378069027604cc00b8f0280a7014c80e4333835e0cca59cc27d20e659ec1e78de304ce0fbc09c827b04fe09d459c815f06824e1c93280690626085415b937730de4204096914521163de4c3b932990263db259cd0732cf6005c32182fb24ca04cc09d806900de0c641898353042a0d94149933b319261bc234802d02a606cc99480cf08722ce4741856329ce39029c3d0732cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0a286d2ed2caa2d1a23ac3f328a110ce56381bd086613ec27f8b51169214440939393074e2d34060847516ae484c3e098290ae21e5c33e88cf16aa243ccf986e50ed911d638981ef12da1f2c72183c706c60d941a7443388660dac98b4387a4e22d020f7c1ef169225b456381bd070e14bc2b98b550d161a1c3468689169a2d043478b5724261f045a7850d1a1e2d4423a8d928d1f1a2434387a90f423decc7c86650d4e37222b9cac7037a07bc5a487a10cf21ebc34785732b7a2d3c27f96eb0be61cda347cac7037a07bc5a4867905f60c6418d8b4713ee2cba2b9c679158e06f47234387958e07bc5a48679070e2d54b7685f30bf6586c5974387870e1f24219d2ed168d0e1e563868b169a03043468b41037a07bc5a486790f5e1434b61978716a107be3d7896d03de2d5434386891b3a64341c38b4f05f60c647bd921325662d1a0f7c69b03dd1056808886b0ff6228cbb380d483df2d540f78433169e15cc20a8b4c8ae71ebca9c857283df1e843d7896d0e6e1cbc17d83191cba2d1c5a793ad256613ec297853124262d445a98a790dfe542c85f834f157207bca324433958e17cc33c87af037a5bac27d8b512a725d64a854415958e03045aa87c50cf21a3c72e85f30d4610cc48288a3086210545a54e5d8f421ebc39b872f0632318a347cac7037a19e49aa96ed26be17cc6888b408ae72d4434586970d261a3c5638b550f8a2d044b680bf037a54dc597935f25da15cc5a384fb26662d3c5a28f4906263762723cb570c0e2d2a6b5c63333a92ba61f0965891c3436c87488e105692b9e15a82b7004635aa571cc231d662e82126c62b04991ba6374806295bf00d49d394e895b33ba47444a95b08a2a5256aca95288a561a52ed10d13a64062275c4eb24a925ee88690192232447c25689d28fab498c8dc91cb091e474a2b5c6191eb113ae7b197b1240d04fe93c80d2818704fc57380170fa23b2c35a93e10cf21a2c3438ad515c63d640618ae51c42391c576851125da0e9c56e81bf305104fe26d98cb002e1f4435a93e10d162b54571897b15da04fc3e084eb15be36745708ae52d1213ec2b588d1119a22dc44d94f929f60fc45748e5d08be12141b093ab15b113ae3458ae309d6143456c81bf0faa2b7209fc13f12f7005c710413f958a1f4435a868b15c64f8456a98cb002e2bb40dc87c12ace14344bd88cf15be0fc49958d9d15c22b942b183f309f62ba42959465027e297420b95aca7af5e3443588d52acd3d8e20d84191ec54f560938bfca7a716e45284da5a58613d46d2964ca43b0f1c1728924a18300cc93050b7802a00740394fc180aa033a775ceeb1faa10447e0470ba18242dc90e45f79e4a3bbc7908f150bee11aa37cc70b17ad194637c86570ca145fe030876890a745fc42953cdb19263e29e5c63d04c14e8e792841d226147b620991ec8bcf179ca3253438b8609f22f3c5e703dd4ceecd797788ca319446a35317b08e2d1a2fec713267d0cde2fe8337078d43062ea85dd2181461e2d283209e573cac1ac42018bae08023c1cac30279164e86885930b72177c8c38e090f050f260b883c8a60f337466f864d199947c6818872723e14b6ea648cb2a4d33ae47eb525b9cee63e28a1c5b128de5a5a89bd1a72bc53b067608bac916b44a48499143220644dc8ac8f9922ce16bc31480dd1169494e9f38734a4331cd4ae999c2926f24dc1e550bda5663462858c52f24e9398e84083170d49148e8899153043e423a0efc44f0116148c0ef4e339c660c0c17f8cf08c4718ac73145938b26162c311449d9f0a42f424e90b097632e9c5d68baf174a2ec40df925aa427150c2a08b569bc337849a152118b8e65a2907c08b080d148e2918408a3bb0c0c17f8c3aa1fb1d34bcc4a678a86299a6a7d9e52699315e8fa89a91f6a0f4487e4b679a9e315a2d6d25316ce484c2d6921096cf16942d39214866b0cd45b34e638b5a197496d92cc9aef35dc2a28e629aef35dc6694ddb8832274a609c88d182527fe20c8dda9337266c4ff518f933211041e88f06a2f3569488e516f84fa0a028a5c55f091142d65158abf02791c6eb6497530e364e02857c89502e625cc15b4f0d8b4e1bc26fdcdfb205616948144e638a8e2daa4c9d2b3132632c2728cf0d1ca2398c78650ab9992113a3efcdf31baa38946d187df1c9d3b3e48893711d9d3a062e396288b1316242a38e80919744bc8ba910911963e7a83ad12f1c3240aa834c1a901ea3fa282acdd115753f5ea648bc68c17182cc654fad99ca18747a94dc59b8a60127a9d4db070d3c0e09d8133007a02ba77dc06f00593bde0908fac9de710642078fd686674494199914e9dbf259c80d85ab22593abe89d92fd212d3a2ec5b902899af555c66b4ce580e200aa1dfc12d077d28fe8db89b6946b3b9c79282c91e211c26384854519c91b3e3678408936f49a44db46fda1363df416490868cd73e6c88282c922dd0efe1df901b1f1e3b7c87d43bf9c320efc816402b805618740688241802e0fb43398e770b725f0471d855c805700ac3c582408cab1aa4371904c848300ac2e080d1002e387c38382412cfa20b2015c0d1079e0c4ca3f802b267e1c449cf886105f60c64189802b14f24cfc388904d027204ec099866b01a261bc0378069273e1c4c3e5947f2bc65d6cc64878f0caa0d1451f86fd146a) (ReplayFast.packedGroup 6 0x21447e4463802e15fa230d1bb132910963e892a91ba10ebe735833886c318cc28342eb80660874738425583a635a4175825524ad0bae0e98d6905d6277401641758f1a1cc2003c00700a2092c1418212812b2f2c56b81c10eee06f44e080950ada044c46888b702ea0ebc1b08958875f044c0e083ae86c30bec18c852082eb057c04a848b02ea00149b889110ffe2f2c56b8777037a270408983cf08be037c212994f179e119c2308bd506c21b9437a84d50b4658a2230c7010aae134a212c45f02be122c00287ff114e2b5c0de8bd125823efc93986c92aaa2f520bacbcb0eee270408983cf1fd605d432584bb084905d60898777079e2f2c7ed84612f3639140e0845d13821d247f595c502ea2d4a230c6852852230401e8eea884b0254089877703820f3c4d18e451fb61354269845d08aa1a2c1ed90b720ce58a402181330b0a3fa485543dbabe61cd21b0c8a708e21d04aaa409597962b5c3bb81bd138215b4467890f11a2221c5e6836108be653c5e7846108c62f449398bd507b6025481743db8dd6194c3b8436197962f341c68ad70eee06f44e0856d11a222cc45b81c1096a12dc37280f707b60d845e78713024e04f44ce82fb0a410d8626d8361090a4eac5e143db97962f341c68ad70eee06f44e0856d11a222cc25b80f7116e0704ca783af979e0d84cf88bc2875b0c4c39a4095979a117cca78bcf08ca0f3ca918bd50f822f2c1c68ad70eee06f44e0856d119e225c468888711aa26944d083af075a138c212809501361f5c00783db11ce205c2ff873f0d3619ec22e8e9711c510965ea8bcb179a109432b8ba1068e49a24e0c54517aa0d2cc238bc68eef2f2c1e7877717aa2b34afc84fd179e070408989c112b22f1c0e8c2fb03a12b363bb8bd5079e2f4cb0b89f789fa2f3c3898127329e2b5cab7845f037a471c5e84777879e1f2cb0b84fd0e02155c5e781131d62643a214c79f05ca26da186c7d3061a10a2356d3852ed64722323c19b03522d22244c1a9089b00f45114447aea661621e2c61f04f7187413d43b38c622b3213dcf770d5e1ab435385b9002e122433086470f4e09ec2f18d1b0ea21b649c083c484f71d247bb84890cc2191caf9866904ce3ddc35786a70b72005c321827b04ea09fc1d9844d088e066c0d492cf0c121d421d9c73b1e32408489290d30b6e01dc1d98d53290e2b7a1d9cfdf07663bf23a4cf7709121984af986af0d5a1a9c2dc80171ce64f548324489a67a1abc2dc8def0cea3ddc32387770d4e005c9e085e30e921e9c3a689f72be61ab433a8017216e1a143b58ee5241a3ccc8508489168a31826f7d5f31eee1abc35686a70c6618d447487150e4a1c4c1239065267a1dac4de8e6f1ce637ba323c0170c8e13a27bbc6af1c753dc696682cf276621da4a3c4b3128d16f62de9976860b0b541824f678b826334be18cd89ec70f94a144e9f84363a7a1dac3e907693d661188de780b2379a7a8c31d2be93bde38a87309de705940f74235846a50222bcd697201e206c2bc967891af00f496c868511ae1dba774c181026e04c47b34eb3a8b629f2744c74b296d397691692489c8f2ae4c044e33a4ca4a7a6b1c10b2e9d2f6e7198bda9a3f410c207904a9a1f44bc7c7901b0b624af247fc069145623fa660c6fb1e5d32b670e98ca98f3005c00a801d03fe3fda5a8d37516a1318e7ec8ef31f86104c7dd4b57b11e0efa5aacfa7081e3e8a5a9c03d0edd2a1e3c88a870e961d247a84b519bca06220a4cc351612320c66d8cdd029232b25a7c15f225645b486b889f2aed2a1e5438790969b00ccb2190c0969755a498583c691f3587447c99a2969300fc09e4b4589164e5c3f34ac7958e170c5a28b4799ca11725a2c5c10b721cd241ac23f10692d0e09787b49683070409e89591ded2b1e2dc85f70b821cd22fbc5b90b8217142e186a90d62339418d85870bee42dc15c82bb06ce4de22fbc1390ed61a6c840986f025a17dc5638b2f965e30ba563c583158d2cbe66080a116092b1ec2f995f2c7d17de7908f151e3a0f5c2fb48458b0e160c4228db29497292c2548f76949741442498f7093ef1f342dd87730cbe1a9c52592a692db4c0cadf95608eb355a4c7c471ba566347a347c3e92c1115ce1f194768a1b63549b944339f22165c89a4387a4ae5e9415d42e18e36369a0f7c1ef08662d3a0f7c1ef0ae62cbc2868b5525da2d1c3e38ac703762d0c17e8b45314a642443587fb070d07be2868b5525da2d1c3e38ac703de28445a641ef958e4bb45a381bb0a1a2d54c27886b0ff60e1c433882b03de0b84597954d03ea08942f9868e85c32b1c9768b470a1a2d543e395bb032606ecc27886b0ff60e1c433884d32122d143ac85f3046e1e64170890583ea55323acd2ed03de1a3e631873483df2b1c9768b470a1a2d540dd82fb309e219c415831b062607bc5978b450be6508c1128b4d03ea07dcaa68b4083df0c4c5a292ed0a1a0c6c3478ac7168e06ec5aa82fb309e21ac3fd8867109a1f1c0f78739256628441c380b903262d341b48297327a489c1e3990121aa1d6463c468f85f64bb45a387cb16ae07445a5450d8a1a2cbc347831b0f491a3e9768b4716ae0c8c5a5450d8ae64bb45a38ac70e7202fc5a08b4b06d24bb45a392b30a5e07bc2868b5303a22d5c3e6874d078e1c043888d6325e915ce9768b470606)) (q (ReplayFast.packedGroup 6 0x27ac01b845329de423c2e7939e80c743ec7c782c9226100ae01581c133e226e41f683eb00de018c038940904b1018e00b806f00d23a8c0e081331c7606ca015c1c1034606bc2be801700de057c01783cf00e267c46f6995507da1cac0158063005a036c11a8de1079e057cc378f95204246d477f912480c7008c15a907c805f070400b8365029e1194cf88095033e018c44a813d048a15f4caa94430e4a1cb412d802f079e0fb43a9806f005615741308a69005a3fa416e97cd08d109860af834130de036c6f0930b0796475a017d4430382053c1b2857d32aa42dc3b786850a4a4344017803d05720d041a284b70dd2436cc37812d0d4a30d4ce9831684b7005c30e89ad0d161a3434280ce80c702542328341267a048409381a9033e17cc0e099f1029e04cc4dc89831bb20cf41a2806306720a6474c8db90fa2280412d96351d4a112212dd5f314ad09661e78e7c80c711940cf8133067a37640e099f1012a26e41a0933d0242049c0d480172a2a0ca40318013005e01bc021806d04b21f441e286090c2626b4212870f16821d5424183170d4a2f6c4e44259a1a20a5c130406388ca067c0998329068254541a28dd9012a049c832933d063a057c00b8a2b011a096c63f95f300c604b49bb986f21020c5c352928b2b3a278c7e386c12302204a0cfc09508ca0704395813d06824cf4093906533e226e409081a9067a16ec2f9814f06ca005c7358345033e661cce1966f0e0e58d454d92832a2a0ebc159821900da187c8408a2b04b219bc03a808d116a0efc853899f21523f9c21985b103ce207c42a96b121f612a47c543bf877e315c224ccdd161232dcc888c82877f31646618d1919ee0bf44e443af824e41940d480170c3a0fb40378a2b04b2023422497cc85671494342868d04c1067e1a2809508ca0704395813d06824cf40939065029e005c24595f3033e1824307861131b21dac22e89df133639cc978419f8b760d940cf8a9a812b070423299f106ca0acc09e976b0e6a4e140d48057024e0ebc1a09515077e0cf43e896bf068a0ca43d587110a0e01bc036963f042a025438193c30d6902560e0813d2d2a138c297973f0d36048409390352cde0254c5890a7217902565ed809517b262b424e8a4a812b333c24e8095096a10cc1c68a72893b086c110849c8a0f070423282b3027a67c439a938503520ebc1a0976b077e1f4400b8a2b04b6287435a44b5a0b23f9c21991a90e1629ccaaf98150af23d04520443394960b2c15f8fa3091e3eaa1dfc1c108ca67c41598735270a04f40d483af2a2a241cb9f8329068a5a5419e81272ed6053c1b2843300de010c03683bf052e67949cf985f338624ec2a9911d2b4a353c4f643bf9fe20c5c1df443388ca0704159813d33e21cd49c281a9075e5454b4a852f120e5cfc1948345067a053c1b2801714560964ce8808d062e0efc03897eb321617bcc2f8e36877f365cc5788531796447488482bf20550ebe0a783ae8567070423299f1029e0d940af831b0afa04cc44a834505660d049be843331920ce402e84b5025a0efc6f1915721e2453c7ca84ab17aa2f4c4fb8bcc877f0c6c9be84b51526116421f843d025a61bcc2f83bf228a41dc4098eba896b5d6c3e8872f0e221c3c08494db0bee4f0a219c341056607042328133112a0d140a78365002e1c8c3948433031212dc19c8dcb1bfe138c25a85071e9259f4c654507a06a632a271c4c733d112de0428b4a896b0d940e08465068a0d047b383190636053c21981890dca4df415982fb0672436c25a86850e7614bc43f84b6896b053c15983390f521cec18c834106360d940e0846533e204cc44a83451ece4df421990db1b6a062429787230dca15f417d84b5010e12de18b8c691282312a25ac06f002e00b46b1894d216654e414980ce88670d040e08133112a0d9424443cb9c5e110c92642b383821194cf88345029e0d9418c831b002e10cc2ca858705661b5c6e487d10682161cba081c10afa163c6e686d70b2a19bc1e58103079e124e1f48de28797161cba086d70b2a163c981994f038215f452b93b1092601bc01e83cb11c2617c62c44938afa0bec00b802d147a062447090b088670c6c0e0846533e20ae485b83192606653c1a083292ebe0cb424983e919ca41641f183cf0046036c0998895068a02e40a783650afa0bec0af84330d361f441c49513019e31e4346852f19b228fc9d8927513323c1c7288ad90baa11aa219c433096e12d47b6899f0886406a25bd1591f2e29c489344b5896a44a471784dd18ea2bec4558c4e896b165c7cc8f891f3e1374247889f04d631cc57d8eb3189d10ce219912089270c6c85b83cf01b611940af914f22a63e548a69021006e124c2d581010886200489288bb07be4e248994471a9922c62233c5330dd9025604a8bc888cb04e4089810b029e0d940e08017030a118c00d8465068a1af45a189bf00fa519419e834108ce4c449d587150562166c53d982b24a61cd496185830b8e17044bb950321b63afcc2f8c7100e238da233c365029e1af40c281c102160444231807d06820cf400b8fe9137e006c5a18465068a044c233933d154a58d44d78471130625548f8447186ca005c23497490b1e16542c386d70db61f9c6ec92d515420c5c4708c6088cf1cd49c2937f08d111960e08365029e042c23181850102) (q (ReplayFast.packedGroup 6 0x79c9d9881e92770864549805700aa591c0e090ae91ff0b4401b81052bfa4aec10c881f32d61daa3dcc57905a2451c20b84131eca103c90592390cae245c4109371000a057c48b881f10aa0b4476e81d92e460fa46af92f72c8e160c08190f500fe01f410c87b914720a0c8ec83052fd515e62bc91470826103c9059239333a41ea47ec0dd0d8e5bfa2bcc579228e103c89645798af2069447e906a8af3667481442e187d212ec6d382e1237a10f42bc8a488a2f131c34744c9892261aa224c3d10a2d060e02484c90306112247ec2792eb9141e410803705a246320d2c5071ea903b60d280ec8a7b0f1450e44b78b6214f20d7c1af096d238e1538ee88bef199c2fb47b383aa391a2cec7b322fd11f62ce847c91834f2ca4c44298f5e10a2329c3e30ca522ee22889e0916b04846b147ad818e63f23cec7ad0f3922ce3339342915708542c781d30b064e2c1074897837e48ea43fc7a720e10d560098354907f33b482948178b764a0a407c2672555196e2d7865a81db065c076480184ea203a08bc1d7022d1ffe00b939488fb163c23e47fd8b7620fa3efcf7b31f11aee38098f88d731aec1e286b88faf1a2c22a47b7822627923bbc31b0e691d5643d934f1046405c884968f1e2107de0fb829d210d1d260748da68e7f013426193ee8cd35c9467240a3814607bcbc48ad284f7455c810912522260b3430b42478c6a09d491f92ea848301c42dc866904821cfc13d98a12f8218c43e58d890b725f0495c9319048e1d240d78e33154a3914a3f8ec3180d1d26c5086310b725f041e3871328fe0fb48a78e6f180d1cfe334873e848319a4120873f84f64272120c66904f60902334c0d125da345c1a68b870cd2354432181b7312652743cb867d192a0d0c6a48d0d286208f4ac54731878a1aea38bc5c32d590aae8108f9523ce0aaa143c0d70ffa0a1a385c7030c321cd2376c6ed0f8e1f0c6b746ed9a521efc69546eb807a0c6c03946e9891643aa36dcf0505011b2651d849e8d834e14bb58640820300c41c9887b100e2b7c00581008cdf21149ab4653886a5d4a2bfd31b1e6d14f620b80792d2e270c314841704de2d3429e91428af312ecae14521878a43da28bc4dd1aa9143615f910a8a0f105c91244b5aeb60422257c23b0ace5faa23ec71708f912761688616893707bc2a39322892b068c0cd818885eb06a417a8d8c881b1064206448389064cd48944483892a12848ac44658d223a22224d69b023110ce153895c884b395c24d8e3e879703a4bc043af82723b0a153c1392bfe0a9ca2182a7234e581a153c2a7027238a2153c2a705f6581a153c72b008a0a9c7b18dcf1c8a3b0c71d83ed17f2044c38099da854f0a9c1b391bb075d0efea948ce4875f58340d283630302284a153c1391be607d411d8071067238b410c82671baa27bc40f885506ce46ec15383bf075e37ca1dfc06707960efc30f845a8797005c4d5810b1e790efe3db81af0f66275422795e7270241921d7ce692d623a1a19cc4cd24210acea3294e528f90a668138f1f04de45b2130ccbf069a2d7a083c039020e4d9c1cb424599ae12120cfc00527b257b2015c245033e099c0158071079e57841308df31baa36041758e4e84c3005c03780691d4609140e08ff700e20254af08133033e0d34068802f33e25884015825904c2336476a828d0501098600b86d309c60984ce199870eb6145cca790692495098636984e3002e12f42a9994f20d24d9492542598382005c0378069026649747fb4257802e06a406480c51ac63bea122c19f069a0344133802f038267c404a9621063200ac03883cf02be005c0488173015202ac13c818704e628ac034802d01b6358c50290371bae091406695dd04ae096412dc25b095e12a48b1425b9f3212847cd425982be095c82c84431f3a3db45a78f9f2a2246ac6ed42579f6a41dc6874245802e23fc22c90c3266243c41998c16833f00bc04a8723063200ac0cf990106a1067e04a80712a3e0c64015802f038267c4b10819f0fbe005c1a891d114f21bfc66c8db71572091465b8bcd19aa329466e96851905091604a80712a3e0c64015802f038267c4b10819f0fbe0d448e88cd914f2005c37f8ab92fc21ca47568db70f16413c513825723560b145df8be31d362eb20cfc09500e2547c18c802f038267c4b10802b002e067c82789a906a247443c6878b14f21bfc12c82451ed9096612b82c5094a441212bc7291b463e2c7cf8cd915723ab4bf091ab1f1209ac5d1829d1749067e0178095063201c4a8f802b038267c41e7801706a229e437f903523a21e340cf8f6d204a09162529026833f095c0cf9165094a45aa0cfc72908a609146f9819f2125095e3948da31f3e336455c8ead2fc23df47c4826b15c5091639484a508a6392484a819f99b22ae47564095812a0f8c03881c1027a048c549801700de28ac0908127035200ac39a976b33e20f3c976819f04ce03440548af72bc239acaee828121021b8cc57808d04ae613418b8f4914de59bc5ed850d133e357421994ee833f02541f18071038267c4017819f2bba435422c419f80561cd4038951f25da02541f18017038204f40378a2b0242049c09181a92ed600bc37198af1eba067cc7e844f1ad63cf420090bb1e922ec20cfc459012b01c401587352bc20704cf883cf1b76444c8a990211f2a) (ReplayFast.packedGroup 6 0x46bc19c419d8be60becb394107833a041c2f99606833b067409c81070be644dc0d58e131baa38b46f9821d13a60a2c6d1419d9c5a041c2f991370356384c71d819d0d362d1c77a41ab81220ed20cecdf3020e38b42d485f3226e375410e89ef10361f6c3f68600820f06747278107035638b40488ef51c761abc1ee4107833a393ca2181ab0122368c0838e2503fa38b2083ce2d06ca0d8cb18965b1c7e109472b80df0b664b3443b88fb048e041cafb986a848f0b44a218dd483fb375470982c505164e720d5cd810b7e07f20cece4f1c5a06ac0ce8369054e360401a84131baa384c1d785b724c220843f883a51ca6091c1e28e0b07ba58544f481b506f90f76716841b0822392471a878f13190df67278369033a06ac1d28e53048e382c1538d811c5a104c6ea85b7075e00d4709926110421fc44f4815f078a5564712836506c60d3c1a983dd06fa09f43c5897a874b38b42098dd50b6e0ebc1538d81006a384c930881d11e603dc1b2836906c610741d28e0b2cca38d45a695f72d650e962db803524c2208443c928f083a207447987f110324a5cb0a83a513d1104ea218e4e87bb0d941b1960e87ab16a4a9643b5854e07f21d2c1b5083a4b9cb9c8e0f13d2668c2a587bf278a568c990437d9be60b5c15f836706d20d8c63e8ca3152a329a174c6490e6d0b9e16195ec85c31b1c92140c381862baa15ec4551f5a1162156c6c9147612c424c9240851736fc71641c981b600b20d6c3c5021104a602d83df00e502b61be81ac80a310cc8ff4009952e01ca003cf9900a23e3c1eb85850b46160c25381290b8a3e7c003891110f200641c796ab210210647c98f9b1f2a59043298f9700123e42003c1290b8a3e7c7cc80511f1e129c1eb80070392011c83080ad04f2509c7c4875d0ece08647cd818706ae512c18e8f932d5621c443992970fb64dec3278574839301447c781290b8a3e7c7cc84a71dce4a3c43d87f3083a4204003829b20c202b47c48adb0ece3d3c44f82ad2cd5001e0288f8f1f32129c2d181290b8a3e7c37283d706f616142c18f8b0d8e57b47868909058648143ae8f9b03923b9c840928f10e221cc94b87db0c8a3df411482e70516099c1388f890c563d3c00382a3333d0a2e1148da3016e07ac54f82e900260a0cb9c8f8905120a2c6f2956924ba20e479541c984f25d7a056c12920c23e240288f8f1f32129c2d185c51f3e161437886c51f2e4d6418e8f4f1dce509c10c80ad0832103c7cd96411f2504a67cc80511f1e129c1eb85a31eda41b443b887311f61f6c4c58f7d057a1b947c5812d2bd9014602883e91f2901462e18f9f0b8e3e842e58f6d05c204a47cd876712c63e642c585850392107c2098ee71f2a3e4c02494c501064c749368d8509a611ec2138f91005a0f54028964f25210b8610c821d21463df20e4cf9503921a6c22e41c99f2a170c7cf85c71f4204a47cd87670b1607246c28f911f320f546a98bf71db635420e4c5c31f3e171c7d081291f361d9c2e58f6d0b463e4c31484b70cb23b9c47a88f1298a23ec3ed848b1e1a15ec2ff4129aa463e542e38fa109763e5c3628f990916170c7cf85cb0b460e9437a812d02523e4466b83d5001213746a641298b8e172c2d18fa109763e5c362848b074a1bd4500812d07023db40e485c31f3e161c2f9839b1f2618a40948f7d0bae236c40c969705c23b9a094d93328ee36cc41e843d02520ca46d243a59f32172c7b685c31f3e168c2f98913121a208c3ed96971dce0c147c8839b05c10c162ea83d50c050af61828f6d00760e2c372986f1f320f5c836887b10462a247c6822d26720af47c843058456010453d81eb2dae3e7c1418f99094e09e41388ee7105e3e2215ecf950baa0e2c2f986e51eda00ec836846b10f621dc34d8823117a2a247c68f9927123e5c22e8ce51f3e0af41338d79129e04b215ecf9d00b20af47c78a931f290af67b68fa10c860e2c01d906d10f621dc41188bd15123e347cc83051dce3f1c20e86a52672253c15e8f90860b41b47d0803b10f6208c5448f8d027604cc6d1844c857b4e247cb41e78dae3ada0d2d0630749060e321857903b2002cad09147081e105c0058f3b034a079c2bc8183076a3bb20c1cf610306145c7b54183922e141c3708f5a8017451c207912d22a6079c2bc85b1001658cc770959507d210cc24584bb1f42491406f818323be093609d81330f62648a0c1c2cb2bfa086410d90a3218d002e8b281e70af2060caca972307d212ec2c1858700160f742ee84db2c7d002e25582d10b623b4426488191042207c94b937110aa23fc002800b01b603740af91a31abe4bdc05990ef00fe01f43428267049a28e410c831d239a0c1415e45dd8af20f7426e913a8993245c133975c87bb12ac16885b101be1b14283846f122e229c32b890b0991060e32181e703060b861ee92b50b065314170963e830715e42d881e7030601240e491470c520dfc7e6959507d2122c25d8fe50d8a1ee440c881f11b623ec2ee8f85214608b47dc82cd0de91ee62d886431b8e0764c918f7300fe01f4342985d147208647dc82cd03c51b8625d959483cf451c20984171eca10cc8a3840f0826482c91c9595228e104c207920b2472079c787925083cf122c37284d3228e104c7f987b90af20b4401b840f2416105c7b292390b6223f48d686e11276)))) (q (q (ReplayFast.packedGroup 6 0x5840b1836309560b246fd819f205245c46d59106833f00c425590cf06320dd480b88fd033e4d3c3ae8f5086eb0874137884e86c7033c81691d522e50cd608380cf315e0b744af8329066a09d4b9b433582c2033c74180310592058c6fd833506c645cc8ae95a112510d8e10e909b202a424219ad02d202a408a164c10702c6086406798af05ba628c09d8139207e3de4096821d0bae50b40e5895f065240b481185a707021b141648e8300a6465cb328265219e407c3128595102a0e1c3f18e6c859300f4139c27301610aae06783e921e10a36b9290f084071a3c87841fd819e43c20fcca9321e1058e08380cf315e0b74099813b0e521c8c8d8816306c629545a5829682c7041c06798af05ba1ca4391816323620c64988813b027209d40fc8a39066a0cbc76c954d00420a5c3d48d1119fa0d4c0bb8151029600ac205930908b60aaa0fcc10704ea033cc5782dd0e521c8c0b191b1002e068c0fc86db1f82602cc018cd90d2611140fe909f0a56063a0fecf490ac507e608381a304ea0b74394872302c646c418c9311026604ec09c954d049e0a343d58cd90eea1d6c1a9818909c6154c0fe870682c7041c01e827325b22d2c51c4103808604a434784c12401014e0678219315e014c85b810306520c4c15a410380a6033c741823d315e04e409681630206099c6e182751bc6086485b954d03f2010c5da845683f3033c6fd98af027204b40b0965f002e41dcc3788290b9a040418c8ec702be1c6a081c219160a058406798af026604ec09c94c3185e29548c58103013a37ec83b986f1025058e1278b2e80a7033cc57813900d201bc20980db00a60ca40968de307d210fc0fc4053820e033cc57806f00d2104c06d82dd026604ec09c805314aa462c13195691bf616540b1812d092607e60b080cf315e04e483b986f2769058e083921d0f3e0dd4b8183510e3a415a029c06f02c25d6c0294161819e62bc09c8ebb1f39014e067821904ce62bc09c805307be63dc8eb4053819e3a0c01880d11bf60a5c05c98af00d2104c06d8283027205840b1907730de0e549da8871207e3de44128203043a014a0b0c0cf01a237ec06d98af02c2058e1f4886082c300c406798af0272597c83b986f072a4ed42218871207e3de4096816102c61f6410e85d703f20a6c80e8a430771033e06782c9071e3fe4149438f8592469cbad4007800e3e72164c0cf2a9a0b2434684590a450b2610c937d019e09c414940cf8432578439a8219234e5b5c20b8f53020e086420b8069079e4df413397410b4604e4c7391a730de5b5c020801725da10dc8a28007284e3fe40679081147209644cb83530eba0b2422680dd21f644248858a750c464322164ca35059244c48ba841d08490b261c782c914e911369da913111fa43ea067c0b90272469cba083cf31ce4514003806926fa099c2c285a330de5b5c099813b05f6509c7fc844d019e12c424c8372896310941c78cb319a20bcc583444d879e021c0638317084a0e3c6598cd11996009c5834437a5da105cba08587043210dc0118f42886f041cba085872eda28e405c942700d2161409c98e7234e61bcb6b81330276010400b802d019e46dc21b852f0932113221bc13b0272062421b4499820e0c5c6648f5e889b35945358b24886f46dc09c986f06e64f3417d8e40871f1bf416481cb0bae43ec864910906f60e3c31588830c451096898909b22ea442c79290dd06f60e3c0e585d701ba18ac7a788712e324ed2003c0071f41105e08397410b0e086409c98e7234e61bcb6b813b05f60104a1490b70ede617c20b92ed020e086409d80410ede42dca1497410b0e639c8d382fb084a144428c44259ab22c8c64b8d19017e0bca20bd85f30de4bb4a6d950b0a322c8c64b8d19017e56ec3de872e8827041c21b4411820e288a1eec633199248ca1dac5a32e8210fa1d7c0db015e057c22141018836059408043a58452211494c437f820e16e439387210c2223a47bd8dbc86fb123c70c4369ac9a4b0c9e4436781ce25121b2c5af081e5a0448f4363820e4baa019c0330b6223e2175c107009202ba153d1530baa44ca12bc5b10b5645c211fcbe9179608fc1a288530ce6095ca8e83292056442415f82c5223a04e47cf4257868a19cc4298bbb18162ea433f825705174df486d42579796302ca13818120563e7c165949a847f2eec5f48c0b17522f8411f958710c64cbc9ad8ae0848f1a34bb041fd820e173438186ff1cc215f42c38563005e0adc2ac858b0a5e3ad428d88b503fa00f44f341fd820e15f42c3802f056e173437f858306a207f4010825708b2111c7ab8e3683fb2c2c14041ab8fae11720cec37f00f21f72083c107033a38a4a219136820f37cc6ea8107043a06aa083c19d1c52091c72b872b03fa368c6ea82471cae596c71282c5020e171c01b8df31c9e16ac48a987710360f3c3ed8e45060a38c471d839b2e4a4ad43258e351ca6360425b8e48848f39140d58dd503fa368c16880371be6087448a881f0a0e23ec71f96512c6238920fecdd5054e384c6f981fd1c9e0a9c6c0810705d60f3c19c95e283fb067471495591c4a0a9c6c081070e56395c16386c71016122cb1a419d833a06ae72795f3020d06761b2836703563894b10819c83570674af28df305ae087c2f982fb03ea0d9c0d58dd504760afc5e141ab820e) (q (ReplayFast.packedGroup 6 0x431210fd07f043e400a083c10705d119660838a3888c7041c2314259820e096212ac10704a9194e0838a3c8c9f041c4df455b820e156a324c1071279122608384888c47041c5a94603820e1ab2300c10727a517fe08389368b27041c2c945dd820e420a1e4c10707910cde08383368bab041c82a4089820e02222e6c10725a1172e0838cc88b7f041c55d45b7820e2ff2027c107009d169e08391768b47041c93f44f9820e13e22ccc107102d15f60838d988af3041c92b4569820e1ff22aec107250d1566083925c8a97041c91e4523820e19c228fc10719f5146e08391c88a2f041c766450b820e2e42284c107105914060838da089eb041c76244e9820e2e52271c1070e39137e0838d948993041c6c144bb820e336225bc1071b2d12c60838a5080c3041c0304499820e2aaa16ec10705b9124e083893488d7041c499445b820e24c222bc1071249113608388e8888b041c45c4443820e20da21fc107106510de08387ba884b041c3d84417820e1b6220ac1070f55104e08387a287eb041c3b743dd820e4bba1e9c1070d850f1e08392928773041c35e43af820e19221c7c1070af90e1e083856886eb041c2ae4363820e142a19ac1070a110bae08384e881c7041c07142c9820e0f1a0d9c107036503b6083994f0e2603b453142ab820e1f343a6864885330afc1658fb11f460f4c7d2425f820e48dc01192e083fb041c49e826483434acc5d34033a67e041c3e5821d002e1c0437f86fb2ba60bec18d83192a3e0aac3d48ab91d5a014c019823d2362097cbfa8e1509f200bc0098023023237043c681fd2b3a0a647e384a5269100ce08395d306320c6c10e87cb05561ea437f86fb002e2ae475680532a3e0bec3808033005e11a46e082c932360684bca84f503fa55c486d42c9aa3e0bec00b980d2606005405a867721b607f65d6989109f62eba019c1072ba60c6c10e87cb05561ea437f86fb002e2ae475680531b6e19e4338821d2c420c6418d951f05f61d741a7815f0066436c51788e30056116a019cba715a62ecc5cf8ba517422e8c5d5949b0f8e07f4ac194a7053a00cc80b42ab820e574c8e88cd8851b041c11890b705761eec742852484fb00fc6fc421d86261c5410e95d3249e09ca10ed2ed275609f436b828d06a20d3c15d8e170f1a0872146c71504fa1c9c98885e527561b5c00b85bb0b420494189802f1b220fd41ac86cb12ca08c4beb427d86261c544ce87330f9609ce1ac824d805e0d4210ec1c118f1080e1eb944683fb06ec33e80c1082a29f20fcd899180215145fb41cb8f4e35f20e4c0d10e2d067e0838f02830706d40db8b1682c72b1c33a4161820e070450a4129820e01b472c410395023d72001c125000504066a78454819f17b439b40af8c3e3c22056c6670cc21f441e280171b91029661a85430a6207bc9398c3680a7041c10c80cf315e04e409d8031014a45c4029818321e202b483b841d08323a0c126909e815b041c02183e92e465654342876f0b0a171c204851d0a3d014e083805300620294067902904ae61740b08219315e628c099813b0272005c057907709525e0c9ce9173209e1b5cbb6857d015a0a0401e8a3d0ede00b41e783ae815b0864067803100a60294c2e80af20ee40a4c51816109524e74bc190d922e2095c01b839710ea23cc42c8871058a4b4c3158101079e01bc05698f721e102b63df87d9212e072c7268eaf2276137426f80ad2e6a1cf433e85988203041c0678161006240a402980a530ba02bc83b8219315e628c254939d0272413cbc1917322e2436485b88d70856237c74140af815e014c1558031019e0294c2e98af027258a42e3903f186102be0838219019e62bc09d804305561dbc052805302660a040b982ea814b00c406780a5051a44b2052c0cf315e08641c58ce5014a427c0808e83083602ba080c10704fe235a057c0cf12ce62bcc518161095200c48148037072e21ec3f9805321b204e47418e8b28ae27a2052c1070432033cc57838b19ca42dcc518161095200c481480530272005cc96878f1d160294bc1939d22e6413c2e081010f3a1b5c5578cd8814b041c0678219315e0e2c6728685325a00c4099813b316a0f74878403180a6058406798af314602bc7418031033e040c83b8edf07ae0e5443b88bd014a339487883d70a02136c22e869b08d6173c2eb85d52c7e4232080c10704fa3d9a052c3d700620e5443a88f310f61fcc438929702c601dc86d90cf02021074b9c96a9050a0292081c19f02c2033c0578e830062014c0b18219315e628c09c8129213e05940e490db219e07f42d2841f1cfe0fa447c961d063a42dc3b387eb0fde0d8c45392bb085600148d581028393033c1464129820e033c10c98af008604a409d81fd07d22a4c3b7962900aa161428e84550356113a0cfc161019e628c24584ab09520d8c1019076815f058406798a3015e12ac25484a506c641dcb19909e815f041c06798af007a04cc09d80af020e033c10c98af033e04cc91e805503f1067e08380cf315e28f401e8161314604cc00b90771dbe0f5c0cf815f247a110c02a81c8833f041c0678f03315d058e842821d200d014e08380cf00a600f4c5782dd04e5014e0838161019e3a0c01898af3146058c1b184ab05ba0cd40cf919704ea014cb9b83cf063a5bcc9a78ee320ed067e06798af3146) (ReplayFast.packedGroup 6 0x1714b0f92892a322484be08015086d0d6e1ad90211c2e46d20e4cb0719a2636c659401b8d521e8400d86330d16100c1e6851508fa072435386890d161ebc4dd447d8d165fec35387af2f761a121e6c68b0c66483c35380170d121ea4201852923225d6a00dc633002e19943c7878b0e621a2c34486a7155e100cbfd920f24da4afc184847d2f96004c00d83cd279e3bf44c093cf2bde42946a543c1845640821d4c3c1075113d606787d10dfe005c66040cf878a033a13fc65f0a79033e13f80cf146112d6226867484ff12d427a827f0c0513d63e88723089a1cac2e080170df62abc27a4603896a1f44391844d1431033eb9286c90d5212d422d87d1019e339439184bb0ee6067c6d883b38382188a067d2ed096a331436486af0d52116c2e080170c0600f4c7b80cf0dc64c4432a8d1b03fe0ecc74c40cf8d921abc3e880cf2919180e3e892a326d2032430146c9802e1b24330831b0a791b26b92961f03fe1534354803d198a4c9c5168ce50dd512d605684b50d5e153436486eb0e691b2636484b50d5e339439a46c9ae4a12d61e284b48b4316ec20a85a081db005c1f1803d14564bdc07684548d7b0884ae046118f1666b4b3d8c8b0b7618442d046ad9bce014a352d38f005e37e233bd38f0dae5bec1a1991c8c4f131436a90348c370f5c2d483948c2318c419a44f9802e38221fbc6af05bd0fbe01a83c38b5e367a1e0c9ff23da481a1d4ce5d24050dbe17f8cee85bf0fb422e42a180de01a456189e484a31c54c864237abe6014a113c48b2a46085c0c2848b2c6a4ea402183e9279e65442c1821d00e20f3c9cf8de2842f122c0e080172a46010c1f48069279e3fdcca885870216121c1f741fb82721cd207fc03701fe07a2057c01714d2094405741dd802e044409781608257070400b81a900aa031c3c1411d802e01b4033816081db005c21e805b02c102be51581b280d714046e4402795fe009c17d8319191e06ec1b6806b192e2bfc013831b177e320c1898c870632323c17d89f310d61fec5428c9b015e02ec64f87d1071253ac27e8c9d01da2d7498a8c98817721a44808867109a20ac2fd87c70d3e56ec3518227044a16c40c980bb0f32189c0ee82df023a0a840fd40af80d6325c57f80270632323c18d8bbf10d61fec5428c9b10d2240433c868b193e17ec4474027a5da323c0578ca10f862bfc0dd802700d62efc09585f3042e0dbc433886b190620ac3fd8227044a2a140ec81f519364c4411b837f216e0ae40b5437f8a4a1c3c77842378e4240c42dd87270da626441644217804e323c35e8bbe825701ac01380af1906323c5df8c97060604acb5f8c9f0bf6446a095c7353386661c3878f3f30f662c2057c027177e1f2c05795d3270a1c5436c40af815e1f2c57f8c8f0376009c5df82d919060ea41818c8706da219c435884d0ff62a1464d812b0e6636dc0e8c775066904ae3898c9d2fe619da057c027191e2efc614821d190e57741808053267a40640ed8c82804f02bc0e887cb004e30a40958c8700d6325c16c83c1191e085c11b86110c3613f45198c9d19064cf407d84f905fa0dfc2ae888c87832bfc0578c9f03a2009c614834b16ba1ab4a554237b3fe2bfa10bca21193a13f4bdf8c8283a332840138c2915fe02bc64f94b116ba00bc6448aff037a0fdc65040af80d6325c30f94af191e611c27e96bf0e263272013c2d9004e02bc64f4027a5da2bfc647812b190e009c54782fd1905009e0358c970d36323c16c84fd193a1444ca78c8305fa009c1e1838303a21a945ae41d1824e07045a4816082574bb4647806b192e1a945ae802f33be611c27e8c9c80d701ac0e88c9f25da323c095831b06262efc6438c83042e327485f85110e2654e41e0821115d2014a10bcaff03761f1c17d836f10ce213416c97f32b5e32240fa80530be61c943968753046e19e4164412ba34a074464f92ed191e1f1c10c86c900a607d4bb8812b0d7a327457f92ed191e06ec1b7910f222e219c26e884d222a56bc24282168d930fb403546bd8606320a10bd3ab190d01ae10b8621177e01ac13383cf2c6a166c35e90211cde4bc4395813923691af610b86210c324d5a10bc071177e01a402995dd04260c4c38a921880d7087437087110d7a085c03582108d7b1b8436486bd0c421c945df933d1cdd1af637087a70db61af2370c6bd03a21b24614803319064cf43108bbf03b6408235ecaff03a2327c0de8c290d7a3282364c1d10d92328437083ed00651b863648ca107da1e9c36dc7cb043a01c45df86d99d5a014a364c1d1193e2bfc0de8c290d7b52c45ae802f19120fde3a194891931074657f861d037a1af465087c10d92114464c8c9b0a8a15c4469927703a225d461441d195fe06f43e085450ae2236443687d105b24bb464781d10e6e0fdc38a8bbf1206321a364c61d0d6e1af46508aff01a230a464c87c10a8a49ea35ec61d05b229e435e8e1a8d8f1994361c65f09e91af630e8aff05b2114464c8c9b01824bb464787c90d7a30a40688e208d7b533c57f46ad8a8e3262352c9fd19311a4e32780d88d1f17cc01846778686322224fc0610991125e9658790855b125c156988b1f410c960a18324804f323c64f8c9b004e2bfa24bc2ad093e3e8424b8fe08ce31924ab446679612337465b99cd19a90ba61b99545062d087e10f821b0442))) (q (ReplayFast.packedGroup 6 0xdccbd48c3118c2100caf387d4816f1e3400d4085a2aa3e1c89240319f1e3e4c2078f9e80370d3400d818500361e3c04280b700e200c205bc0b7051e11741e64085803605fc0bb8187068a02141a580b70aae1554297828f00624b6c0a480cb0c42155c22e94251ebd032e3c381751dee64dc388870f0826120411d93a9276102de14787a50061006e1478031002e006c09587348037043c04280cb068a5354018821902be006c1b080710eca117405b401b821e006c147808514020d14c47811d26b249cc4918148823b006c0879377006208643ae815f16ae0f3c22e82e8821f0a3c0188017048e006c018961f0759006e00d80cb802e00c414782468037021400d828f006204743c28171030205ec3bc96d3019608ec26f810f0a16072456397c0821f018400b82ef0366031c56140cb8ef21e1408e801b002e16e41d780cb2f82142c30087130e1e18cc22e883e819716e400d97c1079e060408e801b002e4c6471980cb018e043c5459503048104761a2808529aa006c01882190eba11b422c9157023a122cb688e1706b6408487f85b50dee244c41181e3030226f208ec01b08b202141a5915129aa434c8ab846d1516449425696d106b6408433382691869006e00b803102560d14042834b0226042c08e934100361aa4345866532ee381cbd48f33130201c45b3412b878a183208ec7cd00621ae41478071025e1154095811c810b00c40f5834d010a0efc1d6810b02222ed4534820703b90efe1a69929010b005c018828f03d60d141238085077e0f9c0b8810b022229a41dc43e783d60214a18828f00620d2c1d687af0122587c5238a01311e56f433343bf838207ac018801719724a8c10381a303521ed40c4827780da1042042c1c103d618d413b80851bca0ee40c442478f962a1a0f5c031077e01c412384e302fe1dec3c3834d0aaa1154a18954d269a353c27781ea877f1e1c3c78187030a0d141a685570aaa14bc147834b25f255244a983bf27523d5c96d83cda2ae3e541679112877f1e3c0c38185069a0a3c1a589d913be22bc61643adad2a07040c481a302390726285867906960d343c78643310e0f3477e81c885d7455c7ca9125093a4082174d0ff22ae3e543b09124851f0c6c01841af8222058205bd19f137a455c8108f19228216d45a64031806204e40d7834b069a02dc11fc603043a47745d382fd174502de1a680b7051e00c40c2823f035e0d2c88f8017021604440898fe915164c94a81910d1fea129c630423f847e0a3e018855b03b906be018817107720d1401880b7030206bc1a69751010a1584085828e810b0214b9b428f868a0a3c01880b70f0a16fc3bc8171030a05ec0d7834b0222044c53485a727762f6c07d857d15161f9a147c1af1bb1076e14785a6835f04e401840b7806204e40188185276e293a018c7cb03b606bc1a680b7255a00c43c882e9069a00c405b81db035e1e44175874b255a0d1400b93751cee117451742eba55a005c305876b05d35a5486d81c10ce106be0ed834d016e4ab401881af14020d140c3855721b6278c7e3939105d21874a12831723ca3f22174d0db0a5e0d2c4ef92db08ba0f9c17441db816e06bc3c28779075e076c04a90f683b70f1405b41af869a02dc9568031068a076c17587cb0e4a08744dc876b0d0a436c0d7972685d71de42ef837483b702dc0ed95f31c55076e1e7834d016e4ab4018834502be0bac1d6878f2c6a436c4f18fc71bc23f2417485970966333460281db025a4d6481143ad85d607041a680b7255a00c40c49635029a33943ac90da85d702dc00b8187077e496a11fc34d0382122205bc7cb075a02da0f5c3450c920a24b9b85590f2102de1a680b70f5e07ac11f80cf006508fe1a681eb28fe1e3c05b87a90aca00c41a2834d0696014c0e0818902a20cacbb284b683d702dc3d48031069a0d2c9a0852f02fe061c0bb849f00a63f5c9be812d21b618e447040b780620d141a680170696115c17584c903d61dec3a6874b016e014c2048293047e4dbc25bc12d178e2f145e89459176d08fe02990db25120dcc11f44098f4e366c0d78296816f00c41a2834d016e102486d81c116a110261a68345006202dc0be817326ea12dca188459145d07ae1a6834500620d2c00b845705d613243c882c90a5e05fc0c3855502ee07ac2f68061042907ae0298fd7025a4a240f581ed002616142048263062e0a4c11f44c988ae190ca3f87790a1604b4264805319722b5c5e98bc5106a2eda264cead0bda085497d8d8e85d71ad4285865f0cca3822156ccad0d9500c601882eb068a0d3424582ad26b204b494481eb03da623c00a858727350ab61a6927327620ab40c3822685d70d2c1a6834505d631342ab8d5b069a188c01842eb869a00c4ac3886310ae0bac2648623a6fa04b2264c345188e0a6c9ac930d24e631b2175c34d00620d142ab8e2b2512356c0964065885e30c2018c34d069630b41a2801700ca087401840658f960d341a58c2d15de22bcac3886b11aa005c3c8874d195a30dc61c92c7186100c63e5958710d224043e48ba10c861de41758c392bb624ac34f8c23186617cc01890d500ca1322175c7cb0cbe19946c38e091d5a0bac0294603985a2e84180821d18551716092816088fb0ce474696088807312c17e8c3c879b1e2c3c2878f069a0d14236835b2da6) (q (ReplayFast.packedGroup 6 0xf446292f7145601520bdc54d118a05ec355976b0ca6544a0d0c7b725ed05fe12d8f8f094a44a20bdc7d102fd03b607680cf0fa2005c0bd83e11b3a1ad20bdc0cf0356573ccf540ed82f6008c076417b8fa2005c02d81a10c12184c1f086ab2c0605ec1648751088a4e020d0c05b019e1f441f1843b0d6905fe06786b482f71e9c38985fe82eb1b74131416fa09a1e420a6cac71f05052e1a98f4506b1052668f904082573e3415f8f8a825345d413590dc8247005c1a881cb2e91015602a854a823b3d1421f40ff859647aa075c2070f69031e8fd840f245102c6068844d3142148a052c023055e0992019c701002b02c407f80eb0f1a1e043c587750dae075c00886ff023a00cc36580b7097646ecb1082b9260625b47048329067e0054011801d0c8207cc05290e9018e160425740c78d96363c28d80c680671e2c3c086ff03ae1b5c3ba878d01d603fc0588011023a3cbc3d78032823b1b5c0eb83350c421cac30e8ab9024609f41f6934b222608749768bda81631e2c05840ff8dae0d0c15b80eb03ae2592075c7810f161dd437f80ff0d9604740758129014a0a02094c21d01fd048e0799359048a179c24340eb81fe087437f86d701fe1c541a182bb002a03acb999298823b1b5c1948e5b00461eca07fc6ff0f1a1dd43c586bb0dae0ae400a83a32c420d0c0f98781003a4c0cbab90df0bfe0cfc194896d2376004405280ff13ae0474783918f133211245608b2312f22e2208ec1ef188231b461a8c4d05fa3cd207fc4eb088207bc6258c651862318420183b0818f4d2c76040b18f021b5c05882b70eea1b2c2e386d701620aec00a80c703ae33b41d08ab90f02097c15b80eb027601c48f140c78dae02c415d85c70f02075c557801507420fac35a40b181620054380995081633c3c36b82b90b8e1e0436b81d725d200441a180a525120ca486d81ef0b8e224436b80b1067e1e343c0877503ae1b2c67697fb2342312c57c8c6718be67348a881651f2902c636b801306864a2419480a52eda1e3400890db1e1e654426092af09364542052c011014a0d0c05940a58dae0044c0f406d8ace084a032c017155d006e14182d915710046008870100350046008834d003601941a281ff08550196008834d002e0d14058806526ea16342c2863906c501960528011018e048c08e806d069a006c1a581871bee03fc032825b1f6903fe07f823e80cb019407fc25b1c5d02c63cf812300361e9c3d783350d6a0044063806d069a00ac3b540a5868a00441a6801b014a03fc05887230e5613d401940ff80361b541a6801727224dd4bd4858d0b0a18e4240871306c502c60638123023a01b41a6834b01622f6c8fa888d186902c606381c128a502961a6834b068a00440638123023a01b493980a5016208745ed40b1a22a47d40c38c3519b64464446850527224442052c123069a006c00b87230e5604aa008c0c70382048c08e806d069a006c1a580b1025222540d981510296004421580b714aa436c11f80ff23ea02946238c6d189a4fd443188572aba0c4c620412b9c4200ca052c01b018e02c40e081290366052c3c681512612029207fc34d023a048c0e0801b018e02c409481b30022052c05b8a5521b61e340a89309186a029610b934a80cb019461640118382006c36880c7016204a444a857900da0d2c1a681230f4e1ebc19a81b302960544984814d023a057c3c680ff002204ac86d80a482571ebc3d3879f0a365c9a07fc01b0f5e031c05881c1025206cc0a6814b112a048c08e834d01fe436c76b844281ff006c3c681c10da2031c0588129112a15e4036834b069a048c3d387af066a06cc0a58151261204740af80a5847e03fc052872323e903fe7cd902722b6441412b82c501fd04a60d1878d0311031e09781110216070400d80c70d4a04a41a280f702460474036834d00361b9400b834b0f021dd405b817103b619e452a81b305220be486d8fe9047e04ac0a48c2d184e31140fb8c3a82934fd4431932f02922bbc6118c33322a30aa0a4d3f510ce21241698149053a30947fe8af282931f2461f8a1115e104ae11f8ba1174e2e8c5d293f5108e551a094c1110036031c1a2834d00da04bc08581c10246047400b834b0eba1e7c3d387af066a1ad40b881b3017229a47f485a70886014c86d8ad3175a2e9c5d98b9f175608fc21781a115aa14c45de811b2602560c8c3843082471e2c00d40ff81be03fa08ec06d069a547c00d406d80361e2c036410fa21240ac1628f9e816f1e043ba82c881631e34b4a406d816e0d340368133038209da036c0b702e6006c3ba8781069a4dac0e0801701620b24036854b12e6043c04080832d96190425785e10b41043e09181288197032c706901a819700ec01b8f8e816302dc1a680cb00db01f403680b081970d3405b81730302006c3ba8781068a4dac0e0801701964db410486911ef5032e1e38973146e12bc03890652be606ac7398e7c818f05bc08581c108c604bc21240b7816e0d3400d80c72df60eb2063c0b7075a04e400d834503820d343ba8171018e436c0658335025e2952065c23b24ce0ee2063c17100361dd43c0810b016e070410c801701961ebc19a823b1b52159c038847d09260ee43278961018e111c0789336819705c400d8111016e044c352810b03820d3400b834b295201c423e84930c9e) (ReplayFast.packedGroup 6 0x4668108139022e455411d811922a1094e89283eb32d104662dd86d5098a444c10b80e91c0e283c8188f190e421f2c3ae8011016e1dd420f9471020e04646db97471572189434c4217859a0afc8ab90ff098a1b540199030822f04e408b81eb898616f208bd1130b7208ec8a89021229e44942508277079e07ac2f282950432430c2cd803f025e4eac10b821d04a6045a14ace5f0c4e455a0f5d0211cde07aa13bd14f0476454489284a1078a16e48108295065607ac13b834483d7444c72f8e1922ae0afc26281eb21fd0cae2dc83c5046220ea14ac219107639ba13bc3c504ed08ee810823b22ae0cac2dc9729078a04e488982cd065a0d1414a833704ce04221a2c0171ce6016cbac901307061a4c94f4337a2ae444c81082cd052a20044de432da2ae408488982cd002e5ca4892803b230616e41e780d11cbe4e9414a8d7b1cde1afc4de85e518b90cae09c84bf065658d4892432b8476455c8109113059a03a48a7838b094e05e48fb995d1ebd05e630b939d043239bc13389df145e00fc2f28ab102f108ee07490210daa67742dd823b11224494195807884770f1411d432b9ce600fcbac801720b501e6cee914122aa18a48fb95e70a065d2c438887d07f601d403c92d71e31076e07486d503b50c9e81091251ebe277cc4042f1a24a454c7ca9157236a0bc4c2c8e18861310cc77e42ef9b760bbc7ca43018ba6247217cc6e5104d0bd63729125229e460c6f5861a85e317cc89282f1045a4ce42f481c721fd0bc62f98053211e44942eb85e9229e37ac4a342efa226408489291530406453a084c0b3019e0422174c03b13090b661e88dfd283641b2169c3d711ba54ac30d42b98c9e2afa156c06900de265a154d05b0ffe0da2147c09f014207ba146d36131fd0a1e02c883b0012521213bc6110df641ca134c1bb01823fb4a524263824e538a108c7cb152101b6036805283bf119c6048545183d063e164832d086d05d6166850c82130044339410185be1cd2064c649264d031618e80cb21d23f247e389e30eaa0e5a004c68d002e1f44062861f0c12187430980c90202271c00487150d9626b431e943326d20a3417a4101818a1a341ba83c5322e1874080863d28621152080c0c50c12184c00b868d06ea1d446f483c5322e18743e885b70201032606283c5322e02ac30986090c3e1f443468017021237a428b87250e560dd44d68751031e377431e83371b2605d420b826725da0d4c0e081df0f6a03241e441df937257cca21954d27625c44731418f862604260628613078a1f44346801700121c5415686cb1de21b4c3834009818a187430f868d137200243238296818b1f44035c68d002e4f8410780c500d6163431a8aa31bba0c6c13140c5831e1a3400b87d127c2042439a96bf082a1c0c7bf87150336031455982108213063c34681090fa24f8400b85f70a12488c18d8210831f1f4400b93e10d1a083cb3e87d127c2005c2c6853d0e221a34084818f08aa553406685ef03be1962132c07108a9098ecc3873480d7005c10781090fa214f42fb806a84bf06f4143425784823c3c88f42418dca0f6a11dc7890e4e1c842d1421786120bc2108c7d10d6a377431a8f491b91083e3638e20841b1b7c195849e8413086430e8ecb27c20844029418f81a2187401040bb831e0bec1048b9306360c4c18c8b3516de2d8c5bc89030176219c5c7884d2b5e0aa4120823a8417160c2c2856a831f08245c98acf031e082c976931132122de40fa8b5b0cfe263a105c20b25da2de2105cb6f04be08245c9818f159e2a3c1078071170d063e1048b93166a4bb45bc80bb171e095c0c78b6f0e1a0c04481886710c6213499795af261e09020c7d2ed16f22cd410b931104ae08245c992ed16f202ec5c78acf130e4fd454792b3041e13ec2978b87171a1c2caf5818f032a2d6c106820b0afe01bc78b423b84120c0411d42578412116459a92ed16f2085c8894209841237c418c8208848324145ad42098412611c5bc420984822e2c3458b790fa208241078379170d083e27e820f171d08261208b8b0d162de417d93f510d623540d68b8709fa08245c741ad8d1622ec22881ac84832de4120825714b22dbc12fc2fd16c5095e5678b79048b1f245084241959e2de459a80c1042e1ce211dcacf17261f1c5088b8a842f0c0c5b1420f802e049c389994f041e1f4439996bf0daa364c6e986130d0e0e1c1648751031e5322109c12706324e4c5529988841f2e4c05dc511074e2b3c0938989041e2e2c9c98b8704260bec18d831314fa2cd45b180bb16dd084e10988d910da2b3c3e398a48427049c5678511074e083c5c59393170e1c4c54193f709fe2e34a6395bd031d083e3e393a112d62292104c12727262e1cca78713130e1f441648a83256613fc5c694c708ee063c70e8fb283ff44bc94a912283ef065c4fa41f3899a19da0f5c4852f264c0a0f1c1c5024a38020eec03705a2272ca77881f0af623ecb1b41db809664740088118839743cc10741c9919a234c42b9277064e064406b417b9156014a076c017024e4e0409e805b0d0a036202bd84718a50156b23805700a902ae05580cf0c3e2ad418d80ab819e03b43e886b52ed6067c0bd80ab0152033c3e880ed0d6a1a2c010801703923f04034813302c107263e880ed019e256a076c0ed0d56187422a8ddf002e))))) (q (q (q (ReplayFast.packedGroup 6 0xfa40224119ae4a011208bc31b20cd037e18d90b680f305046f6404d82aa3d2a022c04d020a07c408b810500f201148ab800101be27ac88987290232014c171813b041904660229157009a0464260914d091601e48a990210b5604148a7906724b244cc9c488eb0609037e0008f95008a455c02681190982453406f848b00f2454c81085ab2bfa01148ab804d0232131c8a884c1229a045c36b810500f2453c6dd805320ce0b8c6d98059256e373489981cb12da008c2c684dd081633842829140823305e408bd0ff022e01148ab95f10099045e0008f9520420b1406e8105009a01148ab914f091613048a69067226636bc6fe410580f2454c0229157009a171c0008f95020a045c847811920420e741e781a521fe0b1422941a5820a05e6026804522ae171c00a4119820a4ea40264117845640840008f95006e041410c807922a601148ab804d0b8e0e74b24822d079e0a9c88982cb29dd005636b80150e0d04160008f95008a455c02684c1229a037c245821900f2454c08283cf07be045c1e0822d0b5629b48894117a29e01148ab804d0982453489984dd00023e5406f848b00f2454c847881111021f6445688e708de15dc1824105808a455c740804c80f357cc026c079204201148ab804d0b7600047ca912500720ccc8a78179222627ac08c92bb020a210c06e914d21fe4c0c08b83cf1ce617ac83284ed05ee08c4143411780023e541999125007201e40bc911313d6013402291570b76408408c92bb020a037487f914f10864534981811725e105e602680450e56455a08cc81f10ee210483682191cde0f3c1434079a88601360008f95224a00e4199804522ae453c8a985a9009a1724ba0911305a6380c847404d8bd2000419991251f2a4084026894921fd013600082ef20424494199914f1f2a00e48a9861b10e61f6c2f4804522ae1b5c026898b211d013611682e31b66430c85b404582f201e40269125008a40842da80011f2a0b4408c85e900a6071cc4190ff129e453208cc079009a449402290210b6a00047ca82d1229e12ac372811923ae204c133815f01663c641938ce5115104660bc8219009a4494022902100023e541e78e730bc667ac08c97830a42277a0bcc079009a44940008f95008a4084168914f09561b941758e1905e20f3c739823933d604667af8efd078a164a03cc04d224a011481085b500023e541688037229e12ac372911300f209ec4e5830710424dc44fe995a80f300047ca80452042453c255804d224a0bbc10c8e6f1372166c004807910f6208c48b811784ce087203cc5e520da255c1e78f5921ee3d7a026c045204216d40008f9505a200dc8a784ab0dca0904af99153009a419c92c90151bc645344a790ff01ba3b3cb28404d80023e54022902105a216d48a784ab04320c444e5881f0a0e23ec8a695ed2311011637280452886639c39a404580023e548a784ab224a00e4020944322a617a430d81c710e643fc3ed82f9074a423c029894a800301148a7807922a604e4889811727e60864115908f02324494b5d88e7104a0134000820105aa0b5c8dd90fe809b453c02281392226045c9f9822b211e01e48a98119224a5aec47688790bd201348aa83c308663c6208cc045022e4fcc115908f043204e4889914f03e60ce4266971521fe0f3c0ed913305ae18ba08bc13900f2454c17c915681c301c40f84079a8860112026d6d3008b03840fd889101c201e40269021224a17a49408267008a28bc97189de808b01148a89125009a408407085e920da21cc3ed887711f600ec03c91531c72190c08b915705ea17442e9928d0aea1d8c3af9506822f04e42e0804d2042449407085e900f2386483688730fb600ec8a985ab229e444c16986bd057e0a5401f908f0aea173c15390ff03a61a6c07386d7120e65841544045809a449481080e10bd201e470c906d10f6208c01d9153008a04e48898a89057e455cb4890fe80f304e46dd404581c217a4892804d20424a0451789df008a3dca026c0e12042453c0269125230617a4250848f22a2453403c804d2306453c892848f229a1284b089150809b122c8a7804d022e4544251995122ad045e08c914d01c204e46dd81168233453c248889122ad045e0d291412e52408407091530b560f2c39f8f1913be46840af8b4c81c3453c08b914d01c2123c24681192249038608b914d204203848a881392226069c0bc91570d8a16d437a8911122600fcaf98879104644948368841079e39cc10c942882f3408408b914d229e05e487f81e7224a0b64899994f20c9079e0709151099658d20bcd02101c2454409c9113034e2244073969106ce44947af8178834f0b3415f915721fe16ec26581e6823359148a840e18272444c08c85bb2be6045c8a69021229e00fc07082bf21fe039c36b91bb1cb61ffc16a92c30b3641948478e6f226639cc30240e1807e57cc8928117229a40840d380e113be37d451740e1878a3af407041a78a5e0c24ca540e1823216ecaf991250a5e045c8a6902122821644070861721fe39bc07386d70bca4e1c2cd4119a04257cc892852f022e45348ab86c50272444c16682e9034e099c77e994d0b21045e810914f0476454408b91550272444c10b811922ae128c3b386f3122221e412981eb2249094e01d96a2823308ec8a8914f098a16ec08c84a104a5) (ReplayFast.packedGroup 6 0x13f460087d10156033c0d6861d022901865fa87c915da054400b81c1143e0244a5395d5339a2f0405c8c110d2e0a5c0d98061024200bc0b840b1967e3a4459d85470a5e02c209ec13d00d20ae2058c9690e9a1f2c38086bb028e4f44a7684cf09a64afccb185c3157e4c1470483bd0161051e3a686bb0c861c043e58ac512d211e423581af0e2203440b780a3167a4ee40a38b37166203340a68044835f005c3a687cb0e0211ac388816f018906163e0889d2af906067738f2509663c520bdc21902f505c69a383508263117cca74123809e07044ac4113809e08ba088c34d044d042e073842903ad03c60678254815f0544131404f809e04440e080af02e20fd2057c0af0246040c0688181050102be081810b022207040788171015d03c60c2802f0206044c08881c1030205c413a801101e206bc9e791490b0a07f40988734835f06140c08171020609d4008889101e300bc08981c101e2661c12640f1805e599407881c1035e1654126c12f03f906be01796650246042c08981c1002e385c0d789af090e049c32482b2835f149c3f386a10bb23332091c04f02724fcca058734820700bc00892ed06a103ae008824c809f04e402794af021607040b8846300e20ee44b08044809f09dc02787770222042cbb581032df6642c09780ea809f09dc08980110eee0694bb5827b2b9e042c08981110382005c0388067025e58242198ea3158606bc027864f12c239cc7ab812284f709dc08981a50eee0044cc380170a7a2a72075c01701d509de03880450c3e1172136c68d12a1081e01682071eb9095605586b684a70fcc0a282533396144c3ca88c3114210b2129c7930f2e246c8194129825240b20f9c59d03e500561f680148483123c16c420b8b16082a101c2210405041e38881068003187400042118e02084211dc66308c9076e26281da81df095407741d783ae175210fc1391afd085e3bc887e804b00941aa420d84da23e2100c1bd238d07ce3fb85a683e3087c4fc41d589663dc2044c1d5011105a614c8cce81f303e4ab3819102d2233a0f5c1451e61079e2a2980e83531f04c1f40c98352066c0648dec83071154022412b88b20112082c0bd0339031622e804480ff56e4681405186a200441a74037ac32002c10c81d9006e02cc13380c500fe08e4082805114b9041611c910d2222103c08283f7223901fe01b807f25ed031697b95f300ff01fc03e8659223500de062803725ee01f403f8659222e0f5c88640c5806e002c10c80b325ee099c03e807f08661964886807b818e4a0201bc00b25ee01f403f81050cb2095a005d2f700160504342400b81664bdc34280d1079e01f403f83b904ce067cb0c969b001600dc03d98812a22122c0628fe72cde04ac2548c630ac63f743bf83ed230904ae91783a92326158c1f68a20818f47f488b407b81664bdc342800b01a244ba01bc0d103cd002e0cf92f70102002c342807d00fe0ee401b400b81664bdc34280d100fa01fc1dc808104ce067cb0c96472d36002c03d88c502560f3c0ec826720f101ee00580b325ee1a141e7826700f662048968221179501ee05992f70d0a034403e807f07720204133819f2c325a6c095400b81664bdc34280d100fa01fc1dc808100ea099cb0c96472d3600f403d800b0306031c1658030818f08844f7881b0fb620643ec9297079e4a04245840f0b6207ac7ea982521da620c49c98f70c56092c0639231242e0a0cb3784db2aae577497e90b883d7122c110944706fa403446e8fd11f023f4cc7b92b72cdd060e97b80b30d0a0344b0c818307c654820c1d6190016088405992f70d0a03441e7807d00fe0ee40408267033e5a6c0ec812b019646cc890407b918a548201bc3cf0166099cb0c80911f1a00dc78581d9201647fc8659111221a1b94b3b840f00f602ec96f92ed03061efc4e8412ba5da0f3c0ec82bf01fe0b2c0f5812b01963e3c7c98f89301a0d94bc59311050608842cd8f9c83d72d546318033301a04942e684bd1419079e7cf82cb223907962d482d283a7120c8ad9163091e44aa0b5ccf71a320bf4661415d8b3e349a091c6ed192a345c82f8b20823b05ac0ba926f205903166718fef1f8a12ac90a401f9dde407c80d8889251d005622e80018c3e000418c86132e820c4c1e28685216e005c004811d0e4a184c30487d106ea145c6e889b729ca0a040914001a886187c00f821d137200040fb8ded0d0a42dcaf9801725da002400a8009078a184c30487d1136e0574b938ff10ad20c5c6f0986f018a398a0aec1230022284a00ac6130c121f443d486871bb25fd44e38f7b002a5d2200fc01f023b1aac022401f878a0a04309861f050e4c441338001216e57cc30487d1002e15a408e81e506fe03ec31f86e91cc5000609c861f00020dfc6ec86130fa200fc0398059262250a409798ef026a0e3c1e28685216e57cc9a289b7003e122c08981d31522057418e832f06860cfc86d81e7047e05aa0f3c6032805074e8a5815b1edd007e01f80730ab64d42000c61f007e01cc09a838f078a184c30487d10e4200042ca855d0a3e0e1c3ab801f0226661a000c6090fa2005c2d086ab0001072e0ba9044834f1f444ad41a58b06163c388925282f30fa422e41158d661a2475596a12d7201941cc97de8193005c08a8abf021a03220aac1432ab5038607099568283)) (q (ReplayFast.packedGroup 6 0x97a10bd8731ed9084e04192e4841f1e5c7e5420d82ca08320fcc1bb02dd07a697981e88377005402240f983f203e41a4820e81f307e40dd8b99165a2aa45568d7501f207fc637833b1a2907e60dd8b9903f2084a107c1bb1732085c0d780b3041d07f627e95b083f3151c0d741bb965a07f469c81bb002235d43e181f90a5e4c4c2b841f983f207f469c41f9965a06f43e481af03f235cc299857111b221b459687c9314907e60d783231aea07e4bd44227824e4e4a10bc52f042e050c19f8d14842f2cb402b809d036a507a107c2db165907f60fe834718dd07e60d781f90a8e083c68a833f0427532469c420f8a8e2cb404f83f10e9a005c0a18f312b921ef43e4880d1a7249dc44c8319020e108cad986431ae20ff43ef41ff81f20eaa0fecb2d035e02841338011267619cc79181c301da099c66e936f1e9907e60088b9883af1e4c3cb86a2816f02dc1a941cb81a2060a056c31b015906dea32947d069d06ae80691f28233175c1ea40ad815a0114334845c815b02b408c8ce4815b060c05692ed0d1606ac0228ac70d6206dc71382c8836f011435881b7002e1e9c18982fb0aca083c02981f883571a2c05696f3036e005c022985f158e1ac402d92a5041e12d2056c045015a116c0048661036e03440d586b11166005c70482c906264bb422a95dd1fc610f410b8658836f0f1433685dc835f06dc6a58071035d06de0db81c5879e03120dbc1af0c3e52bc3e8831b1d2a13f439b87131ac106be60281af25da2c9469181bb038a1f240fa81cb27ea26c443385f3109a06dc6b381d719f24e7cad790bf1ac1075e59283130e2a1cd4c86802b328e02ea0e5c3031999071659280530d1e4c4430e8cf91aca4a6c0228d8b004d06de602805303ea004405d92ed1a4606bc6028a8d199a259418197d319f2489c4338511109a56bc6b041af9a96031459292ed1a4606bc4be8009004d06be9768d23164a301427e80091ac2009c288886f2ee224bc9888cf881631f4c058417f84b605fc8954171ae820c4c2c18e22824304844b8416f85be0112006cf27001a466a0a6c0c10cfa097a0a3c04f3315048620681fe81db03b459e8147029a04845f9414d829a30540768b3d0a822bac0de833d17ca2f4c3a186ef2aaa13fc18c809517fd04860768b3d002205bc61040ed97a604840a68c1501da306427d815f035e308429c8171183a117ccbf41af8242053460a80ed183213ec2a1833f039504860a68c1501da306427d854317ca2f4c07e812125da2fca076caeb036a053460a8543035e30840db871303ae071407641d7829a30542a181cba75e2fca0dbc127029a3054575801709fe2ffc9c982131c861f2c3898511181e2fcc16483a701821f2433c96c2835f2f4c3e0814d182a150c0938aeb036a653c288845f074e05c427f8bff2726303c06096c32ace1e5c467890f153105c683788b1097105be1918c0a829b2bac605814d184205bc0c28b3c82df2bac0de814d1842302c0d488d910da05bc5f9804f038267c45ee893f17a50256027809482df0d1c0a68c210f822bac0de80571816214c03081a901f2233c46c8b3d121e21b44d995cd17e60cf45f240f98a9203e20a6c14d17e6004459e958702de21aa0a6c14d06922bac6058057014201841a580b31e3d05363808aeb0a5e155c2a88c0b167a30740a28171067e3cc48008bd317ca1e4c42e830d029905c659e8c0b15d62fcc3e48f3082df2bac6058061200105360aa8bdc828f00446104123836e14dc1214121a78e4cb48564115809e37e2080c6532ae1032610e806902024e14bb58735052622ac6c7821501924882080c21d137204046ec8292820308744dc806f0202008c14841018c3a00ac307821d137201a40378017005a04048048f7b29460d5a080c9c50d22066c85a85988057013c01540cf8a4a3d0a057cad10a6e2caa02bc0af18e6033c63784fb00ae02bc63980cf18de04040f784fb067a0d2c61c8c492aa631ea080cafd18ce04040c28c7a82032bf40da80cf18de02bc639854309f615b4467932b020230e4be2833f189104060578c7309f6015a067d2ed019e02bc6398c532b0e219c4268c3902020bec10e831b18862eccad7954b03ea0a6c029872b324e04b2080cc3918a6561c43587fb10ce21340678afd015e31cc10e8c4305fa4acc7c697f31892034c0178ef2819f048c02781ef022a04840918c39021a1ef43e0821d063211843858c7b29e21c0408080ce8243048c61c810d015e31cc62d84fd02421ef43e0821d0632118463d8c43222e0cfc380817518921cd414e933d2071048602781ef02460456090811518f504860908afc822b2bf402781ef067e0452091c04f03de5f2409141159892050c7988c66815f045463780af03de150c976812398a605bc95940af802202ba08ac0af00221c4c0f78afd015e0454633855118ee048c0de812709ee0e9c1298c6b2a72031208ac1ef02462bf405981151e3d048e0578011029902be63d81230a5e15242a0853503de31bc0578c768247048c0a381ee81db1444109831901d9051e0a38afc8247048c17d92b30632314a0b7c21d18860bf461c414daf9207ba0a3cc7b02431f046b68c66822b0a3c04e8c66802b02ac00a40cfa08a072cbb440b19c121cda030c0b100225a242a280b10a5e077c97680611842392c0578c1b143e) (q (ReplayFast.packedGroup 6 0x281c5818a03195215b4c3381c9119a233c469809f0126026442b88bf265649dc192851302ce035c9c680dd0c5a0fe405e952e80cf2c34cff8cba80cb02740be401b8df61bfc0338065003605bcbb5401b8f1a006c09c817f0e0257c2033c1d100ce1dd425d40678f1a006c37d8701144257c40e9939902fd006e3c686ff0eea1f2c00d82c90e024bb43898711066a1b2c15c86fb002200cc08d8bdb023e01c4057806702d617fc1ce8168823f03dc9cc935104aa047c75482fd0d01047e44b816d056a047c99588cf0ad905b617e8cff1ffe2dc208fc89716322df46788d351a6e0ad41af811f09fa0514404932b1a321f9446780c127ee34b497f80f882371bfc3ba801b09761f2c164871100221c04389805b0066046c37d939926a2095427c8625066a05b48ec917b23b6472c2d29117026a00fc05783d320920904ca891b884831b341c081cf07ae41b41208871237e236c4bb919484ab00fc12a416d80221c04270411b85721dd400d84bb00661bfc8fa80af84124d5a00dc6ff0df60b5c3ba830d0e024bb400d806501f2009c33c80110eba225c3e2811b015e0dc40b68ad0815f14bc29b854728c2513ca4e886b10c61694451932f062202bc59494f929ea0fc41908267036d0c46823946082371c0437d86ff00ca03e4186852f25da006c01382d700222c647548d2d023651449d083f1074e144487e430d8e024bb437d86ff0036019407c8027050a11c215cc70125da32dc0088b6513fa06ba15acd3730a22df214ac7c5056a0a5434042b596ea40cc689429582aa55745cb41b58e02016ca64852f276e6402016c1b50059077e02781de84a3000c97a41a180061ad20c4c03d0341061e09c8258804300840bbc3ed0089053e1e78021818a00060a7818702ee016c0e0831b000219641fa802107125fda0a7c04f03820a54024818904a2053c02d87d10042037c1408c850d690a560a792ed00a109460248000829f013c0e0814f00920622104c07101bd05f60a2853730cd05ce28798fe80b705cc02d878b000605bc056873482e7000c06880c482434bb413940f19fe20a5204ac2650129013690d804c810b000c0dd8da8803b0ad415b801d2509017e3e8800304120c4c128405580e20312024c2b901e203140cf804900aa013c0c3802b09b101560cf802b015a067c0c38049009e05fc0d7812101060f3c0b9808500be05f402a82da82fb00440c3817d02be31e40798279119604b49834085815a01240cf8187010a04840b984390cb10ae60b7819f0572187c0b983b2857301243958fac80930504024819f02e605f415c83f4861712a48b3418d8196406c8668fb50319005e00b932884ab005c12a40b1802e02c2103c017040d04f600b813c8343005c0d042ad802e0ab2184c0170d250c1e00b85c48543005c1504247802e091a0b0c01702c10be600b857e85ef005c85a42f5802e276a10fc017043d0bc600b8fe885df005c28b42ed802e3a82175c01709610ba600b896485bf005c4da40d9802e036216dc0171e790b6600b8e7685af005c676426b802e2afa0f4c0171455063613581e910b1037e020944301be1cd40c68dad2ed6573c06240df9cca014c16b80410466469cba098e7027604cc06f99bf0b0e0fd4c7786e90a32617c5fd42d7818a510cb69813929b65afa16ad131323e45ca169c4c501d303a40a342c38096045215cc27f01890ace1bd940f07dd0aa6462804480db000cc65806c802b01140018017002a3882153c30b216e603214cd77d0241011eb98827908664a24bae988f2c3e011cbbe812109b206ba01bc187006d0a5e01a8118852b51944608e552a110a460018da884ff01c40d342658006069c30e94db321902ae0558044845319247e084e883bf005c4f241a783061a2c0d381df0c3e02ac01e98d683bf00040d341cb89a2275c0d741a78006069a0c5d9e717e1058ea648adc811f000c35b4079845219ba02dc0030ce500b604f95168053013c4014025809e660a001c003002e02b413f400380061a2c02d8025089e01143578017015a01e42808734804b18cc05680170a79000e02281cb158e5cf40e580032eba000c35481cb158e0f1400b86c3002e072c97680250d522b1c35884990f4e058c70f967d327618cc22a805b002e02b403780691a02158c8cc855f031600b478b852d1bda023a012cac7015a00440278163327637b422a8633004a0a82001c291039609943588ac72e4a1aa402d801708aa01bc03480030c662a9cb6692330c9e058c772874d0a52105c9158e9c80072b1c35483c5002e1b0c35892ed158e5c9435483c500b6005c34d80ad02c659f43188d570006014c0ef912b22c645ac8139119288e00ec14a8f9b0866540a001d67d327602b42b2948d05da000c993802906a50a4614883cf00b60f14b79985885231abcb928290852b44e4529912a8523617c02dc04507c60f14056805b254a5afa147c04f06b10a1e549804484f71b7c3c8427784ee09ec0bc87d1015a57cc35a417982f2011213dd5f323d25d6a009c02300263d7213bc27b07d609da13dd1e90e6909deaf9864b0e6909d65c18cbd1a1233d4aa08d4284c7438c1c2425f8c9a02ea0eed02b22ea45c40ee8f9e84ab1d444ed425380ee54c4b9c424da40a0b3c1618f8a848758bc9fc82b4835747cc0d591f909563ef2117c67f017e) (ReplayFast.packedGroup 6 0x58646af80752096410c0a48f0b07f1020e03f838b007a116422e84331bda031c03483cf00b6024c15083070102020c84580531825024e132816e80ff01fc886408b81be021603895e080ff095c022406f85060c7410f405f86522b9c12e906103da081402840138a3a172ccc281b2801f006c39a400180262fa4007805f0001004e0388000801f003c000c0c51a2e2c5c0328d2b037a060c34580010176559c469927701a6035c05c80bf00263232000c00104c9004e34d8b1714b6297c04e8c4b2942021468181ff1a55003e0388be900de0f3c69487c502de036458b81bd14b6297c04581f70026005c15081e901b602ec071857127f629ac14288d1119a233c04c8093013a06440c980bd0182323445b88572656312c3f0800f106223dc43d8885112604340888d2700fe044c6958563233a122c07a839105360114adc83e91a06092412782af21c20dbc00a4113817615440d79363002904460de87c50ae2234c48088cd117e3f2ca3a87970e8a075c34185f90cb904360ce968d0cf61a0a03fc10d01ea4abcadf829b00fe34aa086c45f08f611fc0d78d2509f6139c48c924681c7044405d408b80de01a46948b170266038c099813b1a521f1458b81bd14b6297c05d808b01b6044c091865907ba054c69385891a0640cc9fd8a6b050a1d1ca558099012602f4b1181c88117022c038806f1a52005c16e810d0cb20bc4095410d81762c5c0ac81571a4e16246818a6b050a1d1c0608c8d207a348494e92a108be112c2788572811734a458b83f1021a048c00b808b0263021c32c4123817604cc09d8d290f8a044c32c83dd02a6349c0d88d02822702ec58b80b9034629ac088c52f0a861c642c494b5035d0436099806f00d2038e0b080b914d614bc02481128027011406c8ded00e22fa46948b17037a11641f180130332070407192a1089e3234cdc99c119dd038e05d87c5162e0fc41ff8d270b123f2c9fd87410e8e02746958d030686312a009c3e307d2116406c8ded03ee01c45f4816f1a522c5c0de8973078e33bcce08c8d0d2e4a8400987ad07e210049cf8d270b1e17b436780e303960254ae9855e81c72c5c0de8fcf119a0254ae988bf017651d469540d9962e06f409a813901b234a43e280e3018a005c088864f1d4e3f3c690935f191a4a849ae844a81b300fc0978135162e06f40868d25034e01a40d68071008a34845f4896f07c64e3438f84f30e924adc3fa8cef01b24cbc749864904da3232086c1a7009e02ec58b81bd035a34849c6927711a6048c08681af09f65e82091c04f01762c5c0de81ad1a424e3493b88d32ace34ac02283ed0272470c0a34111809e02ec01f80f71a5205bc3e280c500d2044469284fb270a1cd40d784cb2ce20bd40ae40e3809e02ec071810d017206bc2a18a6a822305bcca782d30e69028602d98f905b24742033c2df0d7500560508015197a1f145818d6d196500560338b5f002a32fc659956711a649dc98a8b0281432d7c033c0671962028408880a900920a82088c06719620284088806f01225df40558b03197a00449fd835128ca222a088c011014214bc048931f160632fc09f94d88143019c658931f022614bc0508cbf0f82536446688cf117e243c0918111196e287c65d8cb3302247bc32b8cbd185a06b41a08cb513e232a2091c52f0ee21db43a18ca9068232cc32b8c2c8223044c02786e504ee61ba050c04f1606048c1a68c2d0aae1e346598cb7014204440c04113809e044c24a8186824715540124067829e09940e24065823e048c03283cf0022019c18980ad0036012405d8589026209dc0fc85fd16fe13f47db801508b904c65b68b5f00361f2c3c8827b0e9e441414e8b7280cf02b4008801b04221d345be98f9009202ec27f8277071a2994904851525610196032801b023e02b43a698f90a5e0844008889700ce40142b684ff09fa03e4b7b81bb0bf9019e00d874d31f214bc46788d3265649dc98a80d7015e4b6c0c8936280cb048c0088897023e0c6c18982fb0036019c5eb8bc717e214dc0328bef0bfa653c2f981bb08be03b4b7c87972079019629b84fd0ada0194082c8d1174e21341a197f317bd019e0918011112e047c189801b00ce33cc082852f0ef604c42fe8d3d09fa15b44699277262a349a098c5f303760dd46a186792dd9041665d80ad05f6006c3e593b70f224d04397873b0e9e0bbc2f98d071a860554117814d10b63244697882b02cd019e3e58123079e004444b811f062602b417d801b0a6e05a49db8791268209ec397873b0e9e0bbc2f99105020a32f4033903d0262264a082c1cf028a14dca0f8099020a33a45128cf5054650e4142900514d6072405e8252820b073c04c8537053a0a7c6849439258a1f1453581051f9505a608f8011112e048c0a28537283e027c3bd816b02d206ec1ba86792dda34a20b4c11f0246051400888970a6e507c04f809d02d609dc056801b0eba16b40b49439258a5bb43e28ceb041d05ae09185fb02d300546944123824607120b3c9050449048e09181bb0369048e08f80ad0036048c0dd933f115e4eda091c011112e0bec1b6886310ae21ac46a8313015a006c3e5816701f24acc29787910e761d3c3a6829516ca048c66d4167803604e4c37827712c5047e00d811b83f21cd2057c211035d019e44b873b0e9a019c29b8145275e)))) (q (q (ReplayFast.packedGroup 6 0x13548db96db260610a40c7820b1499012e00180c5001200440258a350cd6107c24d80bb0a6e0274593404badb6335c1dd807c8013016c54887cf00a2056c004804b03360ee2025ca910f9e01440ad874d0aa206dc026847908f600240258db524d625cc0438462809b1d342a895bf0a5201440cb87cf06ee02b4548404b8e9a1544025852b036e2e6c3e78a908097002402580110aa203c4b1d863f011a4e4408e8de5067e02b424b813724be09aa025c55101e21d34025975129e25b44c7485850e0a1f3c6f281b70a52023423d820680131544004804d25121362026c12d2c760132004c5510172030c004912a8173000c2a89289025a28044b6804d015a0b8c548807d0f9e0144062815b0732011417c962b073617c2004c0390aa2140c008875d0916135c7d4806308e6510c02d800926b2269c2d6831d042642041b980b91e29030e2a8838b09b102e605c8f8f041a433205ccf4f118e3e2203bd403059e3e3c7738f4f1f11011e1e780470006510c0968a01047242dc0674047807203647d4903f07ae381201cc0b901b200e402d80188073039414d80c30172023c89881f922e616a47d0804721ba18ac321913100723c9473d93a301c601dc96f865b15be1d0c0b295b90fd24e0a072c0c321ba073405c808f226207e48b985a91f4200e488582c1223e02b400c862b01ca099c13c8f252746038c03b92df0cb60a9456f87bf0d3a0acc0b2830081cb030c86e8fa122160b0488f80ad003218ac047913103f245cc2d4803901ca3c9473d93a301c601dc96f831d15be1d740af835681cb3e841608049223d038e89880391e4a4e8c7a780fd1cfd030e05c8fa100be442c16080c3223d017e138805e81873fe405cc08f226207e450082d5015a006481680b900a6030a05cca0101c63e840479131007207e48b9986f22d2186c43b88bd05aa04b44a793390171038e500902d03f245cc0479131323e08640568019018713940248f24817344fc9c49160803b3d1400e40ab85f661bc01380ab06265772055d86f00a62b9405f800330de014c97680f915ca0bcc5f640a381960634051862b200e3e2486b97452191028e0bf8034803b0b8c00e408381060112045c00301890156001805480fb000c095406d8006116201ac5af25ba249a00cc00322ce00640bc912e803301ac00c9175006a123c169915e806b000c0b78035223a00648ba8009205600ec035803f22e245e40f283d71d1e426494082bf00b2099c88480331416022c03e977b077100d609c806a803301ac00c81392239006600180192132129c004902b007601b200cc4a700d600fc02c8019079e0f5c039823122e100660018009205601ac09c911d0156397a004c06b007e037c09c8433079e447479180e1225e00d400480b900b208ac09a93f32186459c8ba80a30b66006443b88fb05ce442407397511df20ac453d8a6901dd02e68b380032132038403584331e4644bc01a8139223a028c036c1e500d9028e070912f00d6123c253915f03b645d2004c06b08663c8c070912f006a04e488e80df079e0fb48b3917101464264029811903ca0c5c00483728147038406f83ed22e238440358139223a459c1f1913d08663c8c8978035079e016411592b727e645d4253801910ee23ec45e82e7271244248af82c3097e0c244d3408ba1d24e3a035d167000605bc7cf808f225e12a4051806b079e00e48b88e110c3621ec411808b2056077483a8a7f2502043c88e8267006602e48af859702be04048748356817303cc9ac80170ca643a2045c0a300d601c41e7808f225e3e7c0458039095245c430d88730fb645d439a81c72e82252c88488452131028e0358071079e023c8978f9f014607e402980b92056469c03c9175038e442205cd12f0072459c25491710c3621dc45e83cf1292442499c913d129e4e248af40a3800605bc8bc808b0e6901ae8b3800300d6037c05180ab82de45e2051c00300d6023c8978f9f02de12a410c90b701be40ac8b8805307ae01644a48b39221101ae06f902b011e44bc7cf91670952028c88e81f922e23a3c1eb810f03ba4a0403582670ed60a9c87480508147000c101806c811f000c0bc406d82de45c2035d02b1f3e44bc035906d20ea21cc16587db223a08e4116917113164262035cf9f061644ba004c4a7091e45d4cee915e8007069c0bb81a704ca06b404783e90006469c15e40038012023c0d383e9014602ac0018281047a0c5c0d381ad04fe01a4976826505f61f44035806d1805002604781a704ca04cc1f481ad02764bb417d80a30156000cbaf83170172436c00482288147038c05140b980022be41228c5e8147099497680a30022000c072810d01560a0413940a38006039408680ab05024bb405198cf1ed20dd405c40a3a5da000c072810d01560a0417d80f501461cac1ac80510f9a1d341288a91055636d4297818324ea011430a962b0d56042cc3740a3a5da09fc00180e5021a02ac14080f507e21a6c3e8821d03423b2402980c31756028c1348ba6821b0994ba08585080e483c09840f581ea099c055827f00060a2a07ac0e501c706b40d340dba5660002063c0c700fd03661e780de81af27ec05d40b985220d62050c01b0141024e13b84d28107099403f838b0126016c82c845d08b20f3c21384331f1a031c01c839510e221f404192f70016) (q (ReplayFast.packedGroup 6 0x16cca385470a6e337c0578cda80df02a4024818880c701d401c80630692010401c834716d65374669406380720d1c020805b00c6097c00c406380720cec0208283009a016c03180190c9a32aa031d3f7119e243c99588cd10ae06f43e2944d2b9a4f1442f95b901320374b9c8805106100e601c802315de4efc297806306d6016c18d82730036091a031c36b009a008c61a805b047e4acc297805104e61d3c35d404d8082008c031806f15de4fdc46c886d009a4bb400a823f14f90136011806f15de01340f78063277e070c00a406f80de0d3403c8b1100c601049768015037e4d54467890f06822c04c1c8b0680f3018c9768075a77e0052037c04d25da005403193bf1591018e29f804d091602ec0088eb880c30d340508b60809b06e4020854326aa2364436804d25da4fd400a404da5da0bec00a8543277e013408f8b10809b00540dc80410a864d5451488d88083008c02b8041002a0d2406180b90166039419d834701e607fc07a4041809a030cac3886b11aa0102026c02300ae5324026834d01e901362a38078808303940de81a900f100ee046958e80734bb400a4035811e0c5a002c00501bd005e07e8a66800f0f3c03f8041000e3e3400b906d10f6208c01189172a2200e400b8007079e07e4020800500b601fc011807b00a63e3410c951125da0b1487c892d006600a4041814a802f001480c4007807e010403f800500b60f3c0388069025e04d40118017209641b4940951110e24a5c01a91e1058e45f408a8a0b027a001c03a8425238a07e48738f2d03e218b41ae806f049500d61e7804100fe016c0028017209641b4438887d025e04d416991cf006a04f400384cb238a439c4a191da806b016c00b83cf000a01fc020813520960b4c8e7906d10e2229c0119281009e00fc88b827d07a645f46fe96012382136c1f2897703e1005e0029019008204d40978069007e005c17b842500fe0e2c02d813d1e5200ec00280071c7a3c2c01a804f026a04bc034803f05ee109403f838b00b604f479480bb03f2001c38586c101624f5c0004017826a013c01f811507a610cc0fc807100fe0e2c02d83cf275606946c68016808301fc1c591170916031c02080e914110106063807f222e123c1699114802f014c88d908931560a5c7894005810a2adc00b800501c2510c13880711b5a05c4bad82930155005e09c80711b59001e0348088800b09c40708005236e001cba081390f3a161cc0b8017062611a2002c005000f510c39a4005827604cc03480e102721364ba085850466010411a83b505f609e4133805b25da001c026800500c602043c38551010e06cc0f9806100a60c5c79c408789b214bc176831701b502061a982ad1e55018e020823531910016840848b00b60f3c0af825900c20c5c05387ef0fe64aec43d80050726018a030c08733a5008e047812104ce035c0848019007a1534095802320ba02040918107111a0784065811d1c5e12a42d7839710f6201c43280b50eba0754094803300c102d613380d702120064083803d0a9a04ac011905d010238bc2d78121019604740f0812309520e5c43987db10f6208c438887d111a0b6c6f680b5021e04c410c80710f36042c803901f07ae0f44b30985d139a01142138ae8826300642d782670a9a041c4558e671d3e5aec1549028821f078c1ac40b581ae00f4133854d0256008c82e8081024237b40848019060e022c0fc817b00e2043a011c02303be02d2095c04901ad048e0838216824310cc06b411d84ce5d7414c40d784ce048404583cf023a041c02d89e32b3a0064008875d25da023c4078fc901ae129c3be82e0823b4bb4133801b04e5041e133820926f9035e80b826f1e210186c429016801f03b404a88970f8a018400d80a10ef61e1c0078dd90a5e041c2f9861905d6058c9df92c52dda2ccc5f587970cfe52ac5dc8ba704760d0c1f883fd03162f7a030c0d7023a0184606411d81ae53245fa40d7812a047406b8b32823b27ecab38add11a649dc98a800081af025406b80ed0237016c089c64d0031000e001827481f3000c07c40ed800603b202bc00300ad0446001916e8057000c015410f8006214a086c0031e8d042e00184048203000c53b40f580062da2079c003195d03c60018d3081df000c58e40e580062c3a071c003170503660018cf4819f000c68440c58006350a061c00319cd02e60018a168167000c50d409d800634fa046c00308b901e60018cd080ef000c6a34013815a3d7c18b8373027604cc00986370c7612ea026c08f1e3a3c942558f2101ee3c54840837b0c360f5c438887710e6071c47d87db1e22013478d894f1e42014c4a58f00809b3c7407b86e50d8a5944b638f0d2c6e3c44789805b009a0064777864500f23c0202fc1411d0101361688038803f000c004811b018a050400f92ed05f6016c00c804b256614bc14784d88097000c62a401f8006046c0628141079e002402d82fb0916011422c84272ebe37840248fc90efa0e5443b88c925da000c02d89e321b63f2400c865106b25c24959815f062a10643b3854f04de140c73a801e8013002409c800302de470a004c05b002202cc24580092512006401c804b049a017c03b831d2f55012ebaf800980960024022404b80b6006400880b30096134a004c00308b20314500812d0f0e0fa400180c50012) (ReplayFast.packedGroup 6 0x86497680010046004400581d90222015c00c85b101d65ba4433882b008207d411285f3002e004c1ac875d0f1a00cc051401780b21da4075933f06b1004610c823700b20a1a005c00b0022012400340118432379c020400b843207e4356821900d207e4110821b212e0bec01e80112bba085434a96cb03be002a008c12504320bec014800a801b0c0c00a4003a25a10747904001802200340de800302020094000807701f2150427d808b013a089c07887f90ae10006000800d002206f4001802500b62af49aa88d324ee005c0898b851a7600b427d8d330116089c6a040178022000c012811b1a7613ec0458d410056025402787130a22049c4b781170355004600681bd0006004400080171a8a0314303879703cd005e00681bd0006040400887090ae2233442b80150002005c03b818501c600bc02781c1019e67c4aae80d8802f023c006800100060044384808b002e06f40808571119e243c46688bf005e013c01584d508be5ef429d8d0a80230034001810100b6000401d806f1da600440c2809f0ade01dc0c89454802306f47698010802f06f40808ed30ae2234c93b93150023038c5c2864d0c0e1e5ca0a400d80ea000e02d80230022000c57a8acb0686005458a8143001a2c6c3a380ef0f8a006c00b859f207a2c6407b845f01262982006c0ef0f8a084400b8b1880070044012805b0046000c006805701c60314045834304220284067800101f214bc0a1809f09f64ef404e80c1044e03c2006c06500361f2c3ae805b004e07bc5c08b7704c20d0c1088b7300022df427d8b7f05d2089c07d824316da01b40cf829d0019009e3e2804a80070044011800300ae07bc3e280348007225c1a180150006009c071808b019e14dc000900110ba557417480d8804f01943e2802716ee00d60f58000804f1f1405082df0a5e00049fb88cd26be215c44d847503d62dcc5ac8b7b2aba1a5c6c48b6c800700541a1850300ca225c75480031a0a03e468c93f7119a215c174955d19e1000e00a83430a06019400193f7119a233c42b932b2b0200d45bb40038686022c1748002804b0094008889700b6008c01380ef15ea2b2c7e78343119a233c00a8b1510ae4cac4778b1904222c6c986955d05364eac5894027804a004444b8023004e013400080650eba14cc2b688cd11a6215c93b80d5013e00e4964404d804e140c01280650022225c3ae8023032200042c4856d119a233c42b932b2b9207bc01ccb7704c20d0c01acb732aba0ba45b6402780fa0094008889700b6009c011803900ca006c3ae804d0e9a0004c7c852f0ada2344469884d24ee035404f80352591013603280c518a23474c7f8343044e0ba446880151a0e34f44258cf280730094008889700b6009c0118191009a03145c087c500710136032801b0eba1d3400098f90a5e15b446888cf109a4cacae481ef006b2ddc1308343044e0ba45b98b7f16da0bfcbf94025806a00946e2855f22c500d601a8061163d00d601a808b004a63fc466889b117e01840268d4500021c2423a8d33019a1a5c03183f125420f8c94f4063ab0a00bc685406180c600d60128077018a043403083f101de06f4adb88d324ee034c000805b012200d2030c0ef037a56dc46688bf2b0a00bc067404d80ee2c7c1468c92804b0404013806700ea3a9c03c808b009a054401280f1019a196404a4025800201d4c7f88d324ee034c048890102e602f4013806700f2022c02681011d4e06f404d807b008a01b403083f10102108432680250aa6145469d802b009e09dc9d840818a5e009203dc3cf00b60e2c20e841b246a1a7c03685f900c210d490f89190fb221c41ca92490a2a013c7f3404d879e040475381bd00b6038c5bd8b8512fe63fc0b988d3017a000438c8901009a193430393fb04c617e42fa92350cf6026c03083f1086a108490f8919076e1f643738f7480f301d4033807b00f2022a03dc0e3051a2d6203cc023079e0014015804f011e3eba033c06700eb000458f811b01dd019e080804a80c7016c089800080c3112c1f192a0809b1a7c3268b1f29ba2e12025cd6d000101060fc80528077008c025801880733cc40004027804e00e45f78add01da003c17d831317ae005401d8b33005e00ac0478bdf2fe6214446a98ff27ee13ec297941717d900ee007801506262f5c17d8add00722fbc01d8bf5030a000201dcadd01da028429794ab020a4fda01cc511074e2b7407681bd004e0eecce48bea804f2f9c56e806517ea03b40de80390a22653c1d3845f04022fc42398bed09fe5e7c4688887004e0f6201ccbe715ba03b43e28bef09fa07f481d817311a22fac05f88b7177200ec1d3947726221be2013cadd00ca2fd4076994f08be08045f8847317da0e340004015809a009c584803900b601040088ac904220d24586831f00290106013804100b60064588864d160d009e030802725da005401c805b069a084452293be80c3016c03080190082320402092ed002a06f40ca945e804f01840de804d0082009c33f806319be181c0d74063809a4bb400a801100ea01e45b2406180c6018401c834700720d246bb4061802a018c297805b00f601840af85371aee08440328067198d0186031852f0072020403280608103018c2ed80631aee005403d803900df01bc50f407b80c600e4026807916ca0d3475c4079809a))) (q (ReplayFast.packedGroup 4 0x16c00a81d9073e58a400f85850b0e3d1414082bb056e42dc05282e5061d002e0018015071601fc02f80fe8007002c09c800b0022022c1e78015000e0afc0ba82d30046000c87d910311ca4402008c08b079e008c00a8003001600fc08a848b2502004489882cd0272001a008c0030046022c1e7800b007e0454245928101ce016c00c938f1cb60c74866801108663c52008c5b10046000c86093531c1d002e045805b00320f3c011800300220bec009928109ca5e2c005817f095200dc773401383b20054045805b003216c4011800301964984410887900260044395912d2252206c3ed804507c60c1489040118116016c00c83cf00460054001800700220b2c94084e52f1605fc773966d0061004e06580471f5261bc1ca4011802a01fc1658f8e8017016c4e790e52cda096a001c01304324bb400080230022002c02d8017079e001c1108303003207e489680033101005e10c8041002e016400992ed0002076485b8073007e00541818a011cb647d200bc05b00820164009821900160764140821d2bba22ac06480968027010400581d9002e004c976801502760864c5f80590ed204e400e801b004a061c0454025b3e2017200ec0ad0039006e09680b7066212ea00bc0590432004c16e92ed1cf2040c1448b9d0cb1004e09c80ad05f6) (q (ReplayFast.packedGroup 3 0x462003c007001100a60038050804f001c02b401d800e08fa007c00706b1003693a8007811607e4976801d000e01c4000800d001d007609c807100020074007800d000d0076002831305f601c400083cf01a201ac001801b003e169404780cb004a12a41ca88730fb64fd4433882b0016014c93e8010801707d4913801d2c0a002a001c00320510096001901a803f000c812401d8006088a00dc0031ed9005e00190188027000c816401180063fea005d01d0007000c0a08003001600441c58015067204e40ba807e8023010c08a84cd2be607ea005c0030282000c740801503b204b400181410016012400580030086) (ReplayFast.packedGroup 2 0x976800500aa008c00a801d002e00043958021001e001c014874f002657cc01280ad31f2007c29784a70019000602a8023004e007400081bf309e219c41580550046007400b81390036007c056801900061694000808f0626009406583d709520e5443987db00164acc02980110832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37225 : (runProg 6 (evenMask 217) (s37225,get4 s37225 0) p37225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h72 h76 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z7183 u108 108),(R u1 Z3 1)⟩,⟨Z941,(R Z4374 u90 90),Z7758,Z941⟩,⟨Z1913,Z5276,Z1913,Z1913⟩,⟨Z2670,Z6272,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7291,(R u65 Z226 65)⟩,⟨(R Z1125 u88 88),Z4568,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2130,(R (R Z5422 u90 90) u102 102),Z2130,Z2130⟩,⟨(R u63 Z2820 63),Z6448,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3829,(R (R Z7495 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1399,(R (R Z4814 u72 72) u90 90),Z1399,Z1399⟩,⟨(R (R Z2266 u12 12) u60 60),Z5653,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3003 124),(R (R Z6918 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u94 Z714 94),Z4146,Z7596,(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3216 94),Z7060,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R (R (R Z7208 u24 24) u40 40) u88 88),(R u65 Z27 65)⟩,⟨Z985,Z4422,(R (R Z7798 u40 40) u108 108),Z985⟩,⟨(R Z1945 u40 40),Z5311,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2693 124),Z6344,(R u124 Z2693 124),(R u124 Z2693 124)⟩⟩,⟨⟨Z263,Z3684,Z7333,Z263⟩,⟨Z1239,Z4646,Z1239,Z1239⟩,⟨Z2147,Z5493,Z2147,Z2147⟩,⟨(R (R Z2883 u24 24) u40 40),Z6564,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3875,(R (R Z7522 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1465,(R (R Z4859 u72 72) u102 102),Z1465,Z1465⟩,⟨Z2340,(R Z5717 u102 102),Z2340,Z2340⟩,⟨(R u124 Z3099 124),(R (R Z6956 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4197 u90 90),Z7619,(R u79 Z747 79)⟩,⟨(R Z1761 u102 102),(R Z5194 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2540 113),Z6112,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3555,Z7228,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1031,(R Z4478 u102 102),(R Z7836 u108 108),Z1031⟩,⟨Z2015,Z5345,Z2015,Z2015⟩,⟨Z2750,(R (R Z6380 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7389 u108 108),(R u15 Z309 15)⟩,⟨Z1291,Z4726,Z1291,Z1291⟩,⟨Z2170,(R (R Z5542 u90 90) u102 102),Z2170,Z2170⟩,⟨(R u49 Z2914 49),Z6628,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3984 u72 72),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u15 Z619 15)⟩,⟨(R u94 Z1534 94),Z5073,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u48 Z2360 48),Z5742,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3127 63),(R Z7004 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4244,Z7658,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1800,Z5221,Z1800,Z1800⟩,⟨(R u113 Z2572 113),(R Z6152 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7132 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z7262,(R u65 Z128 65)⟩,⟨Z1072,(R Z4520 u102 102),Z1072,Z1072⟩,⟨Z2084,(R Z5383 u102 102),Z2084,Z2084⟩,⟨Z2783,Z6414,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z426 1),Z3771,Z7424,(R u1 Z426 1)⟩,⟨Z1366,(R (R Z4775 u72 72) u102 102),Z1366,Z1366⟩,⟨Z2198,(R Z5572 u90 90),Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z676,(R Z4038 u72 72),(R (R Z7556 u24 24) u88 88),Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5105 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5796 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3185,(R Z7028 u108 108),Z3185,Z3185⟩⟩,⟨⟨Z882,(R Z4314 u90 90),Z7687,Z882⟩,⟨Z1850,(R Z5249 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2622 113),Z6204,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R Z7158 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z7189,(R u1 Z9 1)⟩,⟨Z950,(R Z4380 u90 90),(R Z7762 u108 108),Z950⟩,⟨(R Z1922 u102 102),(R Z5280 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z2678 124),Z6292,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,(R (R Z7308 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1167,(R Z4592 u102 102),Z1167,Z1167⟩,⟨Z2135,Z5447,Z2135,Z2135⟩,⟨(R u127 Z2837 127),(R Z6468 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u12 12),Z3835,(R (R Z7499 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1425,(R (R Z4819 u72 72) u90 90),Z1425,Z1425⟩,⟨Z2304,Z5660,Z2304,Z2304⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨Z719,(R Z4155 u102 102),Z7604,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5150,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3220,(R (R Z7068 u24 24) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R (R Z7212 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z998,Z4438,(R Z7803 u108 108),Z998⟩,⟨Z1989,Z5320,Z1989,Z1989⟩,⟨(R u49 Z2706 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z281,Z3699,Z7341,Z281⟩,⟨Z1259,Z4661,Z1259,Z1259⟩,⟨Z2151,(R Z5521 u90 90),Z2151,Z2151⟩,⟨Z2888,(R Z6576 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z551 79)⟩,⟨(R u94 Z1478 94),(R Z4876 u72 72),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2344,(R Z5722 u102 102),Z2344,Z2344⟩,⟨(R u124 Z3110 124),Z6972,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4202,(R Z7624 u108 108),(R u79 Z751 79)⟩,⟨Z1770,(R Z5199 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R Z7100 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7234,(R u65 Z68 65)⟩,⟨Z1044,Z4488,(R Z7844 u108 108),Z1044⟩,⟨Z2025,Z5360,Z2025,Z2025⟩,⟨Z2762,(R (R Z6386 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R (R Z7398 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1298,(R (R Z4754 u72 72) u90 90),Z1298,Z1298⟩,⟨Z2180,(R Z5548 u90 90),Z2180,Z2180⟩,⟨(R u49 Z2929 49),(R Z6648 u40 40),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3998 u72 72),(R (R Z7544 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u94 Z1541 94),Z5078,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u48 Z2364 48),(R Z5753 u102 102),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3151 127),Z7010,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4262,(R Z7673 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5225 u90 90),Z1814,Z1814⟩,⟨(R u113 Z2576 113),Z6162,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7140 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3617,Z7268,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1082,Z4530,Z1082,Z1082⟩,⟨Z2096,(R Z5389 u102 102),Z2096,Z2096⟩,⟨Z2794,(R Z6422 u40 40),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7451,(R u65 Z441 65)⟩,⟨Z1376,(R Z4779 u72 72),Z1376,Z1376⟩,⟨(R Z2212 u47 47),Z5587,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2972,Z6891,Z2972,Z2972⟩⟩,⟨⟨(R Z695 u30 30),Z4122,(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5112 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,Z7034,Z3198,Z3198⟩⟩,⟨⟨Z889,Z4328,(R Z7741 u40 40),Z889⟩,⟨(R u68 Z1857 68),(R Z5259 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2633 113),(R Z6216 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3341,Z7162,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7195 u40 40),(R u65 Z19 65)⟩,⟨Z965,(R Z4396 u90 90),Z7766,Z965⟩,⟨Z1931,Z5291,Z1931,Z1931⟩,⟨(R u124 Z2682 124),Z6300,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z247,Z3668,(R (R Z7314 u24 24) u88 88),Z247⟩,⟨(R Z1176 u88 88),(R Z4602 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2139,Z5459,Z2139,Z2139⟩,⟨(R u127 Z2847 127),Z6492,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3848,(R (R Z7504 u24 24) u88 88),(R u76 Z496 76)⟩,⟨(R u124 Z1429 124),(R (R Z4825 u72 72) u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2318 u47 47),(R Z5679 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4168,Z7611,(R u15 Z732 15)⟩,⟨Z1734,(R Z5160 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3224,(R (R Z7086 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7218,(R u1 Z40 1)⟩,⟨(R u68 Z1006 68),Z4448,(R Z7811 u108 108),(R u68 Z1006 68)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5331 u90 90) u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2731 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3708,Z7359,(R (R Z296 u72 72) u102 102)⟩,⟨Z1274,Z4672,Z1274,Z1274⟩,⟨Z2155,(R Z5532 u90 90),Z2155,Z2155⟩,⟨Z2899,Z6596,Z2899,Z2899⟩⟩,⟨⟨(R u76 Z594 76),Z3886,(R (R Z7530 u24 24) u88 88),(R u76 Z594 76)⟩,⟨(R u94 Z1482 94),Z5058,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2349 48),Z5729,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u124 Z3119 124),Z6993,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4218 u102 102),Z7631,(R u79 Z755 79)⟩,⟨Z1783,Z5203,Z1783,Z1783⟩,⟨(R u49 Z2548 49),Z6136,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7251,Z88⟩,⟨Z1052,Z4502,Z7850,Z1052⟩,⟨Z2062,Z5368,Z2062,Z2062⟩,⟨Z2769,(R (R Z6392 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z3760,(R (R Z7403 u24 24) u88 88),(R (R Z375 u4 4) u40 40)⟩,⟨Z1308,(R Z4761 u72 72),Z1308,Z1308⟩,⟨(R Z2184 u108 108),(R (R Z5556 u90 90) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2940 113),Z6662,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4012 u72 72),(R (R (R Z7548 u24 24) u40 40) u88 88),(R u79 Z648 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z5082,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨Z2380,(R Z5758 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3162 127),(R (R Z7017 u40 40) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4278 u102 102),Z7677,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1820,(R Z5230 u90 90),Z1820,Z1820⟩,⟨(R u49 Z2595 49),Z6172,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7145 u40 40),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3632,Z7279,(R u76 (R u68 Z187 68) 76)⟩,⟨(R u94 Z1107 94),Z4542,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2108,Z5402,Z2108,Z2108⟩,⟨(R Z2802 u102 102),(R Z6430 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R Z7481 u108 108),(R u65 Z450 65)⟩,⟨Z1388,(R Z4786 u72 72),Z1388,Z1388⟩,⟨(R Z2236 u108 108),Z5601,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2986 u60 60),Z6905,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u94 Z703 94),Z4132,(R (R Z7564 u24 24) u88 88),(R u94 Z703 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5120,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5820,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3203 u30 30),Z7043,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z914 u90 90),Z4342,Z7746,(R Z914 u90 90)⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨Z2645,Z6236,Z2645,Z2645⟩,⟨Z3378,(R Z7166 u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R (R Z7203 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z970,(R Z4410 u90 90),Z7774,Z970⟩,⟨Z1941,Z5300,Z1941,Z1941⟩,⟨(R u124 Z2687 124),Z6328,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨Z258,Z3675,(R (R Z7318 u24 24) u88 88),Z258⟩,⟨Z1181,(R Z4620 u102 102),Z1181,Z1181⟩,⟨Z2143,(R Z5474 u102 102),Z2143,Z2143⟩,⟨Z2855,(R Z6544 u40 40),Z2855,Z2855⟩⟩,⟨⟨(R Z510 u90 90),Z3866,(R (R Z7508 u24 24) u88 88),(R Z510 u90 90)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z4852 u72 72),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2328,Z5710,Z2328,Z2328⟩,⟨(R u127 Z3057 127),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4186,(R Z7615 u40 40),(R u79 Z743 79)⟩,⟨Z1752,Z5175,Z1752,Z1752⟩,⟨(R u113 Z2536 113),Z6100,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R Z7222 u108 108),(R u1 Z44 1)⟩,⟨(R u68 Z1016 68),Z4466,(R Z7827 u40 40),(R u68 Z1016 68)⟩,⟨Z2007,(R Z5337 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2739 113),(R (R (R Z6373 u24 24) u40 40) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3721,(R Z7372 u108 108),Z300⟩,⟨(R Z1285 u90 90),Z4692,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2159,(R Z5536 u90 90),Z2159,Z2159⟩,⟨(R Z2909 u88 88),(R Z6612 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3930,(R (R Z7535 u24 24) u88 88),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1499,Z5066,Z1499,Z1499⟩,⟨Z2355,Z5735,Z2355,Z2355⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6997,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4228,Z7648,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1789,Z5211,Z1789,Z1789⟩,⟨(R u113 Z2568 113),(R Z6144 u40 40),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3262 127),Z7115,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,Z7255,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1063,Z4516,Z1063,Z1063⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z5375,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2774,(R (R Z6400 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3764,(R (R Z7408 u24 24) u88 88),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1355,(R Z4771 u72 72),Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R Z5566 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2952 113),(R Z6684 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4022 u72 72),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 Z659 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),Z5091,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R (R Z2395 u102 102) u112 112),Z5771,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),Z7023,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z864,Z4290,Z7682,Z864⟩,⟨(R (R Z1840 u4 4) u40 40),Z5237,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2606 49),Z6184,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z7150,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3639,(R Z7286 u108 108),(R u1 Z201 1)⟩,⟨(R u94 Z1119 94),(R Z4554 u102 102),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2115,Z5411,Z2115,Z2115⟩,⟨Z2806,Z6438,Z2806,Z2806⟩⟩,⟨⟨Z465,Z3817,(R (R Z7489 u24 24) u88 88),Z465⟩,⟨Z1393,(R (R Z4790 u72 72) u102 102),Z1393,Z1393⟩,⟨Z2241,(R Z5618 u102 102),Z2241,Z2241⟩,⟨(R Z2991 u60 60),(R Z6910 u40 40),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z708,Z4140,(R Z7573 u108 108),Z708⟩,⟨Z1659,(R Z5139 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3212 94),(R Z7048 u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z925,Z4350,(R Z7753 u40 40),Z925⟩,⟨Z1894,Z5269,Z1894,Z1894⟩,⟨Z2660,Z6248,Z2660,Z2660⟩,⟨Z3395,Z7172,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7186,(R u1 Z4 1)⟩,⟨Z943,(R Z4377 u90 90),(R Z7759 u108 108),Z943⟩,⟨(R Z1918 u102 102),(R Z5277 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2671 u60 60),(R Z6276 u108 108),(R Z2671 u60 60),(R Z2671 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7292,(R u65 Z227 65)⟩,⟨Z1129,Z4578,Z1129,Z1129⟩,⟨Z2131,(R Z5424 u90 90),Z2131,Z2131⟩,⟨(R u63 Z2824 63),Z6460,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3830,(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z482 u12 12)⟩,⟨Z1405,(R (R Z4815 u72 72) u90 90),Z1405,Z1405⟩,⟨Z2295,(R Z5654 u102 102),Z2295,Z2295⟩,⟨(R u124 Z3005 124),(R (R Z6932 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z715,Z4148,(R Z7598 u40 40),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5145,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,Z7062,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R (R Z7209 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R (R Z991 u4 4) u24 24),Z4426,(R Z7799 u40 40),(R (R Z991 u4 4) u24 24)⟩,⟨(R Z1948 u40 40),(R Z5313 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2696,Z6348,Z2696,Z2696⟩⟩,⟨⟨Z267,Z3686,Z7335,Z267⟩,⟨Z1241,Z4648,Z1241,Z1241⟩,⟨Z2148,(R Z5510 u90 90),Z2148,Z2148⟩,⟨(R (R Z2884 u24 24) u40 40),Z6566,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3878,(R (R Z7523 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1469 u30 30),(R Z4861 u72 72),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2341,(R Z5718 u102 102),Z2341,Z2341⟩,⟨(R u124 Z3101 124),(R (R Z6957 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4198 u90 90),Z7620,(R u79 Z748 79)⟩,⟨Z1762,Z5195,Z1762,Z1762⟩,⟨Z2541,(R (R Z6114 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z7097,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3560,Z7230,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1032,(R Z4480 u102 102),Z7839,Z1032⟩,⟨Z2016,Z5349,Z2016,Z2016⟩,⟨Z2753,(R (R (R Z6381 u24 24) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3738,Z7393,(R u15 Z320 15)⟩,⟨Z1292,Z4728,Z1292,Z1292⟩,⟨Z2171,(R Z5544 u90 90),Z2171,Z2171⟩,⟨(R u49 Z2917 49),(R Z6632 u40 40),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3986 u72 72),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u15 Z621 15)⟩,⟨(R u94 Z1535 94),(R Z5074 u90 90),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u48 Z2361 48),Z5744,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3128 63),Z7005,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4250,(R Z7662 u108 108),(R u79 Z787 79)⟩,⟨Z1809,(R Z5222 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6154,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),Z7133,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7263,(R u65 Z129 65)⟩,⟨Z1074,Z4522,Z1074,Z1074⟩,⟨Z2086,(R Z5384 u102 102),Z2086,Z2086⟩,⟨Z2788,Z6416,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7426,(R u65 Z434 65)⟩,⟨Z1369,(R Z4776 u72 72),Z1369,Z1369⟩,⟨Z2203,(R Z5574 u90 90),Z2203,Z2203⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨Z682,(R Z4040 u72 72),(R (R (R Z7557 u24 24) u88 88) u108 108),Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5106 u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5797 u102 102),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3189,(R Z7029 u108 108),Z3189,Z3189⟩⟩,⟨⟨Z886,Z4318,Z7733,Z886⟩,⟨(R u68 Z1851 68),Z5251,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2623 113),(R Z6206 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7190,(R u1 Z12 1)⟩,⟨Z960,(R (R Z4386 u90 90) u102 102),Z7763,Z960⟩,⟨Z1923,(R Z5282 u102 102),Z1923,Z1923⟩,⟨Z2679,(R (R Z6294 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z238 65),Z3663,(R (R Z7310 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1168,(R Z4593 u102 102),Z1168,Z1168⟩,⟨Z2136,Z5454,Z2136,Z2136⟩,⟨(R u127 Z2840 127),Z6472,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3842,(R (R Z7500 u24 24) u88 88),(R u76 Z486 76)⟩,⟨(R u76 Z1426 76),(R (R Z4820 u72 72) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z5662,Z2313,Z2313⟩,⟨(R u63 Z3036 63),(R Z6939 u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4156 u102 102),(R Z7605 u40 40),(R u15 Z726 15)⟩,⟨Z1712,(R Z5157 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3221 94),(R (R Z7082 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R Z7213 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4442,Z7806,(R u68 Z999 68)⟩,⟨Z1990,(R Z5327 u90 90),Z1990,Z1990⟩,⟨(R u49 Z2707 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z290,Z3701,Z7353,Z290⟩,⟨Z1260,Z4662,Z1260,Z1260⟩,⟨Z2152,(R (R Z5523 u90 90) u102 102),Z2152,Z2152⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z556 79),Z3882,(R (R Z7527 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u94 Z1479 94),(R Z4884 u72 72),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2345,(R Z5724 u102 102),Z2345,Z2345⟩,⟨(R u124 Z3112 124),Z6974,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4204,(R Z7626 u108 108),(R u79 Z752 79)⟩,⟨Z1772,Z5200,Z1772,Z1772⟩,⟨(R u49 Z2545 49),Z6122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),Z7101,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7236,(R u65 Z69 65)⟩,⟨Z1046,Z4490,(R Z7845 u108 108),Z1046⟩,⟨Z2027,(R Z5364 u102 102),Z2027,Z2027⟩,⟨Z2764,(R (R Z6388 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R (R Z7399 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1302,(R Z4757 u72 72),Z1302,Z1302⟩,⟨Z2181,(R (R Z5551 u90 90) u102 102),Z2181,Z2181⟩,⟨(R u49 Z2930 49),(R Z6652 u40 40),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4002 u72 72),(R (R Z7545 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u94 Z1542 94),(R Z5079 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2367,(R Z5754 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z7011 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4266,Z7674,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R (R Z5226 u90 90) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2577 113),Z6164,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7141,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3618,(R Z7275 u40 40),(R u68 Z177 68)⟩,⟨Z1083,Z4532,Z1083,Z1083⟩,⟨Z2104,Z5394,Z2104,Z2104⟩,⟨Z2797,(R Z6424 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z446 65),Z3797,Z7459,(R u65 Z446 65)⟩,⟨Z1381,(R Z4781 u72 72),Z1381,Z1381⟩,⟨(R Z2214 u47 47),Z5591,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2982,(R Z6896 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z696 u30 30),Z4124,(R (R Z7561 u24 24) u88 88),(R Z696 u30 30)⟩,⟨Z1606,(R Z5114 u90 90),Z1606,Z1606⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z5806 u102 102),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R Z3199 u30 30),Z7035,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z911 u90 90),Z4332,Z7742,(R Z911 u90 90)⟩,⟨(R u68 Z1860 68),Z5260,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2634 113),Z6220,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,(R Z7163 u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7197 u108 108),(R u65 Z20 65)⟩,⟨Z966,(R Z4400 u90 90),Z7767,Z966⟩,⟨Z1932,Z5292,Z1932,Z1932⟩,⟨(R u124 Z2684 124),Z6312,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z249,Z3670,(R (R (R Z7315 u24 24) u88 88) u108 108),Z249⟩,⟨(R Z1177 u88 88),(R Z4604 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2140,Z5463,Z2140,Z2140⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3849,(R (R (R Z7505 u24 24) u40 40) u88 88),(R u76 Z498 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z4827 u72 72),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R Z2319 u47 47),Z5688,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4170,(R Z7612 u40 40),(R u15 Z735 15)⟩,⟨Z1735,(R Z5162 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6082 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,Z7219,(R u1 Z41 1)⟩,⟨(R u68 Z1010 68),Z4450,Z7813,(R u68 Z1010 68)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5332 u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2732 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3710,Z7361,(R (R Z297 u72 72) u102 102)⟩,⟨Z1280,Z4676,Z1280,Z1280⟩,⟨Z2156,(R (R Z5533 u90 90) u102 102),Z2156,Z2156⟩,⟨Z2906,Z6600,Z2906,Z2906⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z3895 u72 72),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u94 Z1483 94),Z5062,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2350 48),Z5731,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6994 u40 40),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4220 u102 102),Z7644,(R u79 Z757 79)⟩,⟨Z1785,Z5205,Z1785,Z1785⟩,⟨(R u49 Z2549 49),Z6138,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z7106,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R Z7252 u108 108),(R u1 Z104 1)⟩,⟨Z1053,Z4510,Z7852,Z1053⟩,⟨(R (R Z2077 u102 102) u112 112),Z5370,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2770,(R (R Z6394 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3761,(R (R (R Z7404 u24 24) u40 40) u88 88),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z4768 u72 72),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2185 u108 108),(R (R Z5558 u90 90) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2943 113),Z6668,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4014 u72 72) u102 102),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u79 Z656 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5083,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2381,(R Z5760 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3163 127),(R Z7018 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4280 u102 102),(R Z7678 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R Z5232 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2596 49),Z6176,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7146,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3633,(R Z7283 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨(R u94 Z1110 94),Z4544,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2110,Z5405,Z2110,Z2110⟩,⟨(R Z2803 u102 102),(R Z6432 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R Z7482 u108 108),(R u65 Z452 65)⟩,⟨Z1389,(R Z4787 u72 72),Z1389,Z1389⟩,⟨(R Z2237 u108 108),Z5603,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2988 u60 60),Z6907,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4134 u90 90),(R (R Z7565 u24 24) u88 88),(R u94 Z705 94)⟩,⟨(R Z1631 u24 24),Z5127,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z5844,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3208,Z7044,Z3208,Z3208⟩⟩,⟨⟨(R Z915 u90 90),Z4343,(R (R Z7749 u40 40) u108 108),(R Z915 u90 90)⟩,⟨Z1873,Z5265,Z1873,Z1873⟩,⟨Z2647,(R (R Z6238 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3380,Z7167,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R (R Z7205 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z972,(R Z4411 u90 90),(R Z7782 u108 108),Z972⟩,⟨Z1942,Z5302,Z1942,Z1942⟩,⟨(R u124 Z2688 124),(R Z6332 u108 108),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨Z260,Z3680,(R (R Z7319 u24 24) u88 88),Z260⟩,⟨Z1235,Z4624,Z1235,Z1235⟩,⟨Z2144,Z5481,Z2144,Z2144⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨Z512,Z3868,(R (R Z7509 u24 24) u88 88),Z512⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z4854 u72 72),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨Z2329,Z5711,Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4188,(R Z7616 u40 40),(R u79 Z744 79)⟩,⟨Z1758,Z5178,Z1758,Z1758⟩,⟨(R u113 Z2537 113),Z6104,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7091 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,Z7223,(R u1 Z45 1)⟩,⟨(R Z1018 u88 88),Z4468,(R Z7833 u108 108),(R Z1018 u88 88)⟩,⟨Z2009,Z5341,Z2009,Z2009⟩,⟨(R u113 Z2743 113),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3726,(R Z7383 u108 108),(R u15 Z302 15)⟩,⟨(R Z1286 u90 90),Z4698,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2167,(R Z5537 u90 90),Z2167,Z2167⟩,⟨(R Z2910 u88 88),Z6616,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3931,(R (R Z7536 u24 24) u88 88),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u94 Z1528 94),Z5068,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2356,Z5737,Z2356,Z2356⟩,⟨Z3124,Z6998,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z766 15),Z4232,Z7650,(R u15 Z766 15)⟩,⟨Z1796,(R Z5213 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6146,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),Z7129,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3593,Z7256,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1069,(R Z4517 u102 102),Z1069,Z1069⟩,⟨(R (R Z2081 u72 72) u112 112),Z5379,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2776,Z6402,Z2776,Z2776⟩⟩,⟨⟨Z406,Z3765,(R (R Z7409 u24 24) u88 88),Z406⟩,⟨Z1356,(R Z4772 u72 72),Z1356,Z1356⟩,⟨Z2189,(R Z5567 u90 90),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R Z6688 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4024 u72 72),(R (R Z7553 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5093 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5773,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3175,Z7024,Z3175,Z3175⟩⟩,⟨⟨Z875,Z4294,Z7683,Z875⟩,⟨(R (R Z1844 u4 4) u40 40),Z5240,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u49 Z2608 49),Z6188,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,(R (R Z7153 u40 40) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3641,Z7287,(R u1 Z213 1)⟩,⟨(R u94 Z1120 94),Z4560,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2116,Z5416,Z2116,Z2116⟩,⟨(R u63 Z2808 63),Z6442,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z476,Z3823,(R (R Z7491 u24 24) u88 88),Z476⟩,⟨Z1394,(R Z4793 u72 72),Z1394,Z1394⟩,⟨(R u48 Z2243 48),(R Z5620 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u124 Z2992 124),(R Z6912 u108 108),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u94 Z709 94),Z4142,Z7574,(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6036,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3213 94),Z7050,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z926,Z4358,(R Z7754 u108 108),Z926⟩,⟨Z1896,Z5270,Z1896,Z1896⟩,⟨Z2666,Z6256,Z2666,Z2666⟩,⟨Z3397,(R (R Z7174 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z7187,(R u1 Z5 1)⟩,⟨Z948,(R Z4378 u90 90),(R Z7760 u108 108),Z948⟩,⟨(R Z1919 u102 102),(R Z5278 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2672 u60 60),Z6280,(R Z2672 u60 60),(R Z2672 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R (R Z7293 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z4588,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2133,(R Z5430 u90 90),Z2133,Z2133⟩,⟨(R u63 Z2826 63),Z6464,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3831,(R (R Z7497 u24 24) u88 88),(R Z483 u12 12)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z4816 u72 72) u90 90),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2300,Z5656,Z2300,Z2300⟩,⟨Z3008,Z6934,Z3008,Z3008⟩⟩,⟨⟨(R u94 Z716 94),Z4152,Z7599,(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6050,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3218 94),Z7065,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R (R Z7210 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z995 u4 4) u24 24),Z4427,(R Z7800 u40 40),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z1950 u40 40),Z5315,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2700,(R (R Z6350 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z270,Z3688,Z7337,Z270⟩,⟨Z1242,Z4652,Z1242,Z1242⟩,⟨Z2149,(R Z5514 u90 90),Z2149,Z2149⟩,⟨(R (R Z2885 u24 24) u40 40),Z6568,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3879,(R (R (R Z7524 u24 24) u40 40) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1470 u30 30),(R (R Z4869 u72 72) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2342,(R Z5719 u102 102),Z2342,Z2342⟩,⟨(R u124 Z3106 124),(R (R Z6958 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4199 u90 90),Z7622,(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z5196,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2542 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),Z7098,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,(R Z7231 u40 40),(R u65 Z66 65)⟩,⟨Z1037,Z4482,Z7841,Z1037⟩,⟨Z2019,Z5352,Z2019,Z2019⟩,⟨Z2755,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3739,Z7395,(R u79 Z340 79)⟩,⟨Z1296,(R Z4751 u72 72),Z1296,Z1296⟩,⟨Z2172,(R Z5545 u90 90),Z2172,Z2172⟩,⟨(R u49 Z2920 49),(R (R Z6636 u40 40) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3990 u72 72),(R (R Z7542 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u94 Z1536 94),Z5075,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 Z2362 48),Z5746,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3138 63),Z7007,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4252,Z7665,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1812,(R Z5223 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2574 113),Z6156,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7135,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7264,(R u65 Z130 65)⟩,⟨Z1075,Z4524,Z1075,Z1075⟩,⟨Z2087,(R Z5385 u102 102),Z2087,Z2087⟩,⟨Z2790,Z6418,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R Z7429 u108 108),(R u65 Z437 65)⟩,⟨Z1371,(R Z4777 u72 72),Z1371,Z1371⟩,⟨Z2204,(R Z5580 u90 90),Z2204,Z2204⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨Z689,(R Z4046 u72 72),(R (R (R Z7558 u24 24) u88 88) u108 108),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5108 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5799 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3191,Z7031,Z3191,Z3191⟩⟩,⟨⟨Z887,Z4322,(R Z7736 u108 108),Z887⟩,⟨(R u68 Z1854 68),Z5255,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2624 113),(R Z6208 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,Z7160,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,Z7192,(R u1 Z15 1)⟩,⟨Z961,(R (R Z4388 u90 90) u102 102),Z7764,Z961⟩,⟨Z1929,(R Z5284 u102 102),Z1929,Z1929⟩,⟨Z2680,(R (R Z6296 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R (R Z7311 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1171,(R Z4594 u102 102),Z1171,Z1171⟩,⟨Z2137,(R Z5455 u102 102),Z2137,Z2137⟩,⟨(R u127 Z2841 127),(R Z6476 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3843,(R (R Z7502 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u124 Z1427 124),(R (R Z4821 u72 72) u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2316 u47 47),(R Z5663 u102 102),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3037 63),(R Z6941 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4158,Z7606,(R u15 Z728 15)⟩,⟨Z1723,(R Z5158 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3222 94),(R (R Z7083 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R Z7214 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4444,(R Z7808 u108 108),(R u68 Z1004 68)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5329 u90 90),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u49 Z2719 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3703,Z7356,(R Z294 u72 72)⟩,⟨Z1261,Z4663,Z1261,Z1261⟩,⟨Z2153,(R Z5525 u90 90),Z2153,Z2153⟩,⟨Z2896,(R Z6584 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z557 79),Z3884,(R (R Z7528 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R u94 Z1480 94),(R Z4886 u72 72),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2347,Z5725,Z2347,Z2347⟩,⟨(R u124 Z3115 124),Z6980,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z753 79),Z4206,Z7627,(R u79 Z753 79)⟩,⟨Z1773,Z5201,Z1773,Z1773⟩,⟨(R u49 Z2546 49),Z6132,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),(R Z7102 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7248,(R u65 Z70 65)⟩,⟨Z1048,Z4492,(R Z7846 u108 108),Z1048⟩,⟨Z2028,Z5366,Z2028,Z2028⟩,⟨Z2767,(R (R Z6389 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z346 79),Z3758,(R (R Z7401 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1303,(R Z4758 u72 72),Z1303,Z1303⟩,⟨Z2182,(R (R Z5552 u90 90) u102 102),Z2182,Z2182⟩,⟨(R u49 Z2932 49),(R Z6656 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4006 u72 72),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u79 Z646 79)⟩,⟨(R u94 Z1546 94),Z5080,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2368,(R Z5755 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3153 127),Z7012,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4270,Z7675,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5228 u90 90),Z1817,Z1817⟩,⟨Z2593,Z6166,Z2593,Z2593⟩,⟨(R u127 Z3292 127),Z7142,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3619,(R Z7277 u40 40),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1086,Z4534,Z1086,Z1086⟩,⟨Z2105,Z5398,Z2105,Z2105⟩,⟨(R Z2800 u102 102),Z6426,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R Z7463 u108 108),(R u65 Z447 65)⟩,⟨Z1382,(R Z4783 u72 72),Z1382,Z1382⟩,⟨Z2230,Z5598,Z2230,Z2230⟩,⟨Z2983,Z6898,Z2983,Z2983⟩⟩,⟨⟨(R Z697 u30 30),Z4126,(R (R Z7562 u24 24) u88 88),(R Z697 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5116,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z5810 u102 102),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R Z3200 u30 30),(R (R Z7039 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4334 u102 102),(R Z7743 u108 108),(R Z912 u90 90)⟩,⟨(R u68 Z1863 68),Z5261,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2635 113),Z6228,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7164 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7199,(R u65 Z21 65)⟩,⟨Z967,(R Z4402 u90 90),Z7768,Z967⟩,⟨Z1933,Z5295,Z1933,Z1933⟩,⟨Z2685,Z6316,Z2685,Z2685⟩⟩,⟨⟨Z251,Z3671,(R (R Z7316 u24 24) u88 88),Z251⟩,⟨(R Z1179 u88 88),(R Z4610 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,(R Z5464 u102 102),Z2141,Z2141⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3854,(R (R Z7506 u24 24) u88 88),(R u76 Z500 76)⟩,⟨(R u76 Z1437 76),(R Z4838 u72 72),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2326,Z5690,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4172,(R (R Z7613 u40 40) u108 108),(R (R u15 Z741 15) u47 47)⟩,⟨Z1736,(R Z5164 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z6084 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7220 u40 40),(R u1 Z42 1)⟩,⟨Z1011,Z4458,(R (R Z7825 u40 40) u108 108),Z1011⟩,⟨Z2004,(R Z5333 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2733 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3716,Z7364,(R Z298 u102 102)⟩,⟨(R Z1282 u90 90),Z4682,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2157,(R Z5534 u90 90),Z2157,Z2157⟩,⟨(R Z2907 u88 88),(R Z6604 u40 40),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z3911,(R (R Z7533 u24 24) u88 88),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1490,(R Z5064 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2351 48),Z5732,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6995,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z760 15),Z4224,Z7646,(R u15 Z760 15)⟩,⟨Z1786,Z5207,Z1786,Z1786⟩,⟨(R u49 Z2550 49),Z6140,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),(R Z7111 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,Z7253,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1057,Z4512,Z1057,Z1057⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z5372,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2771,(R (R Z6396 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3762,(R (R (R Z7406 u24 24) u88 88) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,(R Z4769 u72 72),Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R Z5559 u90 90),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4016 u72 72) u102 102),(R (R (R Z7550 u24 24) u40 40) u88 88),(R u79 Z657 79)⟩,⟨(R u94 Z1550 94),Z5085,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2384,Z5768,Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z7019 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4282,(R Z7680 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,(R Z5234 u90 90),Z1826,Z1826⟩,⟨(R u49 Z2597 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3299 127),(R Z7147 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z194,Z3635,(R Z7284 u108 108),Z194⟩,⟨(R u94 Z1111 94),Z4550,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2112,Z5407,Z2112,Z2112⟩,⟨(R Z2804 u102 102),Z6434,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z455,Z3814,Z7483,Z455⟩,⟨Z1390,(R Z4788 u72 72),Z1390,Z1390⟩,⟨(R Z2238 u108 108),Z5605,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2989 u60 60),Z6908,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z706,(R Z4136 u90 90),(R (R Z7566 u24 24) u88 88),Z706⟩,⟨(R u94 Z1645 94),Z5131,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2509 49),Z5851,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3210 94),(R Z7046 u40 40),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z917,Z4344,(R Z7750 u40 40),Z917⟩,⟨Z1885,Z5267,Z1885,Z1885⟩,⟨Z2654,(R (R Z6240 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3392,Z7168,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R (R Z7206 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z974,(R Z4418 u90 90),(R Z7788 u108 108),Z974⟩,⟨Z1943,Z5304,Z1943,Z1943⟩,⟨(R u124 Z2690 124),Z6334,(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨Z261,Z3682,Z7320,Z261⟩,⟨Z1236,Z4630,Z1236,Z1236⟩,⟨Z2145,Z5488,Z2145,Z2145⟩,⟨Z2860,(R Z6552 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3873,(R (R Z7510 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1447,(R Z4856 u72 72),Z1447,Z1447⟩,⟨Z2330,Z5712,Z2330,Z2330⟩,⟨(R u127 Z3062 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4190,(R Z7617 u40 40),(R u79 Z745 79)⟩,⟨(R Z1759 u102 102),Z5186,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2538 113),Z6108,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3543,Z7224,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4470,(R Z7834 u108 108),Z1023⟩,⟨Z2010,(R Z5343 u102 102),Z2010,Z2010⟩,⟨(R u113 Z2744 113),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,Z7385,(R u15 Z305 15)⟩,⟨Z1287,Z4706,Z1287,Z1287⟩,⟨Z2168,(R Z5539 u90 90),Z2168,Z2168⟩,⟨(R Z2911 u88 88),Z6622,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z3978 u72 72),(R (R Z7537 u24 24) u88 88),(R (R u76 Z614 76) u108 108)⟩,⟨(R u94 Z1529 94),Z5070,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2358,Z5738,Z2358,Z2358⟩,⟨(R u63 Z3125 63),Z6999,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4234,Z7651,(R u48 (R u15 Z767 15) 48)⟩,⟨Z1798,Z5214,Z1798,Z1798⟩,⟨(R u113 Z2570 113),Z6148,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3264,(R Z7130 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R Z7260 u108 108),(R u65 Z126 65)⟩,⟨Z1070,(R Z4518 u102 102),Z1070,Z1070⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5381,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2778,Z6410,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R (R Z7410 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1361,(R Z4773 u72 72),Z1361,Z1361⟩,⟨Z2191,(R Z5569 u90 90),Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z6690,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z669,(R Z4026 u72 72),(R (R Z7554 u24 24) u88 88),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5095,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u112 112),Z5787,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3177,Z7025,Z3177,Z3177⟩⟩,⟨⟨Z878,Z4302,Z7685,Z878⟩,⟨Z1845,Z5244,Z1845,Z1845⟩,⟨(R u49 Z2610 49),Z6196,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z7156 u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3642,Z7288,(R u65 Z221 65)⟩,⟨Z1121,Z4562,Z1121,Z1121⟩,⟨Z2121,(R Z5418 u90 90),Z2121,Z2121⟩,⟨(R u63 Z2814 63),Z6444,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z478,Z3826,(R (R Z7492 u24 24) u88 88),Z478⟩,⟨Z1395,(R Z4796 u72 72),Z1395,Z1395⟩,⟨(R u48 Z2247 48),(R Z5624 u102 102),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 Z2994 124),Z6913,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u94 Z711 94),Z4144,Z7576,(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6040,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,(R (R Z7054 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z934,Z4360,Z7755,Z934⟩,⟨Z1911,Z5271,Z1911,Z1911⟩,⟨(R Z2668 u60 60),Z6260,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3399,Z7175,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R (R Z7188 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z949,(R Z4379 u90 90),(R Z7761 u108 108),Z949⟩,⟨(R Z1920 u102 102),(R Z5279 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2673 u60 60),Z6288,(R Z2673 u60 60),(R Z2673 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R (R Z7307 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z4590 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2134,Z5436,Z2134,Z2134⟩,⟨(R u127 Z2834 127),(R Z6466 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z484,Z3832,(R (R Z7498 u24 24) u88 88),Z484⟩,⟨(R (R Z1420 u12 12) u60 60),(R (R (R Z4817 u72 72) u90 90) u102 102),(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨Z2303,Z5658,Z2303,Z2303⟩,⟨(R Z3016 u90 90),Z6936,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4154 u102 102),Z7601,(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6052,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3219 94),Z7067,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z7211 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R Z996 u4 4) u24 24),Z4428,(R Z7801 u40 40),(R (R Z996 u4 4) u24 24)⟩,⟨Z1977,Z5316,Z1977,Z1977⟩,⟨(R u49 Z2701 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z272,Z3697,Z7339,Z272⟩,⟨Z1248,Z4656,Z1248,Z1248⟩,⟨Z2150,(R Z5518 u90 90),Z2150,Z2150⟩,⟨Z2886,Z6572,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3880,(R (R Z7525 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1471 u30 30),(R (R Z4871 u72 72) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2343,(R Z5720 u102 102),Z2343,Z2343⟩,⟨(R u124 Z3108 124),(R Z6964 u40 40),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4200 u90 90),(R Z7623 u108 108),(R u79 Z750 79)⟩,⟨Z1765,Z5197,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6118,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),Z7099,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7233 u108 108),(R u65 Z67 65)⟩,⟨Z1038,Z4486,(R Z7843 u108 108),Z1038⟩,⟨Z2024,Z5356,Z2024,Z2024⟩,⟨Z2761,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7396,(R u79 Z341 79)⟩,⟨Z1297,(R Z4752 u72 72),Z1297,Z1297⟩,⟨Z2179,(R Z5546 u90 90),Z2179,Z2179⟩,⟨(R u49 Z2921 49),(R Z6640 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z3994 u72 72) u90 90),(R (R Z7543 u24 24) u88 88),(R u15 Z631 15)⟩,⟨(R u94 Z1540 94),Z5077,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u48 Z2363 48),Z5751,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3140 63),(R Z7009 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z811,(R Z4258 u90 90),(R Z7672 u40 40),Z811⟩,⟨Z1813,(R Z5224 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z6158,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3616,(R Z7267 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1076,Z4528,Z1076,Z1076⟩,⟨Z2095,(R Z5387 u102 102),Z2095,Z2095⟩,⟨Z2792,Z6420,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),Z3793,Z7432,(R u65 Z440 65)⟩,⟨Z1375,(R Z4778 u72 72),Z1375,Z1375⟩,⟨(R Z2211 u47 47),(R Z5585 u90 90),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2971,(R (R Z6887 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z694 u30 30),(R Z4048 u72 72),(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5110 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,Z7032,Z3194,Z3194⟩⟩,⟨⟨Z888,Z4326,Z7739,Z888⟩,⟨Z1856,Z5258,Z1856,Z1856⟩,⟨(R u113 Z2632 113),Z6212,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3335,Z7161,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7193,(R u1 Z18 1)⟩,⟨Z964,(R Z4394 u90 90),Z7765,Z964⟩,⟨Z1930,Z5289,Z1930,Z1930⟩,⟨(R u124 Z2681 124),Z6298,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z244,Z3666,(R (R (R Z7313 u24 24) u40 40) u88 88),Z244⟩,⟨Z1174,(R Z4596 u102 102),Z1174,Z1174⟩,⟨Z2138,Z5457,Z2138,Z2138⟩,⟨(R u127 Z2846 127),Z6488,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z492,Z3847,(R (R Z7503 u24 24) u88 88),Z492⟩,⟨(R u76 Z1428 76),(R (R Z4823 u72 72) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2317 u47 47),(R Z5675 u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6943,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4164,Z7608,(R u15 Z731 15)⟩,⟨Z1733,(R Z5159 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2531 113),(R Z6076 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u94 Z3223 94),(R (R Z7085 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z7217,Z35⟩,⟨Z1005,Z4446,(R Z7810 u108 108),Z1005⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5330 u90 90),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2727 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3706,(R Z7357 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1273,Z4664,Z1273,Z1273⟩,⟨Z2154,(R Z5529 u90 90),Z2154,Z2154⟩,⟨Z2897,Z6588,Z2897,Z2897⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3885,(R (R Z7529 u24 24) u88 88),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u94 Z1481 94),Z5057,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2348,Z5727,Z2348,Z2348⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6992,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z754 79),Z4210,Z7629,(R u79 Z754 79)⟩,⟨Z1774,Z5202,Z1774,Z1774⟩,⟨(R u49 Z2547 49),Z6134,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),Z7103,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,Z7249,(R u65 Z71 65)⟩,⟨Z1051,Z4494,(R Z7848 u108 108),Z1051⟩,⟨Z2029,Z5367,Z2029,Z2029⟩,⟨Z2768,(R (R Z6390 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z349 u72 72),Z3759,(R (R Z7402 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1304,(R (R Z4759 u72 72) u102 102),Z1304,Z1304⟩,⟨(R Z2183 u108 108),(R (R Z5554 u90 90) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2935,Z6660,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z647 79),(R Z4008 u72 72),(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),(R u79 Z647 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5081,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2373,(R Z5756 u102 102),Z2373,Z2373⟩,⟨(R u127 Z3154 127),Z7014,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4272,Z7676,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R Z5229 u90 90),Z1818,Z1818⟩,⟨Z2594,Z6168,Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z7144,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3620,(R Z7278 u108 108),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z2107,Z5400,Z2107,Z2107⟩,⟨Z2801,Z6428,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),Z3810,Z7476,(R u65 Z449 65)⟩,⟨Z1387,(R (R Z4785 u72 72) u90 90),Z1387,Z1387⟩,⟨Z2235,(R Z5599 u102 102),Z2235,Z2235⟩,⟨Z2984,(R (R Z6903 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z702,Z4130,(R (R Z7563 u24 24) u88 88),Z702⟩,⟨(R Z1629 u30 30),(R Z5118 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5815 u102 102),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R Z3201 u30 30),Z7040,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z913,(R Z4336 u102 102),Z7744,Z913⟩,⟨(R Z1865 u108 108),Z5262,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2636 113),Z6232,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z7165 u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R Z7202 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z969,(R Z4409 u90 90),(R Z7771 u108 108),Z969⟩,⟨Z1934,Z5297,Z1934,Z1934⟩,⟨Z2686,Z6320,Z2686,Z2686⟩⟩,⟨⟨Z256,Z3672,(R (R Z7317 u24 24) u88 88),Z256⟩,⟨(R Z1180 u88 88),(R Z4618 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z5466,Z2142,Z2142⟩,⟨(R u127 Z2852 127),(R Z6541 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z503,Z3861,(R (R (R Z7507 u24 24) u88 88) u108 108),Z503⟩,⟨(R u124 Z1438 124),(R (R Z4850 u72 72) u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2327,(R Z5708 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3056 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4178,(R Z7614 u40 40),(R u79 Z742 79)⟩,⟨Z1737,Z5173,Z1737,Z1737⟩,⟨(R u113 Z2535 113),Z6096,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,Z7221,(R u1 Z43 1)⟩,⟨(R u68 Z1012 68),Z4460,(R (R Z7826 u40 40) u108 108),(R u68 Z1012 68)⟩,⟨Z2006,(R Z5335 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2738 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3719,(R Z7365 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1283 u90 90),Z4684,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2158,(R Z5535 u90 90),Z2158,Z2158⟩,⟨(R Z2908 u88 88),Z6608,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z603 76),Z3927,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u76 Z603 76)⟩,⟨Z1491,Z5065,Z1491,Z1491⟩,⟨(R u48 Z2352 48),Z5733,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6996 u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z761 15),Z4226,(R Z7647 u108 108),(R u15 Z761 15)⟩,⟨Z1788,(R Z5208 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R Z6142 u40 40),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),(R Z7113 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,Z7254,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1059,Z4514,Z1059,Z1059⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5373 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2773,(R (R Z6398 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3763,(R (R Z7407 u24 24) u88 88),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1343,(R (R Z4770 u72 72) u90 90),Z1343,Z1343⟩,⟨Z2187,(R Z5560 u90 90),Z2187,Z2187⟩,⟨(R u113 Z2947 113),(R Z6676 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4018 u72 72),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u79 Z658 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5087,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2393,Z5769,Z2393,Z2393⟩,⟨(R u127 Z3165 127),(R Z7020 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4288,(R Z7681 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1832,Z5236,Z1832,Z1832⟩,⟨(R u49 Z2598 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3637,(R Z7285 u108 108),(R u1 Z200 1)⟩,⟨Z1112,Z4552,Z1112,Z1112⟩,⟨Z2113,Z5409,Z2113,Z2113⟩,⟨(R Z2805 u102 102),Z6436,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z459,Z3816,Z7486,Z459⟩,⟨Z1392,(R Z4789 u72 72),Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z5610,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,Z6909,Z2990,Z2990⟩⟩,⟨⟨(R u94 Z707 94),Z4138,(R Z7571 u40 40),(R u94 Z707 94)⟩,⟨(R Z1657 u88 88),Z5138,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2511 49),Z5856,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩,⟨⟨Z922,Z4346,(R Z7752 u40 40),Z922⟩,⟨Z1886,(R Z5268 u102 102),Z1886,Z1886⟩,⟨Z2657,Z6244,Z2657,Z2657⟩,⟨Z3393,Z7171,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R (R Z7207 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z979,(R Z4420 u90 90),(R Z7789 u108 108),Z979⟩,⟨Z1944,Z5306,Z1944,Z1944⟩,⟨(R u124 Z2691 124),Z6336,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z262,Z3683,Z7331,Z262⟩,⟨Z1238,Z4638,Z1238,Z1238⟩,⟨Z2146,Z5491,Z2146,Z2146⟩,⟨(R (R Z2882 u24 24) u40 40),Z6556,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3874,(R (R Z7511 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1464,(R Z4858 u72 72),Z1464,Z1464⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4196,(R Z7618 u108 108),(R u79 Z746 79)⟩,⟨(R Z1760 u102 102),Z5193,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2539 113),Z6110,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3249 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3553,Z7226,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1025,Z4472,(R Z7835 u108 108),Z1025⟩,⟨Z2013,Z5344,Z2013,Z2013⟩,⟨(R u113 Z2745 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7387,(R u15 Z308 15)⟩,⟨Z1290,Z4708,Z1290,Z1290⟩,⟨Z2169,(R Z5541 u90 90),Z2169,Z2169⟩,⟨Z2912,Z6624,Z2912,Z2912⟩⟩,⟨⟨Z618,(R Z3982 u72 72),(R (R Z7538 u24 24) u88 88),Z618⟩,⟨(R u94 Z1530 94),Z5072,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u48 Z2359 48),Z5740,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3126 63),Z7001,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4242,Z7656,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1799,Z5215,Z1799,Z1799⟩,⟨(R u113 Z2571 113),(R Z6150 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7261,(R u65 Z127 65)⟩,⟨Z1071,(R Z4519 u102 102),Z1071,Z1071⟩,⟨Z2083,(R Z5382 u102 102),Z2083,Z2083⟩,⟨Z2781,Z6412,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R Z7416 u40 40),(R u1 Z415 1)⟩,⟨Z1364,(R Z4774 u72 72),Z1364,Z1364⟩,⟨Z2197,(R Z5571 u90 90),Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z6696,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z671,(R Z4030 u72 72),(R (R Z7555 u24 24) u88 88),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5104 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5789 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3183,(R Z7027 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z881,Z4310,Z7686,Z881⟩,⟨(R u68 Z1848 68),Z5247,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2621 113),Z6200,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z7157 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,Z7290,(R u65 Z225 65)⟩,⟨(R u94 Z1122 94),Z4564,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2122,(R Z5421 u90 90),Z2122,Z2122⟩,⟨(R u63 Z2815 63),Z6446,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3828,(R (R (R Z7494 u24 24) u40 40) u88 88),(R Z480 u12 12)⟩,⟨Z1396,(R Z4806 u72 72),Z1396,Z1396⟩,⟨(R u48 Z2253 48),Z5633,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u124 Z3002 124),Z6914,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u94 Z713 94),Z4145,(R Z7592 u108 108),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2521 49),Z6042,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3215,Z7058,Z3215,Z3215⟩⟩,⟨⟨Z935,Z4366,Z7757,Z935⟩,⟨Z1912,Z5274,Z1912,Z1912⟩,⟨(R Z2669 u60 60),Z6264,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37225 ok37225)
