import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694357259911184) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 1116998268757901376) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 1044950569250971730) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 120959567364166) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342520455) (lf 1135012670153392192) (lf 11342520455) (lf 11342520455)) (node (lf 1400875) (lf 1004392886252634124) (lf 1400875) (lf 1400875)) (node (lf 64327403610133) (lf 81373255860236) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298289549712696230074) (lf 891820483728162884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88520417976457) (lf 100066027552796) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 1004421475165995044) (lf 102816619585683) (lf 102816619585683)) (node (lf 942181) (lf 990873288056635412) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 6107389979) (lf 783720898799976492) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1044932977064927282) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 7748515307749944885286) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 14362001492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970471896088716) (lf 630578718380752904) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147479) (lf 120960775323736) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 1004423672578670604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 127552744914956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 8117540277710028996676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161191059) (lf 1134992876326518812) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 122606955495466) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 107763145932836) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 51131384569877) (lf 11543412780) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 122608700391484) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 134151828045866) (lf 15906726061) (lf 15906726061)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 837764099630121004) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 12818571320) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 9127264264) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 127550328635448) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11611021453) (lf 9150359758868735950864) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 882810540257738772) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003542139091) (lf 7748371182666264117268) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 9003056051943247773766) (lf 2105591) (lf 2105591))) (node (node (lf 1220755) (lf 8855211866882985787432) (lf 1220755) (lf 1220755)) (node (lf 1405189058262908968) (lf 13154902084) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15638257831) (lf 882795692287361060) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 990879889489084564) (lf 131953073193006) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436399685) (lf 972885284470063172) (lf 5436399685) (lf 5436399685)) (node (lf 16040911055) (lf 13153894456) (lf 16040911055) (lf 16040911055)) (lf 3309933))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 891787499385962504) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1044909887320457224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531563521933528) (lf 1099008059235991608) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745222795) (lf 138548129792016) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 12819136548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846287716436) (lf 882786895388934164) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8658067521)) (node (node (lf 10134659209) (lf 864783493069537320) (lf 10134659209) (lf 10134659209)) (node (lf 9224227823600260169882) (lf 14967046232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803241) (lf 765703200144965670) (lf 136905372803241) (lf 136905372803241)) (lf 3178809)) (node (node (lf 1826977) (lf 9298276005921082507318) (lf 1826977) (lf 1826977)) (node (lf 7047159889) (lf 972886377539240006) (lf 7047159889) (lf 7047159889)) (node (lf 1153054011731837160) (lf 14764703804) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 131954281152576) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 1062968266563772504) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867093) (lf 118760812511306) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11342585993) (lf 1135020368882270286) (lf 11342585993) (lf 11342585993)) (node (lf 102816082665643) (lf 1004400582834143244) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 738667310071709708) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 9002902928456405270596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87970662170764) (lf 102265050841116) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1062954526426628132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106994141370981130044981282) (lf 9002956945263654748180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260685)) (node (node (lf 14698127515) (lf 9150404810258172526636) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 108864469516344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930667) (lf 8707773021182350671910) (lf 68727060930667) (lf 68727060930667)) (lf 3293509))) (node (node (node (lf 1597587) (lf 774711505823563816) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 16912449620) (lf 95119098552453) (lf 95119098552453)) (node (lf 61028197556295) (lf 6051198663690790535176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 127558113624156) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559947) (lf 16644595832) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 860277698713649172) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 76969840934924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 9003056050843736145988) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1004418177033715754) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 118758262374436) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 119858310889516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 118760074313788) (lf 1613893) (lf 1613893)) (node (lf 16980484269) (lf 1044928579018129450) (lf 16980484269) (lf 16980484269)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 981879287706239020) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 120959097626716) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 111059801817096) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 107757508788280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6346382602072256233604) (lf 7084387473004291375120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 1004411578487455764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 138003407855819) (lf 93468420816916) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 1044956066809086032) (lf 2056439) (lf 2056439))) (node (node (lf 1220741) (lf 9150368779262130241576) (lf 1220741) (lf 1220741)) (node (lf 32439015923739) (lf 14966898758) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 8707745998485074772004) (lf 16577781927) (lf 16577781927)) (lf 3457325)) (node (node (lf 270363) (lf 7600923349557583544374) (lf 270363) (lf 270363)) (node (lf 5973352519) (lf 990899676537126980) (lf 5973352519) (lf 5973352519)) (node (lf 1974385) (lf 14093533240) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 102265520816186) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 945830694914506760) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972369429) (lf 8560172030501967134728) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615707) (lf 1044942872669356092) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 7084306414808068325404) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 90166329311268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 1098959680723943444) (lf 14832853149) (lf 14832853149)) (lf 17249050873)) (node (node (lf 14563942549) (lf 9298023796645367906344) (lf 14563942549) (lf 14563942549)) (node (lf 33539064438813) (lf 15571083368) (lf 33539064438813) (lf 33539064438813)) (node (lf 136355549880488) (lf 11140562982) (lf 136355549880488) (lf 136355549880488)) (lf 3326265)) (node (node (lf 1826971) (lf 9150449853951027707962) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694914) (lf 1062972120894373958) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663525096) (lf 108864805060676) (lf 140753663525096) (lf 140753663525096)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 756694358065217564) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 1044956066809110620) (lf 15906611397) (lf 15906611397)) (node (lf 13724936101522781798484) (lf 15570108496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 1597524) (lf 5033517067) (lf 5033517067)) (node (lf 129205167038635) (lf 882810539720867852) (lf 129205167038635) (lf 129205167038635)) (node (lf 103367511432038939215052822) (lf 9395732492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 972885277557784644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1543675923) (lf 864776895999770652) (lf 1543675923) (lf 1543675923)) (node (lf 16443023509) (lf 1004410480183771174) (lf 16443023509) (lf 16443023509)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3522833)) (node (node (lf 14698111115) (lf 9150422824656682041388) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 14965932088) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314407980) (lf 11408965674) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 864783498371137576) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 738665109437841416) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880247) (lf 134155988795496) (lf 16577880247) (lf 16577880247))) (node (node (lf 95117487743115) (lf 7084252365015470014480) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 1004396185324437524) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120901717) (lf 76971183144972) (lf 8120901717) (lf 8120901717)) (node (lf 1056887) (lf 972886377069412422) (lf 1056887) (lf 1056887))) (node (node (lf 46731190509587) (lf 6715389554328785485864) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161190) (lf 1099000916034355242) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560549) (lf 134151425392676) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 121506572230805) (lf 138550008840236) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 134155384815676) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 107764085456946) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1116999921515298860) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 738665112055087112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 120955406614536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775456473) (lf 115454224498744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154255887) (lf 9298023783451228373008) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 1004418175557320724) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 9932767252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 9003002015344788996178) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 100066832859176) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 1564752) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121098345) (lf 8560181053094384680996) (lf 8121098345) (lf 8121098345)) (lf 3162419)) (node (node (lf 778267) (lf 8855301946572114755638) (lf 778267) (lf 778267)) (node (lf 5973270537) (lf 1062957277017636932) (lf 5973270537) (lf 5973270537)) (node (lf 13577380161132323242088) (lf 15838576696) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313))) (node (node (node (lf 13356032135) (lf 1135009371618508858) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 990866691188293640) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158341) (lf 8560181037701221892104) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 1044943972181000252) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143082815497) (lf 9297915703657241051164) (lf 18143082815497) (lf 18143082815497)) (node (lf 11289920813158002606098) (lf 891817740586237988) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826911) (lf 882786896194338836) (lf 1826911) (lf 1826911)) (lf 17249018049)) (node (node (lf 972865490509791368) (lf 1116985074618368040) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311917) (lf 16376127604) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181262891) (lf 118758396592166) (lf 7181262891) (lf 7181262891)) (lf 3326269)) (node (node (lf 1564815) (lf 1135009369000935482) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 122609640030288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 118760409858116) (lf 7718199347) (lf 7718199347)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 864780749122306076) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (node (lf 129757137682628) (lf 1099008066416705644) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980549875) (lf 120960372670546) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624254603) (lf 1135024766928781398) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 945860934504169484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804250415303) (lf 9395896332) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 7969939303522319876164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570453523) (lf 9298023790048298139676) (lf 5570453523) (lf 5570453523)) (node (lf 134152365310100) (lf 12819185706) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990851) (lf 8560054952304818077732) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 15944730714125) (lf 8855301941074556616748) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 127550328922168) (lf 565315) (lf 565315)) (node (lf 16175177963) (lf 11409162282) (lf 16175177963) (lf 16175177963)) (lf 3490127))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998018190) (lf 7969732104954111623176) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 108856349261880) (lf 2039929) (lf 2039929))) (node (node (lf 11610988683) (lf 9150341744470226436112) (lf 11610988683) (lf 11610988683)) (node (lf 11068532865973856059428) (lf 1004400583371014164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133398278219) (lf 1098955282677628940) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 7969939304621831503942) (lf 974943) (lf 974943))) (node (node (lf 1243039678052057092) (lf 774711500521963560) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 1826872) (lf 35737953558569) (lf 35737953558569)) (node (lf 6912794663) (lf 1044925280483213348) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 121506840682637) (lf 105564793733166) (lf 121506840682637) (lf 121506840682637)) (node (lf 963883583311200390) (lf 122608700489796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194319) (lf 127555295051826) (lf 16175194319) (lf 16175194319)) (lf 3260777))) (node (node (node (lf 2617319431) (lf 13087653934) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 74773166489608) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113218) (lf 74772159856648) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956185305) (lf 1062968266563715128) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 1099000914557960212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605909) (lf 127553281785876) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 14429642899) (lf 7084387486198430908456) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 14093639762) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108807751488355205487820840) (lf 9002983975657512042532) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309875)) (node (node (lf 1319067) (lf 1116992771199762486) (lf 1319067) (lf 1319067)) (node (lf 5436383241) (lf 1099000917779185732) (lf 5436383241) (lf 5436383241)) (node (lf 13577380161132188991568) (lf 13556596796) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342709))) (node (node (node (lf 2751602697) (lf 981890282822516800) (lf 2751602697) (lf 2751602697)) (node (lf 1044928033423917192) (lf 1099000913752653832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672078421) (lf 8707809033486695284744) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315707) (lf 1044953867785797692) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512728588) (lf 8855211860285916020764) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16308953267) (lf 122606553006116) (lf 16308953267) (lf 16308953267)) (node (lf 1827035) (lf 9002893894868871446548) (lf 1827035) (lf 1827035)) (lf 3285391)) (node (node (lf 118757994430600) (lf 136350717116456) (lf 118757994430600) (lf 118757994430600)) (node (lf 532543) (lf 882803389875388466) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 882796790993616934) (lf 15906726059) (lf 15906726059)) (lf 3440961)) (node (node (lf 2214830097) (lf 9298239979323086733370) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 972892981051457618) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 774708755769425936) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 1135012667535818816) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1062964968028889170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731907717) (lf 981897981551394894) (lf 9731907717) (lf 9731907717)) (node (lf 32438747504683) (lf 1004396184787566604) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 666609714423037964) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 7969885260326791331908) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 9150404801462079504412) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213631667) (lf 990882084351082532) (lf 133603213631667) (lf 133603213631667)) (node (lf 827459) (lf 1044916484390387732) (lf 827459) (lf 827459)) (lf 3293449)) (node (node (lf 10537361555) (lf 6863008545114027376684) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 12818284600) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 8707745999584586399782) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 14630469716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129757137633420) (lf 7305541231908302716936) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121147447) (lf 127557845188696) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 1044912086343999500) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 129751768203276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 9002983993249698086980) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 882810541734133802) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258181) (lf 108862657576996) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 51131384569869) (lf 1135001672419541036) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 14965932092) (lf 1630403) (lf 1630403)) (node (lf 16980517101) (lf 801734196187250730) (lf 16980517101) (lf 16980517101)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 107764958093380) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 9127297032) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943320) (lf 129749620326456) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 95118293049477) (lf 95667175669776) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 882786897200971796) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510733439131) (lf 7231871355800711905300) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 8117513259410799607882) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 9150359772062875484200) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058732695592) (lf 13154115652) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16040911047) (lf 7748515306650433257508) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 990879889489084556) (lf 7084387493895012302902) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973270597) (lf 972885278027612228) (lf 5973270597) (lf 5973270597)) (node (lf 16040911023) (lf 13288128568) (lf 16040911023) (lf 16040911023)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 1135007172595253302) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 1004411577682149384) (lf 31338833158153) (lf 31338833158153)) (node (lf 51133264076883) (lf 7305793433487435923464) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315186392) (lf 891820483057057852) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 13892706443) (lf 9150666003643397701648) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260774) (lf 14966620196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567303803656110108) (lf 81369229623316) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 8658034801)) (node (node (lf 14563860629) (lf 105564391079976) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026797) (lf 14765514844) (lf 35738222026797) (lf 35738222026797)) (node (lf 136355549880550) (lf 8707628905994274553894) (lf 136355549880550) (lf 136355549880550)) (lf 3211577)) (node (node (lf 1269911) (lf 864793388674187322) (lf 1269911) (lf 1269911)) (node (lf 5973352457) (lf 1004421477447696454) (lf 5973352457) (lf 5973352457)) (node (lf 132507124990184) (lf 15570108476) (lf 132507124990184) (lf 132507124990184)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 10939924496) (lf 155659) (lf 155659)) (node (lf 303139) (lf 136352327729216) (lf 303139) (lf 303139)) (node (lf 15906611403) (lf 1062972122102333528) (lf 15906611403) (lf 15906611403)) (node (lf 112434676557187077582389332) (lf 14093533264) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 756683911430455428) (lf 688163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664843) (lf 105012756152332) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 747674507984289804) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 7748542345840383574084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87970662170760) (lf 8855274910680699322396) (lf 87970662170760) (lf 87970662170760)) (node (lf 12013838485) (lf 1062972118612672548) (lf 12013838485) (lf 12013838485)) (node (lf 1925351) (lf 8707854076080038838292) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 12550627475) (lf 7084387488397454164012) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 108858027065400) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 9002956955159259398182) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 819747502097350696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 119861129461846) (lf 11342749829) (lf 11342749829)) (node (lf 100949364644900102929432590) (lf 81372987424776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 129757136912476) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 738671709124853780) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777753) (lf 882782497342423052) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910172) (lf 9003074065242245660740) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161436819) (lf 9150666010240467468316) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 972882534281707562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7315693605) (lf 120957285662756) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 85837127663780156267462668) (lf 8855419034664868462636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 120952655151164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399415980) (lf 972870983906623530) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244381))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 630578720997998600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222141603906) (lf 9127460872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955257345633878072) (lf 945863679390810168) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1171471) (lf 9297996761853464100880) (lf 1171471) (lf 1171471)) (node (lf 129753983303820) (lf 1004413777510744084) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410684874907) (lf 9932570644) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1099005860212703312) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 6863008542915004121128) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 13557555274) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 9002893903664964468772) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 270351) (lf 864791189650931766) (lf 270351) (lf 270351)) (node (lf 7047094343) (lf 1004423676336767044) (lf 7047094343) (lf 7047094343)) (node (lf 62129722695761) (lf 14496235576) (lf 62129722695761) (lf 62129722695761)) (lf 3441009))) (node (node (node (lf 13355835527) (lf 981891933633462330) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 1004418174752014344) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995625029) (lf 891787498379329544) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 1098986069003108412) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 92369446043676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 882810541331480612) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 81369229656084) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865)) (node (node (lf 14563844233) (lf 113260972589096) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860077) (lf 15839256684) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 107763280150566) (lf 1925227) (lf 1925227)) (lf 3359035)) (node (node (lf 1237135) (lf 9298023806540972556346) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 1099000917913403462) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 111063828348996) (lf 1990771) (lf 1990771)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 13825114190) (lf 1351843) (lf 1351843)) (node (lf 14832672909) (lf 1062972122370768988) (lf 14832672909) (lf 14832672909)) (node (lf 13724936103172250566740) (lf 15838576720) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9597722763) (lf 131952334995540) (lf 9597722763) (lf 9597722763)) (node (lf 129204227498123) (lf 882782499154460684) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311441748167) (lf 107761535320076) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 990899676335702084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (node (lf 11946721428) (lf 1004421475300212774) (lf 11946721428) (lf 11946721428)) (node (lf 1990891) (lf 747687702123823140) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 14698373275) (lf 9297996777246626889772) (lf 14698373275) (lf 14698373275)) (node (lf 12953567392) (lf 115461539381304) (lf 12953567392) (lf 12953567392)) (node (lf 13429788191944845590572) (lf 11408998442) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 878307491728326696) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 131956025983066) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 7231862342004387381256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781975) (lf 134156257230956) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940491) (lf 85771570872336) (lf 9731940491) (lf 9731940491)) (node (lf 59927477723173) (lf 12819005460) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711885015) (lf 972854491232206860) (lf 16711885015) (lf 16711885015)) (node (lf 1056879) (lf 990900775847329862) (lf 1056879) (lf 1056879))) (node (node (lf 1243008891726479364) (lf 6862963506918730334248) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974220161174) (lf 12819251250) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892455) (lf 882795691481956388) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 121506572230797) (lf 9150666019036560490540) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 891820484734795844) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 111062620389426) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1004392885984198664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 127552476479496) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 134148203872312) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301739535) (lf 113259361976336) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 990873288258060308) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 115458653700116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 9003056058540317540434) (lf 2023647) (lf 2023647))) (node (node (lf 1499287) (lf 8855256902879259574312) (lf 1499287) (lf 1499287)) (node (lf 138001260109995) (lf 778320) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 972867685371740196) (lf 66528037642281) (lf 66528037642281)) (lf 3195187)) (node (node (lf 778263) (lf 9298023804341949300790) (lf 778263) (lf 778263)) (node (lf 7047012361) (lf 1062957271447494724) (lf 7047012361) (lf 7047012361)) (node (lf 13577312605488510992464) (lf 16375513144) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 1135014320964337722) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1044909887320743944) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 9002902895471056437256) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 120952453726268) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361882121) (lf 6862963500321660567580) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 1004411579561197604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 17248952513)) (node (node (lf 118757994446996) (lf 117659019165736) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723839311901) (lf 16375513183) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 120957419880486) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 1826959) (lf 117660227125306) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 122610042732624) (lf 14698537163) (lf 14698537163)) (node (lf 16577896691) (lf 120959433146436) (lf 16577896691) (lf 16577896691)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 89620667334684) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 136353267253326) (lf 1351717) (lf 1351717)) (node (lf 120959836651660) (lf 5460866824533992112136) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980582645) (lf 127557442535506) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476787339) (lf 14631067738) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 945832893937762316) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441649815) (lf 115458116829196) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180253) (lf 8117513256112264724548) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10134659219) (lf 113260167282716) (lf 10134659219) (lf 10134659219)) (node (lf 134152365310100) (lf 14966669354) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990819) (lf 97867541135396) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 33537319477269) (lf 9150449846254446313516) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 134153237332024) (lf 581699) (lf 581699)) (node (lf 132507057873069) (lf 118758665027626) (lf 132507057873069) (lf 132507057873069)) (lf 3162451))) (node (node (node (lf 4630618117) (lf 1116999921246863400) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 8707601867903835865096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 5369200696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95117487743109) (lf 6715389541134645952528) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 122605479067668) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 104576584825608357357961242) (lf 90169885884436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 9002956972751445442630) (lf 909407) (lf 909407))) (node (node (lf 10182981046450943836164) (lf 7895981175048344272936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 1564732) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 1098968476816965668) (lf 16040927463) (lf 16040927463)) (lf 3260711)) (node (node (lf 121506572181645) (lf 113261375242286) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 945863686705791044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 129754318340146) (lf 16175194287) (lf 16175194287)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 864791194952532022) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 122604673761288) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380672499858) (lf 882780298319200264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812360920) (lf 1098997064119550008) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731956871) (lf 119856431841296) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 860280998322323492) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 129752305074196) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286)) (node (node (lf 12282159239) (lf 102265856147496) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 14966997074) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136905372803303) (lf 9003056033251550101540) (lf 136905372803303) (lf 136905372803303)) (lf 3326259)) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 7047159877) (lf 122608834707526) (lf 7047159877) (lf 7047159877)) (node (lf 132507192107241) (lf 655420) (lf 132507192107241) (lf 132507192107241)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 12886237248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 666609717040283660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133264076821) (lf 8560262102494514708488) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250203) (lf 1098997064119550012) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512728584) (lf 9150359765465805717532) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12550824083) (lf 945860936114782244) (lf 12550824083) (lf 12550824083)) (node (lf 1827031) (lf 891794095449096212) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1004410480989077554) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 909818389160493094) (lf 16040943819) (lf 16040943819)) (lf 3473729)) (node (node (lf 4362346525) (lf 9298276008120105762874) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 972892974609006674) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 111063962566726) (lf 16577880275) (lf 16577880275)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 819744752043212816) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 117660629778496) (lf 1319057) (lf 1319057)) (node (lf 14832722117) (lf 1098993770618060882) (lf 14832722117) (lf 14832722117)) (node (lf 9224480056519836713138) (lf 129755660517446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92918464454789) (lf 13825761358) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 12818939916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 666609716033650700) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 8117459212916736180292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 7084387479601361141788) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 1004423674189283364) (lf 133602945163411) (lf 133602945163411)) (node (lf 942183) (lf 8117513229723985657876) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 10537361547) (lf 7084369473998944649260) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 107764957872184) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 9002893904764476096550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973))) (node (node (node (lf 1597579) (lf 1134996726765027356) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 16107044948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 7748263089678137262088) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 129756868477016) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 1098983321835044876) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571222) (lf 134149814779916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 8707854102468317904964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 882798991828877354) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258149) (lf 11006509092) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 85835946946058649289785356) (lf 117659287601196) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 115455096930364) (lf 1663171) (lf 1663171)) (node (lf 139104396091565) (lf 93462515351594) (lf 139104396091565) (lf 139104396091565)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 94568939421740) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 115461539487826) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 134148203708472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537246853) (lf 6863008529720864587792) (lf 10537246853) (lf 10537246853)) (node (lf 95119165653132) (lf 1004410478975811604) (lf 95119165653132) (lf 95119165653132)) (node (lf 138003542139083) (lf 7748380189865518874644) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 9003002010946742485066) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 9297933724652820332584) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 14966882372) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 7969876235535350530084) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 8855274924974350483510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047012421) (lf 1004421477313478724) (lf 7047012421) (lf 7047012421)) (node (lf 16040714415) (lf 13556596792) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 864793393975787578) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 909801897895477256) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972369477) (lf 882780299124572168) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180968664) (lf 107757508788284) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 11745222791) (lf 6715371533333206204444) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 1004400584444756004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492372788973043740) (lf 945837291111645204) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658034753)) (node (node (lf 14563860617) (lf 8855301938875533361192) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026781) (lf 14967079004) (lf 35738222026781) (lf 35738222026781)) (node (lf 131957033582760) (lf 97867675353126) (lf 131957033582760) (lf 131957033582760)) (lf 3277113)) (node (node (lf 1269903) (lf 105565599039546) (lf 1269903) (lf 1269903)) (node (lf 7047094281) (lf 1044943972181205062) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541484) (lf 15838576700) (lf 140753663541484) (lf 140753663541484)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 138551351017536) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 1098997069152944216) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250681428) (lf 14496235600) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2885787659) (lf 1335380) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 122604942196748) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587207) (lf 93467883945996) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 8117477227315245695044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87970662154376) (lf 9150422815860589019164) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443138213) (lf 1099000915631702052) (lf 16443138213) (lf 16443138213)) (node (lf 1990887) (lf 9003001981259928535060) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 14698111123) (lf 102266124582956) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 122608834625592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 8707854085975643488294) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443))) (node (node (node (lf 1089541) (lf 878301994170105896) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 131955757547606) (lf 11611185285) (lf 11611185285)) (node (lf 131405532717255) (lf 8707529810309797806088) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 134155183489116) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652990688889487364) (lf 16913031292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 1004392886789505044) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973401685) (lf 891789696731381772) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054703836) (lf 7748542346939895201862) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7748434236364146507923) (lf 9298239962830412316700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1044928579018416170) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 127554355527716) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 85837127663781805736230924) (lf 131952938975276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13222035588) (lf 122610311200828) (lf 13222035588) (lf 13222035588)) (node (lf 1957999) (lf 11945836594) (lf 1957999) (lf 1957999)) (lf 3277149))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 666607518017028104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 115457848393736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554793) (lf 1098986069003108408) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140973579) (lf 864770298930003984) (lf 1140973579) (lf 1140973579)) (node (lf 1062944631225090188) (lf 122605479264276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029675210) (lf 9932603412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 8117540285406610391122) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 7084369471799921393704) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 14966931530) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 891802891542118436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408175)) (node (node (lf 778273) (lf 7896071254737473241142) (lf 778273) (lf 778273)) (node (lf 5436399625) (lf 1044942878508122180) (lf 5436399625) (lf 5436399625)) (node (lf 70926084186193) (lf 14764703800) (lf 70926084186193) (lf 70926084186193)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 972852292678778888) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045651) (lf 7748524298456525225992) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 108857020432444) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 11289668611578869858322) (lf 882795693293994020) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980353181) (lf 1098959680723976212) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 14563942537) (lf 9150512894450206359592) (lf 14563942537) (lf 14563942537)) (node (lf 68723570860061) (lf 15838576735) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 111061815083046) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 1564823) (lf 113262180548666) (lf 1564823) (lf 1564823)) (node (lf 12175328513094792527882) (lf 972888576562495562) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 13153992772) (lf 7852679251) (lf 7852679251)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 117661569302606) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 1099000919389798492) (lf 15906414733) (lf 15906414733)) (node (lf 139104933028083) (lf 16375513168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 14362632278) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 1004410478438940684) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415315) (lf 108861046964236) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852565098911132447113276) (lf 1044942872669454404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3422724115) (lf 8855301932278463594524) (lf 3422724115) (lf 3422724115)) (node (lf 16376021156) (lf 990883183862710310) (lf 16376021156) (lf 16376021156)) (node (lf 1925315) (lf 8707610890496253411364) (lf 1925315) (lf 1925315)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 864785692092792876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750441922720) (lf 120952655151160) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314358828) (lf 107763548586026) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 981877088682983464) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 136354072559706) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 999912930287337614) (lf 7305649318299359805448) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 972875381952938034) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049483) (lf 9297861653864642740240) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 9932890132) (lf 59926403915789) (lf 59926403915789)) (node (lf 16644776150) (lf 990868890010124300) (lf 16644776150) (lf 16644776150)) (node (lf 1056863) (lf 1044943972181082182) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046450943836164) (lf 7084324435803647606824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 14966734898) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047274567) (lf 891802890870915108) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 88521223348365) (lf 9298276000423524368428) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486173319) (lf 1004411581708681284) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194347) (lf 11946033202) (lf 16175194347) (lf 16175194347)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 95668451049518) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 12818907144) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 129751499767816) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283609) (lf 990907372917112888) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3154239495) (lf 9664364560) (lf 3154239495) (lf 3154239495)) (node (lf 61026049810471) (lf 1044916484390510612) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956382669815962) (lf 118757188632596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 9003002018643323879512) (lf 2023615) (lf 2023615))) (node (node (lf 1761431) (lf 9150404808059149271080) (lf 1761431) (lf 1761431)) (node (lf 138001260109979) (lf 1826896) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584161833) (lf 1044925280483409956) (lf 7584161833) (lf 7584161833)) (lf 3227955)) (node (node (lf 778255) (lf 113261912113206) (lf 778255) (lf 778255)) (node (lf 5973352517) (lf 1062972120760156228) (lf 5973352517) (lf 5973352517)) (node (lf 13577380161132323242064) (lf 13153894460) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277173))) (node (node (node (lf 1122313) (lf 927847087293972544) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 1062924286098661384) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327135158293) (lf 972852292208951304) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 127550328799292) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035172900632860393480) (lf 774704903452196892) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550856883) (lf 909832139095752740) (lf 12550856883) (lf 12550856883)) (node (lf 778327) (lf 8117450179329202356244) (lf 778327) (lf 778327)) (lf 1157563659344281792)) (node (node (lf 118757323341960) (lf 119858042454056) (lf 118757323341960) (lf 118757323341960)) (node (lf 68723570745373) (lf 16376389748) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846266603) (lf 127554489745446) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 119859250413626) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 122610311200848) (lf 15772278987) (lf 15772278987)) (node (lf 16846332147) (lf 127556503011396) (lf 16846332147) (lf 16846332147)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 981874339434151964) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 138552290541646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129755929673868) (lf 6051162634893771505672) (lf 129755929673868) (lf 129755929673868)) (node (lf 138555110105330) (lf 129756465823826) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13624270987) (lf 14631329882) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 972854491702034444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 118756651761676) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 8560235113882099269700) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 10469670940) (lf 10403094675) (lf 10403094675)) (node (lf 16375906452) (lf 105014769418282) (lf 16375906452) (lf 16375906452)) (node (lf 1089999768120737954) (lf 11006312484) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3375389)) (node (node (lf 33537050976269) (lf 9298023798844391161900) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 107764957872188) (lf 614467) (lf 614467)) (node (lf 16980484331) (lf 127554758180906) (lf 16980484331) (lf 16980484331)) (lf 3227987))) (node (node (node (lf 2483200005) (lf 1134999476013858856) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 138555109113976) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965263) (lf 91268592222216) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077753) (lf 118753161871416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940485) (lf 7084324422609508073488) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 81370236289044) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357895706) (lf 7231862348601457147924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 8560262136579375169606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1243039678521843716) (lf 8043555127638289121320) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 778300) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577798375) (lf 1044925280483246116) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 720662262378037388) (lf 11677630510) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575395639430) (lf 945863680263340100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 134152364916786) (lf 16040943823) (lf 16040943823)) (lf 3244397))) (node (node (node (lf 2617434119) (lf 981884785264377910) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 882780300131205128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771729391762) (lf 891787497708158984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284712) (lf 1062970465587003448) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745239183) (lf 131951059927056) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 765702102982148132) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 134150351650836) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 14429642887) (lf 9150422822457658785832) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 14497079384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789404841) (lf 9003074047650059616292) (lf 132506789404841) (lf 132506789404841)) (lf 3359031)) (node (node (lf 1319055) (lf 119858981978166) (lf 1319055) (lf 1319055)) (node (lf 5973254153) (lf 945864779774967878) (lf 5973254153) (lf 5973254153)) (node (lf 141303419347177) (lf 14093533244) (lf 141303419347177) (lf 141303419347177)) (lf 3375481))) (node (node (node (lf 9731907719) (lf 13087801408) (lf 9731907719) (lf 9731907719)) (node (lf 127554691580040) (lf 1004384090159480844) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610181) (lf 8707854069482969071624) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846250171) (lf 1062977062656868412) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389081661512712200) (lf 7084369465202851627036) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16308986035) (lf 1004418176631062564) (lf 16308986035) (lf 16308986035)) (node (lf 1827023) (lf 7748524305053594992660) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 3959660571) (lf 9150666016837537234984) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1004411580500721714) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 990883183661121574) (lf 16040943787) (lf 16040943787)) (lf 3506497)) (node (node (lf 4362346513) (lf 113262583201856) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 1004421478253002834) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 13288210502) (lf 16577880243) (lf 16577880243)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 837759150552727568) (lf 90119) (lf 90119)) (node (lf 1581217) (lf 119859653066816) (lf 1581217) (lf 1581217)) (node (lf 15906463941) (lf 1044953867785855064) (lf 15906463941) (lf 15906463941)) (node (lf 2007157) (lf 13556645962) (lf 2007157) (lf 2007157))) (node (node (lf 11342520453) (lf 13826023502) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 14966423564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 90169349013516) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 8560181070686570725444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724123619464) (lf 837755298235498524) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213598867) (lf 1044940127917113380) (lf 133603213598867) (lf 133603213598867)) (node (lf 942187) (lf 8560235087493820203028) (lf 942187) (lf 942187)) (lf 3244301)) (node (node (lf 12550643867) (lf 819749695819005996) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 122608700391480) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 8560199068592405823526) (lf 1941613) (lf 1941613)) (lf 3260741))) (node (node (node (lf 1335443) (lf 1135014318951071772) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 16643981396) (lf 11611218085) (lf 11611218085)) (node (lf 44535523139655) (lf 8707493781512778776584) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 134154915053656) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1099000914021089292) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 801717703512834060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 9003002007648207601732) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 1004410480452206634) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852630117) (lf 115459727441956) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 85837127663781805736280084) (lf 8855401020266358947884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 122609640030268) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 972870983906426922) (lf 16175177901) (lf 16175177901)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 963864889196724268) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427527) (lf 118760074371160) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618231379) (lf 108860778528776) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 891820483057057848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11611119757) (lf 819734302656217104) (lf 11611119757) (lf 11611119757)) (node (lf 129753983303844) (lf 891794096455729172) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510733373595) (lf 9002758786880050085908) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 1044953867785797712) (lf 2105535) (lf 2105535))) (node (node (lf 1286293) (lf 95668786282536) (lf 1286293) (lf 1286293)) (node (lf 33539064487979) (lf 13289119814) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 8560172045895129923620) (lf 16577781959) (lf 16577781959)) (lf 3375405)) (node (node (lf 990879889489035404) (lf 9297996782744185028662) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294601) (lf 990899682979577924) (lf 4765294601) (lf 4765294601)) (node (lf 8855513644349823500462) (lf 655416) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 927848738104918074) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 122604673957896) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610195) (lf 7969876220142187741192) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 972885277557686332) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 6862945485923151052828) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 105014366765092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 990873288056438804) (lf 16980353243) (lf 16980353243)) (lf 8657969217)) (node (node (lf 10805747849) (lf 9150449844055423057960) (lf 10805747849) (lf 10805747849)) (node (lf 68723839311931) (lf 15570821224) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355080093864) (lf 11140530214) (lf 136355080093864) (lf 136355080093864)) (lf 3309881)) (node (node (lf 1564827) (lf 8855301948771138011194) (lf 1564827) (lf 1564827)) (node (lf 7047159817) (lf 1062958370959122502) (lf 7047159817) (lf 7047159817)) (node (lf 140753663541480) (lf 16375513148) (lf 140753663541480) (lf 140753663541480)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 1134996725959720976) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 9298239982621621616704) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 1099000919121363032) (lf 15906463885) (lf 15906463885)) (node (lf 13724918087124272316500) (lf 14764703824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033271307) (lf 688195) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 122604942229516) (lf 102815948431499) (lf 102815948431499)) (node (lf 103367511432038939215151126) (lf 9395699724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 9002920942854914785348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1204243) (lf 9297996768450533867548) (lf 1204243) (lf 1204243)) (node (lf 16443138197) (lf 12819152934) (lf 16443138197) (lf 16443138197)) (node (lf 1892547) (lf 9003056024455457079316) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 12550627467) (lf 8855274919476792344620) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 12818448440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429734148749317144620) (lf 97867943788586) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363))) (node (node (node (lf 872488965) (lf 837761900606865448) (lf 872488965) (lf 872488965)) (node (lf 774711505958748292) (lf 136353804124246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 113813078204559) (lf 90169080578056) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 129757942218856) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652997285959254020) (lf 6862891436130552741904) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 1004393986301149204) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 990868890009927692) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609204256988) (lf 9002920943954426413126) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1220629) (lf 9298275991627431346204) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 1062972119015325738) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839118407) (lf 129757338239036) (lf 5839118407) (lf 5839118407)) (node (lf 7584211023) (lf 11945869362) (lf 7584211023) (lf 7584211023)) (lf 3293533))) (node (node (node (lf 13221601413) (lf 1116987276527599660) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1004384089891045384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 118756383326216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554777) (lf 108857020432440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973575) (lf 105562780467216) (lf 1140973575) (lf 1140973575)) (node (lf 129753983254668) (lf 945837291984273428) (lf 129753983254668) (lf 129753983254668)) (node (lf 8191345281055680184474) (lf 107762072190996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 9002984000946279481426) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 819747496795750440) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 655423) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 7969885242734605287460) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 7047159879) (lf 1044942872669577284) (lf 7047159879) (lf 7047159879)) (node (lf 111225898279995991999184976) (lf 15570108472) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 1004421473286946824) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995624981) (lf 7969885227341442498568) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 972886377069330492) (lf 16980599027) (lf 16980599027))) (node (node (lf 9346855575561) (lf 9150341751067296202780) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357227327522) (lf 1004410480049553444) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138553297944732) (lf 7453367392674450538516) (lf 138553297944732) (lf 138553297944732)) (lf 17249018097)) (node (node (lf 87970997764232) (lf 11274977320) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738221912093) (lf 15839518828) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 11140726822) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 1826967) (lf 12482936890) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 1044946171204460618) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 115461874925636) (lf 7852679219) (lf 7852679219)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 837759151358033948) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 119860592590926) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 1062977062656868447) (lf 15906611341) (lf 15906611341)) (node (lf 16712114419) (lf 118761349382226) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 122604942393356) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748119) (lf 111060070252556) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245805) (lf 1098986069003206724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570207763) (lf 9150449837458353291292) (lf 5570207763) (lf 5570207763)) (node (lf 16376021140) (lf 1044926379995160614) (lf 16376021140) (lf 16376021140)) (node (lf 1925283) (lf 93469494558756) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 140750441922720) (lf 127556167467064) (lf 140750441922720) (lf 140750441922720)) (node (lf 139104396091627) (lf 108863060230186) (lf 139104396091627) (lf 139104396091627)) (lf 3440975))) (node (node (node (lf 1409392645) (lf 11275624488) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 138553095848026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 738665111048454152) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577650871) (lf 107756703416376) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 92368640737296) (lf 10537246859) (lf 10537246859)) (node (lf 59927477723149) (lf 14966489108) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 1044912086343876620) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 1098987168514834502) (lf 1007711) (lf 1007711))) (node (node (lf 1243039678521843730) (lf 7600833269868454576168) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 9076653868811560468630) (lf 1564728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 972867685371543588) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 121506840682645) (lf 6863008546213539004462) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 909834883244310596) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194343) (lf 118759201898546) (lf 16175194343) (lf 16175194343)) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 11678277678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 105012487716872) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092909203) (lf 134149546344456) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641238745) (lf 1098993765584617528) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301985295) (lf 1116971880478834704) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 1062972117538930708) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 120956211920916) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 9003074078436385194076) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 9297978760649094119464) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 14094426194) (lf 138001260044443) (lf 138001260044443)) (node (lf 8121032745) (lf 8560262117887677497380) (lf 8121032745) (lf 8121032745)) (lf 3277107)) (node (node (lf 86441664369572614215221262) (lf 12214501430) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047094341) (lf 1098986074036666436) (lf 7047094341) (lf 7047094341)) (node (lf 13577380161132323209296) (lf 13288128572) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309941))) (node (node (node (lf 1140924421) (lf 105564055699520) (lf 1140924421) (lf 1140924421)) (node (lf 127554691580068) (lf 1062972116733624328) (lf 127554691580068) (lf 127554691580068)) (node (lf 51133264076869) (lf 1044909887320621064) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315739) (lf 1098993765584617532) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389073414974177288) (lf 94568469331996) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 105014366961700) (lf 12282388627) (lf 12282388627)) (node (lf 778319) (lf 8560172037099036901396) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 118757994446984) (lf 131952670539816) (lf 118757994446984) (lf 118757994446984)) (node (lf 11658900736126696767532) (lf 105015306289202) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091)) (lf 3408193)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 134155384815696) (lf 13893197963) (lf 13893197963)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 981902372551442516) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129757137682572) (lf 76974940848136) (lf 129757137682572) (lf 129757137682572)) (node (lf 2023543) (lf 134154512400466) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1135026963804553306) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 990868890211549196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211661586583) (lf 120955675049996) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 9002956971651933814852) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013707411) (lf 1116978477548601372) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 122606955462698) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 11006345252) (lf 7315726437) (lf 7315726437)) (lf 3473693)) (node (node (lf 51129237020685) (lf 113261241024556) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 107758515421244) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 129753781469226) (lf 139104127639725) (lf 139104127639725)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 105015306608690) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 93467615510536) (lf 5436465169) (lf 5436465169)) (node (lf 66528305946681) (lf 120952453562424) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537279629) (lf 94567664025616) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125925) (lf 122605479100436) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510733439179) (lf 738671708118220820) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 9002983994349209714758) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 94569274638376) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023593) (lf 1826876) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638257863) (lf 7305793448880598712356) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 119858445107246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1004418178778546244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 491576) (lf 16040943791) (lf 16040943791)) (lf 3260781))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1004410478170505224) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 74772159889416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284696) (lf 1098999263142838328) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892722831) (lf 136349106503696) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971407) (lf 1004396186398179364) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 81367887446036) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 14429905047) (lf 9297996775047603634216) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 14496292952) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904835915945) (lf 93469628776486) (lf 136904835915945) (lf 136904835915945)) (lf 3506487)) (node (node (lf 1564833) (lf 136351656640566) (lf 1564833) (lf 1564833)) (node (lf 7046995977) (lf 1004418178912763974) (lf 7046995977) (lf 7046995977)) (node (lf 1153054011731837160) (lf 14496235580) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 1080969474624847936) (lf 92918464454791) (lf 92918464454791)) (node (lf 127554691563656) (lf 860277698176778252) (lf 127554691563656) (lf 127554691563656)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846119099) (lf 1099005860212703292) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724190736521) (lf 819740899725983772) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 972867685841567780) (lf 16308920467) (lf 16308920467)) (node (lf 876645) (lf 9002902902068126203924) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 6107144219) (lf 9298275998224501112872) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 105015306485810) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 1062940778772791334) (lf 16846250187) (lf 16846250187)) (lf 3522881)) (node (node (lf 1319069) (lf 12885590080) (lf 1319069) (lf 1319069)) (node (lf 120410416439435) (lf 990907373118521426) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 118760544075846) (lf 16846315731) (lf 16846315731)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p29112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca62958f289e170e1c7854f0787063c1a774c4eb1dd10b8e1c382e285d30e1c174443b89fa10ea14cc21705310a7610b829c8537085c14d44cd89f21332201c3a5080510d627e8434886713f4219443989fa10e2198c38506610cd61c28334866f0e1419b4459874e11621b0c38306c10d6e1c1835a86b30e0c1ac4251842a0942126c2150499094e10a8252853f085c14f4461874e118222dc3a708b5092e10a824a877b0e8c1de44a989f612a2253c4fb094d129627d84a4865f0e141974333870a0cca184c21906110a8610b82a0877f0e8c1df43bb87460eea1dbc3a3076d0ee61d183b888bf0e9c22f44a189f61282251c4fb09450e4e1c083929feb16e41c744d589f21352268c4f909a1133e27c84ce89a713e42694fdb87463f6a7d1c3a71f453e1610b8f849e3313ec78c4f27870a3c9a7f9c10b00d2093a7f8ceeb02e51c663d8871902711cfe3f1873e9fdf01a40fa4fed998e183a7f5c5bb0bc13fa6102810a9fcf061c0de4cc78f121f5a662ccc5198d3f9610183969fc73dac3eb4fe180d23f641274fdf8a92150432e4fdd8b2e14727edc0710a960efa7ecc0e501c200aa7ebc017045d3f561c2862d02a60cca6c0ccd71bc2067464f445d874e1172662cfd5198a12246c04fd588ea11c46614fd3870e03747854fd184261504117800f04a13f3e0fd83651f9b05f40d34fcb88ea3a6a74ec48908ea3a727e4c19101b207d2391c7810e453f1e0c0866d088e12ea7e2c20502dd3f0e33a835a875b01241d64fc189f612d27dfc5410acd3ef62db85b50a393eee1c28153065d1f863f187e09f73343475384731da13ede36086c90d491176301845c9cef264448b890d06c623ea735c185016a06f26c5c6eb0b4a1a9a6c2c4fb1dce3e9431984a6998f331c6c584731b0933b66768e7708e639aa7dacdf919ba11cc70f445d825611727d9c6eb1e923e8428e4f9d874a160c28e49919f3a266c1b289909f630134161822e86bb0e0c1ae4faf83b2078c0b74fad83c207bc0b74fab9f3e3ea60ff81e303813e9e090845e9f4b01941284fa389f213ec22c4fa18a92151436d42f184220bc27cfc1ff02dd3e761b4836f13d13e6e15b8c869f330e9c090845c9f2f19d41ae4f498dd63d227cac3a708b91c0e3d887029f2708140bb4f9182a60cd27c7c3a30a7e0eea7c6ce891d1e109c74b4f8b842a150412643958702081c1ca4f8981a20b621afc38306bd3e1e1c1867506bd3e162c180a3053d0b9e1c382e69f070e0410183929f03323464882ad19453dfe1718f7d8b8616fc28e4f7b841e02341434f798dbe1a427bbc15509491bf61ce85710dfa3dca7bac03b1ee13dce1078091050d3dc629483aa8f131ec43c44f6f83b2078c0bb4f6d9e2a04e27b5c7b10e311c6e3b9871a9ed301541174f678a1614343404ee78a963b9a123c6cf0d96091c1744f658b620dfc06882d68f931fb43f787c89ec703740844f618dda0e5a7afc6e107193d7610483968ccb149c01986649eb702340174efb8a4e3bea7acc52b0ade083c0468f29050a3aae77e872a8ea319bc37486da821b1f9c3a84107821a07740834d4981be04120bcc1790a5e14ac75541799a92149c6a5417582ea076c0bc4f5782561182194c37d06513d56026822e8e971fe43a54f53840e3d460aa81768cdf19c4337851c9e9f34946b78259189508be109822e849f08541274ee7842a3b9a21bc4fd01d210da7a6c04b023600aa7a5c3830cfa3d262da86da838f13e41c1867f0db507160e281d9038d3d1e29282228e031cb43f487009e8b16ec2f2466584160acc11246618cca1b043304f438dd61a927a0c7bd0e5d3cfe2c685070c213cf63428592805f00bc07980ac9e7714243dd87e70f693ce634284870c213ca610580391e513cde2b6858e9e6b082c15282249e6715bc157858e9e6307fc0b94f2f819206bc0da81f49e5b1e143dec7db0f793cae34386108df31be43ea86109e530ad41124f278c6e057c1994f25812a024c791c16702c207d2790c52d007e12241d54f1f8bba176c36d4f1d88ea045c09d4f1b8a5e089278cc63702be129278bc13b1e2b1cc438bc7c50e2d1e363c687e70e093c4e32686530db53c462dc85e49e1f07740ed82e70da20cd2786c5790a3a009414f4f0b8b760b9a2f4c67309a1165604b80c88b23194432c86da89ff165427f85908bc7178c36185e89e1315b42c94f078cfa0d6a08dc11d023607d221bc5c5086d0b961c382e48d5f13f42e2843a8d5b1ab435f86ae9e0b01bc0154f0382a605ba77ac4fd086d1d0677a87409e031af42eb87f70ff21f1a77fc7e70f193bf63f387409df71a1c2c9476982aa07d237fc6ff0ed11e7e37c879e8eaf1be43ab4ef98f1e1f6c3ce47398e721fa43a946fd87da1bf43a24ef78f1a3bd63f387ba9de70c2c66847938fd21ce2170c38705c11bf637e87928e6f1f9c39b4ef187420eb2777c7550e871f6c3a14eed82b20574015415782b6055c0154eeb82a2053c015439787020e5a774c67303121342773c07104a10e3e27c83f3086d02161bc838e80ff01fc042802a9dcb323415a8d9e9dc7321c69782af1a2d088610582209dc31b1c35f818706b93b7e6f285cb1bc53b76034806d03e931fe76e8edf005e00cc63f4edf9dba30a401c8c1a9dbb00c401b803d18393b6e15b82ad19193b6615682b31a2d) (ReplayFast.packedGroup 6 0x3bd2878c1e309a905c60aa8170a1df1b0436885e0a1db0274049841ca1d7081c1c947018e02088a782c1f5218e3c12874c1930cfe1342873c0d901b600aa872c1850306438e041807d005543860be90df8cd60d3286dc20921b543761318d2ca1b71bc41cb50d99a5e099471750d79882373c1338d1ca1ab055c01582f70665434e17d835c8e3f1f3438f4f4d812e085c7a650d184120e4a867c4dd09b628a2866cc8f056a3472737c55112ed399e7378e67078a39e2865c15f095143260c181bca18f04a409281f4a18b31541e38e04a1870e0c0c381f4a183061c1af50bf83120fe426950bd8cf219f428e50bb817e041a85cca3911be110450d50b78b8a03a421c50b5854e2b82859cd1f19220a9c6c950af869e42bc04250b1869e42be3b687768e93025c3a3c57905390aee2d8836305060aec3a387490e961dec16b81cb20051ace141836305761d1c3a4874b0ef60b5c3598084a15b237c21f8a1aa157089c16750a983fa3d94373874b0eea0e42121c0e504860b9a853c0430191016602c8236a12b171484a50a585c207ac19b50a38cd21a4a843d087034d428606381bca13f057c253509d82aa129a84dc2810e8942667ec82e6a12f0e9c1d284cea12b03a41735093830e0702846c4371f0a1d121fdc3fb0322134a3cbc3f3211912462488796a12306340fa508f80ea03ea846c6bf0d86422e269908983ca3bd20d4c7230351421e390876ea10b012c2ca508380960322840c28b05c941fe0bf84baa0fb0794269507b84720b8c17086d103d60cd283cc54b00e20ef27cdc2890e8b03a47cd400d801a1d1283bc0bf1a9141d6148835ea0a30e0c8285073808a018c015507183ca042a809c673202541be0a98172a0db03640845065851e4192835c08503521c843be50699c260acc692506782aa12a2832c30100553d763798f5ca07f05f481f5063830606140155061831607d281fc36d207d417e1048f609ee3155403c8f70a0bb061c7c3505b8d821b2435550598e1a1f0a82bc6e106ce03e282ac2831b25414e31786daa0a319e41ae85fd8bfa1b6a827c2030de60e5a826c6c305cd412e01d80aea0930a042c382caa08f1bdc3958224a08b05f41b281a8a0870dcc3708084a0831bb41ca503f8cd60d3a81ec57905351e8e2dd80dd0bce1e8c085476989f61da281dc6e1206d40e637985e6a06f021434990358faa1dda819c145027e00aa3d1c2711e1512463d18490a0630624809502f83ca17a2816c1eb02dd40ae0ab8334817719fc26a40b1817602c401550298b4e178a813c089204b0814081502382a60cca810c0d308560f4c2eb4fff81a203e60428fff01f10c1e33c818b060e0d8280fc28905c91c8e39187f4a03b0194127501b8b5a179280cc541049d405e2dc80df0bce3e2421c50158312134a25ec6690979404e1f984d2a02314ac15a8f291e82164a807c3f3086d403606f80bf0211402e1f99009832619fc26950078da2129a2ecc0c10211174e2ec86b30ba540160fd90038dce0212800c0df02113ffe387877c9ffb03741724ffb8e921dea7fcc5a31e213fde06e8fb29fc31f342eb4fc98b52030421147d18efe1f427e3c06301151c4638880fa9f6716ec1724f9b8b8a0b927c8c5b305b13e2629f85669eff313c622847d18ad3dc607d87110bad3d7e3cf87869eb707ac0bb406380c2018c0fa4f5983ae1eda388c7110fa13d262dc84389e8f34842968d309e7b11c46674f39983e31541578c3e9e6b16ec1714f2f842a3eca78dc04b1e5d3c3e1c28f909e1b0e1c7bf4d85842a3f823ffc2151b091ff610b8f0c8ff7149c79c47f98a4e3cf23fbc4f91f911fbe2798fc68ce319c47a446fd81221bf23f6c2b31f351fa61bf8f888fcf0de47af47e387323dc23edc2b51eb11f3e1578f5a8f67077c78747b1807a3c6a3d4c52f1e691e061058f4685db0844176421d841608721c8c37907210b5e1bf82d6850f083c1434285841e0a121f8c39d07e108de1068236846b083411a42d986fe0b621f6c39d07d90cae1be832a8447082c111421f8416087a112c20b04490bce10882f285df0844177438d86f20e321c5c37907150e261bc838887570e641d5444d873e1132225c39f089511461cf8450897b13cc25e477f8f021dfa388c7810e21075e3d981d68e431ecc39047998f661e623b9c7b30f511c3e3d9870e8ee31dcc3b847358ee61cd2386c7730e191d6e3b9875a801b1ec400647af8f621eba385c7b10e151f363e787cc8e9f1f3c3a747498f9e1d223d1c7e30f451f563f787ec8f4f1fbc3d3476d8fde1db2394c7f90e511bee3fc86fa8f4b1fe43d2476b8ff21daa3aec7f90eb91f163e287d48f5b1f143d647658f8a1d923d5c7db0f551e3e3ed878e8e0f1f6c38347638fd21d8a284c7e70a111bde3f386f68f371f9c3cd46bd8ffa1af23dbc7ff0d791ed63fd86bc8e531fdc35e45098f6a1422393c7b70a11075e39481d68e4b1c9c0eb46fb8e4a075a006c6fb00191bde37b800c869b0dec1a6434f86f60d3a25dc4f30975123e27a848e892313d4248442b89ee10aa1f5c39d07d50fbe1ce83ee87d30e741f4444f873e113a7e8c26f1fa13f0e1c18fc2875b0e841d645e989f217a27d2c2151f493dde27d8f769f3b085c7ce4f9787063e5a7d3c3a71f4d3dce2b88f72848f03941234f578c063d5a790c3991e41)) (q (ReplayFast.packedGroup 6 0x181c5b4851f17062d128d2c56d011e13e43c587850e1a46928d4c2b7167d469e27c87330e5e1c2c8d2c7bd015e164c8d1c1970d0613ba8d0c3110d4d467e2bc829e9fb70f7c1e283d717b6464c5334b8396d21b14369865d07b63f045e28c0f17062ff2557c4fb09fa14dc29a8aaf1fb62b22527cb69159a0f2c564919307ca293a8cac4fb09f24652588c4fb09fa14dc29a8b111fb62ed2589c4fb09fa2c4c7ed8be2a3372adc888919aa33b15e42d5519b814e106a8ccc3ad1f591ed632187e10f69465e7f683aaa32b116c0098ef0a32713ec27e914a8df31be43c34709815e1c2438b813c8ff30abc3fc51918a2611828c7c4f909fa46360518583080529fe01f8a7ea3170064064518989f613e47ab518789f613e427e83b70772142c00c8402954b0104552518586660cd417c917f848214728bec14709dd409e06090269fc33f843bd5035a06a1a428b6c4fb09f245927d1c5f71f454596090845a9eaf0e9c7ab514b80ce0ee287cc67f03260d7a81bc6e10cd240da865c215042609da835c6ef0cc51ec615a87b0a0af141c2274f7b9e523cee047856d22953cae78b8f28981b1e5477f87350f7608842c782550b921592602cf3b229102b604780ac97f3062426a43ed811e15b41f64a8b951606743eb8f6b1e392f5e2b782af1ef52f4631b90ca8007000c280821f0e563bf40868bd080070bbc00187570e6208725e8c2ef05da141c0058286979b1ccc3c48bc7808214c41d54bc18a5e17bc11182f1021a1caa37dc6fb0ee92eee0fd906a973b04645ce4ba98a6201041124b2b8a6201045954b9d8be2113a5c9c50306252e16190834096ef002c1794b2ba2fe0892591c56f0b252c763bf87e48e4f0bcc3ad872693270dcc4c94b098b0e0b1a57dc13b0e2e1e1c1d549918a5a00fc4c8878b0755264608a899095eb144c30e4af183fa415a575c53f228d1ea628282f08a071ea42818ae093231c6c09c450395d62644185850322722d045598b5716762a2c58e87d695d70c345b84991861a2dc45a0899116d52b6e15e91229323140c4c88a8495831974554c63d1ced264689c830b13212a4601f8489022e29fe09c87170f0e3c824c8cb3716760b0c7d8860707061b1c36a838115662d5c01f84890bda045c89882730cba2d9c31e89910c1e3f8c09d45038a0614b45a045038f5244e41c1838515222dc42fc8309061a0c3c0878afb155211cc01f85230a5214042818b0f041a0e0c1c285f90612006c1868b0714fe2c248be8adb02721c4c3cd844d0916103c57a80910dee017c88d8af095232bac1868bd68f5344e4587821b0f522f34298852f0a562a445dd8bd717a20c3c2fc917d170a2e745608b2304ae00f459582a521f21ccc7b5813908de11a45e38bc10d462dda5c1c47107552dde32b861c8f531ea45598b37168244e45bb847316ad2dde587804117252cae087916c963b1e247904aa5a2fe088254cc475022e3db2545c4750bda3caa3d4cb41161e01043d487d90e6a088c12b8b368f5301041879139161e1ea454c8aa5151611c45c947a9a2ca144c1879139230a2fe45bb8c0516e21ea458e863f02d62caa3d4c7a9170618fc0b58ba88f5301048bf87a8980b0e0c1c3915c96ef44e41878bf900822c3c5bb8b9384ae2e4a5fccbf9180a11940b58c0c97f311f4238816b17f146161879139230a2dc42388b56a30b010452b8b93a2fe088a5bbd1650bd60bac5bb8b930c1d295e587825704b2295a8c1cb0f046209d25c9d13905d62ddc2388b92a30311c4307517fa2861cca8bec383070e15e48ae517b856a08823fcc56f0ff145e604784b907dd45de10f91699e82163a587cb0f22d2454c5a383cb16a145a68b48b66a2eb2d0420a8b6aa2e717dc7ca5171822e04e28b4c385161e0e1c7c5827114aa45c4587915322d22d028b8c385161e0e1c2a082531737003c7784b7797360c3c5bb516f8cae158a8b6c11707060e1489c83090bf230128b5c6390ac545a61e38b46a29f0e0c1c283870536453c14c5167857e44b25e6cbcd0a4a148c5754bcd979a14c4583516587060e148b1c11f0611276619c89d8a2c31a8c30e515f8bee3e628aec0970541456e04680aca2b3142c12951578b06028c150515580661e028a9c385070e45462a5807104a5453e285801904a5453629582251e823c228a5c72b0e661cbc77f870b0f7a0fb405684410b1d45060479140a293172c2c751478926451603383bca2871e241d551418e6644fe38580aea27b17dc30e513b807a04e289cc383070a44de0958603061144d610e9133a24a02b2001c003000a0a1c77782f2a26307b40ef816ea2470e0c1c39122a25f0154778512d87060e1c81e512b9fc604e238cc5ef022a44ac17887190eb144ae19e912982723f8c3075127811a02ba892c7070e5d448e04b82989e2b00f409c8f150445443e0f681df221d44860b58274a23f124c7cc511d8926446e29f83bca23317c408c844ca22f011477851158c1e444e3e28730a223014c778510f9de20eb4029816ea21b17dc7d3510b870a0e1c884c0650495441e1bd866b0e5142860ee81e52141441637380f983fa03e2881c50d077643fa880c217042a0b8a87fc457095143f637983948bfb18042fe50fb8cd61a4a840c02b1fb2420287cc03d043943de17282e7051a08f428e50f58b62110c2eb50f383ba) (ReplayFast.packedGroup 6 0x353a69ac3c71a6924de49b83af127525062ab8940820707ac0814ec18042032275bc4e703293ad611c8f0e9d0f019c7c74c77840a0422638c18706b91f2e3f087ca98d703741704c15982a2502634c0670775319e2e28ae2983325a41ba88e8982b15444a1400b8276002c0574c1380320a72607c09f05391dee0c1812c8e4f110c3bd439f873e1c9a605c52b22ed301601c8f2a97fb44048404bf59efa43da29ac08d0a692a2e2938a8a97d307f47ff4ae58a762b925eac03922f52f2e01e82228f63082c3d84bb180760eaa5d7c5291e112d261578b48966309c45984ad782b62b5a5d6c62f21fd2e8e1b690e0973b13a485f4b9783f6410a5c8c4e720252e16274903087330e647ba4b1b808e2c6a3a4c2c10e91083e097820e9707037c7a44b7589f23ba25b7c1d903ca04225adcb5b16de21c41b2882496df0d9c1b9881696b72194440836d10312d361e583d71a7d2d26046856f05092cfe1fb80e308692cd631b909e9663195c7df4b2f8a7614f436d4b2984ae2e12590c62306512c7e04b809305c92c6e139822e962706242684b118da21b2c3028fbc961b143c2b14b018cee2c02585c06f07712c1658283d9079a3a0a582cc6f0782319a580c18908a613a42684afd8036056488148dd91ba10fc2218a1891bb234c21e88dc95f315ec2014ae58ae61472571c54307752b7e03581f495af08fc19a4ac184d2437255bc43f13f92ac67068c4f01e63272557cac1155e2adc1e98ab0955f2b045578c65079631a2560cad7156e2b045584ad7955e318a560cab707ca3a02558cab11d292ade1ec8ab6957f0f141eb8d4c95732ae41e283c11d952ae676083d71d6d2ade1ef83c71d692ac61f283cd1d0d2abe5578c77078a31aa557c3d7078231c2553cb0f04b6095c5cb47cd89fa037c0fa47ab8f561e723ccc4f5145d1dee2d780d30efa1dec38787990f9a408407d4aa18b7a1472547c6cb1de92a262fc861c950f025c14f47f7840a1fdc87184f92121176637883948413037c10485d89507080483b4a7d83f64112246c48d223129de01e8f17044528f608b8f14935709b404549a78972415c8bc47fd8e663dac0994469822e11a409c47f988ea183a3e7d11304451e8e2388bde8f0b099c8aa460b812e0a72107c60b041e105c5b4820f0c163f6c36b86c50bbe104c5b486d317aa2e1c5dc85cb062219745ec863d14711e0e1e783c51789182e2248a86841f1b34362820f0d562adc107860b06221e0c60c8c150d162ec23c1c7830d0a1a245d7478398261a1c5d6460b956e1b145b486d3062219745ba8b390c7a28f2107c449041e2b341888bf516d21b3436281e103d21b4c3548a9705860c2c5d18bf717220d741cb865d0d1218f44fd89b506c62842107c4490c1629f41618783041e2b645b486cd0d8a07840f486d303822afc1af8abb072e2b02107c44914fa103c5658783156215c4107839d16d22abc1868ab9157e0d1c7d18ad1082a1c9c2918ac48e4f04642f887268f070b0c7d8804d0d9a07a42bc8097053e0d7418680970e8e15e436686c503c207a40e086a90b2a1e8c2d5460b8dae1b34362860b0af20afc18886a90bce16aa305c7850f061f3c0f486cd06be2da436286d306220c2c32e86a9082a2a0c5478aa71512182c54647cf882a2a823c2c3d716d11e0e0f486cd06be2da436286d3164e2f2c5d0831106162f6432e86a916f62e1c305c689068e18f44fd44498ffa11242038ae28a6b0aac0d180ae88932adc4d384490ffa14d45b4918f15be182c582878315de15bc157851f15f245243e0870b0f9e2c2a3c1c56f055e023428f839900761fe4586916d15fa11ac7ba87830f161e143cd870d0f7a0c3c057859315ca13745ce460b880a2bbc53b83db160114d65b489a70a3e1ff48c789ab22da2b5c3058b69134e1ff44d583db0a692b5e29a83db15ad14d68b6853515ae2c4453b8bfc962317b41888a77181d2b5e8b68b3f177d14d68b6851f231e14d4305cb2716222efc10782af0ade0e7c6028bb88a6b463c29a860b163e18f456b4535873245b428f820f0ade29dc5fe8311181e11c47ba87830a1214dc29a8b128c17147c56b916d16520e642388f750f0e1f14305868716412b5e1888b3094ef0f141ef918702d6298a3fcc39909061fe47968f749357014477849a796d2269c3fe44498ffa2da459a8449134f2b5c8c38be907a60f3c53b816b1815112655b8b1b0ffa463c59a8b2f16d2086c05386d70d8a1784164844922da2d6a224c20b0a4a11248c38b48889315bc29a8b55073e13ec27c85cb180a269c22489aa967f17c42f68b7b061e2f6258dc7fd231e2c6a597c2b5054e2cba59acb691fb61ff42038b448ffb466c3fe8b3500722da42928b4d16de0ad4794856d011e469a59ac41115c746945a247fd95c61ff2585d11714a52b8e571803b16892b8e0168ef08ffb2e0c5b78b0b0c0e293c8b68b3515c60a8c36681e90da60144117830b06ba18143fe8b3f05562c6a3fec6d703e615e414d87fd047a0b9a59ad19b149e10445858b4522da2da42908b4d16b62b8c047847107561e0c3c58787021a1c343e280af167e17b41858b350c2204641b682f29617466c5278b83161646942088aef06222f628d2cfdb16d12c2e585831118312e0e5278b8315c60c445ba4b83a336293c8d48b4d16d2147c8b691a52222))) (q (q (ReplayFast.packedGroup 6 0x34b290dcdf5165634b290bd2172433312c70883df1bd9485e90b83d707ca311290bcc5307b237d290ad1a720e2042c3e691c4a0cf419c25a51ff8d961b0c35386191f7946f61b291bc92b7258c475836512b547c64bc84af12e531868f88c6118b60f5c62f51f1a3e20f941ef8e64a3e339a41ec8e74a3d747fc7114c7b811231ec8d38f92a39b0b748e151859c1a313c1ec8df09dd31b0c36891849d973bac0bb4eb1843247c263dc089020e022463d8ecb2342469c7e24c7b9dd2473405e80b30da209fc13a821518f615841cf90711d2208147584c7b842a02cc05e8c7b042a1b4425a82051a0a47ac0a084a9074e439c08551ef8c0647ba89ac08d054e44d2909c52b044548461028d04a3431b2c36191a0a41f14a40bc51d9a3b2244a906cc4b1bda482e1e38dfca40737046e183c7188143168628df6a403349415a8c989c0748049018e03078637d2901c3cf07b637a26cfcd9f2405482662983dd1be9481e6ca82a91a41365e69182a91b2d47ee76c91fb1bea0f047014ed99bda37f41e28e109b3f3b646cf82a51a5d48166c982af1bc93b6e1558edb1b3d480e6c98de50552347a7f0c6e71fc240128ecc9e506d2265a8dec17d177545ee2e091cb013205548ec4d05a2f605ba4c6d0c708b523e64c688f906c6242a67acd0508e233d2765c0891d9540868108a089d973ba42d18573011246f47654845908a21da900ce231bfe0f146f851b58d961b448da51ff87ae37c28fec6e70ba92aa66ed8e151c222aa46e34f3d9e7a334a8fdc3cb07ae37a28fccdcb1c4618f47134909a352242410c8aa092130bf48d44893912624241b188f6a3ef1b0c36891f58c3619728c2c61b0cbd45fe1f98434931f1f44801498d86de0d944c7489386de0d944c64869a2b6461242ad15b02be3dd487f917e835b0a9c0d64845908a224c42a82bb10d146a67e191a91f2d27de4fb836706e624224fbc9f706ca24a24fdc1210c0924364fd836706e624324fdc92f06ca27ea114c229010e09fa8f9c8af11a122c610b82130589017e02f8236915f22bc458836d119122be1b38373115d47c6809802a9fdf09fc13b808104a53ac636c86d71d623fbc12951ef8256117a8f6d1c5095147ae0a98eb0a3d3051c7cf51e789de10628f2c1470639478e311833b0c9147862ed9148956f2adc46751df85f21812840c6cb0da242028eec12b17a1404e36c86d70246404a8edc26d066947661de84348b8f144428b85c6871b1b941c6439f87460e7a8ebc91313ca0db450645cf8aa21b8c2e74ec78a860efa1cfc3a5073e3af606f84348c931b943244eb180da46fa63dc3a30da209d47488071237d31be7638c7b07ca0f2c6374c7b98f60f3475e4e9195ae435263ac57d05412c165828c751d220f1c7584ec798ea3b1c1e98eb0a3ab150c1db410383b6040a507ca0f122a0db44f350bfa20642fa8d3c1db234d474e113827ea3a3030408351cf85960d7415051cd8a76151413c439f8a1e0e7a8dfc6d90d961b5c36191bea3971b6436b91c9812a024c0fa51c7809e03228e2c06b0775470e2be829ca383027c0fa51bf9f42094a8d8ceeb236200aa8dec53b0a8a09f2764c1ff028e3eac0e080870102060c0c2802b042608641894eb39d920f14759507183b241c28cdc1db233546ee00c83baa373052c19b48a1874e43a445051b78afa0a6a2cac04d0b2931c617e8c70a36b186430250a5842e085410c90a49d2f14ec2b24ab995723a5a8d9c4150bc546c60a0816ea2f745ec0ba51af842a084c13a47e783f60dcc3f38b1d223146b628685130b8d46ae7aa822f008e041a0adc3330662056c1274c0f86b6303c1ae51a9831e0a728d3c1eb0215466e0f58108a317168c35241a789be069a8c3c1751f3e45ee0aa84b4873f14542e3421184220e7a806c201201945e62b985aaa2ef061c17a835ca2b7085410c8330a2ab15f4305508789be2e8c1b6817d210d452629d856295431704550512585fa0d7288cc6dd0c12191a88bc4ef0841444e0aa808909663e4a87bc6c30da243da0aec4a5094205741dd5103874e0e8c250485184320e9c301851c8f6708e43d9484f909e214428e484d9096213428e50ff85f20cca87bc6170cb9438617c9022a1bb26bc25789a4928315444a04c6b842e085463550bf9dda129a851c189037d427e1b3866b0c121a42848c09b0539420626a81e3095110ae06b814d829a10aa0d3c6910e46069a215c3af0c4a10aa7f9c37311ed2ae655c8ea907963a2265cd01d1fe513ae2759014996f0bd479347cb82be0cda247c14d091d192e65b863d1971173e2e787cb0c95351e033843489230f046a3442b892210aa6aacabf1aa93a5e55c8e96957f2afc6a0507785ea3e5a82bc1e3066d411625983b6a087134c266818d1f291c06380807aa06301041d55021887a27f2809c12703e93ffe34586871cbd3f6e0c9818b08bd3b2e76585c69eeb057c19a4f2b8082088a78bc147210531667248c59078e393a0d6c03922b6449411041a982fe06a485141ab835607240d64c6789122caa4e8cd4d00e2319a4b2c33d13a1254e4b2833b12a53c2603682509dd303747f44d4d80e2093a324c38d163a192269ac06f09360ef2699c00f231530c66998d35186130e61e18d4c986730e47748c33078630d2774c3d107ba34fa765c0df1fd130e661c8d45078e) (ReplayFast.packedGroup 6 0x17d42f986daa5331bbc7a2529794620d9c4f94f9186ba04b433f867908b1035e06b8f9096732ce459b8f1ea52b18a4313851ca527089c18e52918b3e14723c6c6f11fc917562d784410ba90fb6056878d07d94a3e3168eb4a51b1ba4352528b837e029c5c95289893e01bc1de524b8c56129a904c5b101a22112711d209189e388c1ef8df0a41348241f383db1889274692589d104ca097c688528788da3372942c57708054a0e2a386daa5032cbc2b1527fa45e15a293ecef1083549ee83c82e70b8a475293cc145027e0e1c7ec81f5030a40ca93bd10100563f6403282e6a4eb08541745273802a0074045527180d60ee2937c1fd0109340e0a381c48e4f07f43738727010933c66788d028ffb00f43fe8222a4db11bc705526b95ea16aa934c3a5074214542d58418a4cf48a421952659bda383c2428cd0a45f09d42a08562a1af14342b14ea9a41614fc2b14d0f9a1e3aa23bcc779245e435a931c50d2389491e9238df31c5a122466b5261890a37ba92ec3130bf20c2292cc50b0b554956045806100ce10e2926c4412209492e6e792591a3934f61568d3ca4830edc914c3bd00d63bd2907c16b063947de033808aa3af37cc1ef8c509c37386c6fa847319b1473e6f98e1908e6335a8e5c5a90d5946d62ba85aaa34313b40a3917b818e071287fcedf1bb542be36586bf0bc9400e2ad866e83930d8c14186e70b62072416b81cb039e42ba0e4c74d0e961db43ba834f0392400a870c36320a9434e2ae866e947b158409ec6ef0bcd04de29884731479001609e8005026d3fc629f85649faf031c05f8f1a9eeb14ec8b748e786ce239a67dc19f03463332678ccf1078a33ea7b8c3a324a93c16051915721a600aa774c8e912d20db44ac492d86ce24b24fbc9f723ad330e16e8ed28ba728cc51d84dd124d15162aa85d2873f330c365839f0a8a081416782cb248215f40848b6f01ba03648e74cc381820e7a545c03715150a3e1478cc29a9b161c9074ce98c6243fa57ec62f15f92f562958bd4998318c48704c718cf231c2275c67309d531ee31b8f74975b152c6a6415982b22eb25cec67b173930362958c0c92130e8c782484588863dc236bc6cb0d8614ec92f8cc08b8f373c92e8dc08a8b16a41cfcc7b108a3ba41cf853b0acd0e7e48483a1040a0e7c422854519d21b6436b85e323362dbc08481730f9a036406e81410b8e41ca484cce900fa24241cfcce9075a33a403e88450a8a178c08080ff008631ec36880b31fae49342e285bd0b82380c1cf8fb5228a46d475884191eee146c18984e71f4d3f5e10991a11fae3fc2422c6cb0d86151463d88450a76330691486a6908b33a41d68ce902ca05ac422807d1213081448449d19aea095c6964909821247ec06f8ae2908b081463d91cb1eaa33a407f807d010608148fd83a31d620c4a2a2c5a319d2274463d925f075a0814926900118f633a482f925124be47dc4e88587075a151492685c5073e01f404182050ae6029c07f917b1d620c4c0a0802b1212211441b924b1981151663d854493a333a41d68c7b24be47dc67492510ae61b440b5831313a216dc2dc8c6910a2419a4e8cc7b19d249440b583130432496c03e808302ca081436c86cb13a22dbc08487cd01b203741cf802b083604ac2688af893a331ec674925124be05ac189807d0106059410291f70da203fc8e58eb1074e0e8c83345458a8a27448fd525f8bb63a5a92ec3c51b85496e351831ca4b3096c6b352579b9e0f5c6e052558a861472929d1f90c7e19047185251808e08ba927cdf1247f3834772c3c11bfd3b8e771923f1dca0a9c651524da492380a3bcd0d708fa11fc66e473f930e08cc4c0426b84d61cfc3bc524b8962229a924c06715c533066948e2304b635c265eccc5197a0f5c6608d0ea45b0f041eb8e709f6b150c2168c689da7019491a4d438142132c0ca4d0f9da611cc6874cc3831e0d7a660c4710912330412d8d06997b33146a18cbd04b63a747544cc188e212246604cbd997a330c12d8cf69e7b48b479e8fb4a48f491c66e8483199d491e24384851bf1253e19d894ea47b48f44efc339067e277a922c5450499490e48d836513d9250e4a5836511c909866208dcf04c2359a49ac93512860cec49852418d961b0c18686a6a47f3b8c1548ee4a3b3124c0964893912647623e8c7d1200548f6505833d139d48ee4b18951067625e28fecdcf1b820f7c620504589060eaa3e8c7d123f923ce1a388f2933323e44cc4ce9a08a041a672c21704260b1a670cce119d211c46725239867e0cf44c2523784c630f241dc4130d4920ce2978e32905b20ec416833b106548d62a2824e9e8f38cc2448cda9caf3d1c29785311bf1393624f84d49c97392c24484731cad392e72684751c9548ce2e58c54a463366c1548e24a45f389c2448cd4a1af37e46f88481199d2b0686b8ac118a60994617522d9f6a11d42448dee9a9717b43084d439a8632f423a8d4aa457315461782a9187d48a630d8566a08b488c91485b90a7631ec05e85671de24114905d20b1bda48ac622520ba41648ac1e08c46a417482c6255045a44e461429d9044a4570f341ec8de8a453488c29d8c7b0ac9489e91383e307aa3112913cc4b07ba37b2912ce13055236628dac51d077a00ac17f84572369488e90b9221809e3bc290fc415242d48766ce8de3054a)) (q (ReplayFast.packedGroup 6 0x2c563498b7516e61824081890914921b2c58b84d508621b641d9849b08862c545ca88a78966229a5cac18d032207641d1802b017a1fdc6a44b178b7212cc51c4b158966237a484cb7309c2040c3498b75162a0e9c484849308a610cc75e85b91542202c22188a2921313d448489db88663af42dc88d9088628b2484c4f5096a11747ea89db20f2242429f8b8117320c8458b490989ea225426184f1077a003c00c806b1dea3fd436c8a2d1212110c10288d8962b073427a9009174a2f741d38bff092641e429f8895096a27cc8a392891486194478791e909a63ebc4ed8923025e137c8438b9506422c525ffc433086a1b2c83e4bdd899a133c365908896eb13dc27a8a1516e61a4c5ba8a1d0c1212cc50d40bb832602ea5bac10309c22dcc27384f709d619cc44384f5142a12ac35c84f1039a402426684d3092a114c0f384b316ea286c82089fd2486478c32489d5067e31ec4b582411e5e158a349c4f7142613d4510879f0d26040c5e4c88d112228a452c86731542114c569c4e709991a4e2798a2309ee284c0818ad30d2610cc1d1888d14b11a4e2dc86cb0da2040c56986b70d6a22344488a251542110c22988d5210213345fc84d50c0a037c1d984d7123a07640c8819305d63ac44f78ba3017a0db43b58d490fd60eb4349858708392e2e2298aa095a713d45104a5988663bd424983b103ca290c26a4a49a10210ca521c6770cf614723dfc5b91de91ebe297846d0d12352a081c4f709ea040c3df8bdc82072e2c52c8bdd07e60fe40818b7309ee13c44428a1b0cb2284c5218a490f5e2b1e5ff847108ea2f248888ad28f5f0e943d74a4389ee2f741f98a591436284c5c58659110a0fe41d28b7309e2120c2368487158e290c5de87af8992114c3d74b8b97ba0fcc08184e116ea2dca52ccbdd07e6040c2708b7314b22dd627b8ba5142529661d28bdd07f213dc1f988850f5618e408184e116e6300c50e8673208227f45ba906708a6147452c85690dd6462a52cc4f7110a1eac42a855d13aa237419d808917160f3452c4b75895613dc0e68493255243a45ba8f0f2486478c4ea4ef78dd61b6a601c3f309ee18245094bdd820613845b984f317ba2e945114be597ca0f045e74bdd89e6288c2798b7317ba28d43048a3709ee285c0818c03146645242b184430a7e236c608c0df0871300e2d186ac97bb12cc5224ac7875a44445268acf079a124c5634ba59822120c2438a9b979e444456a4a4589e613d4515410389e613d40818a2b09ee13d43dfc3f31429138e39a8bd48207040c2028b42889745242b1853f0871040e3df84e3148a040c0508403074a2dcc2798a2307b21224238844b09262a6a225c3d9078207945ee8129087216e42798a33113613841e0844a948b1efc5b984f3148a0f64511848908e22a6e9618a6894f71b4421684a8948b13843df84f709e6285c0ee8493087216e444d83a5154205645198b3f07820f64225c44317ca298446d807f1d2d040e3df84f709e6285c0818493089607c436c843888971efc081849709260e945b984f309e207d404e889b1446122427883c107b22b1c530812120e5040e22587bf09c60e942708b7309ee13cc278840d0f3e11c46008a451536226c50b87ab07ee29ec2548eed008a040c53480f311b529ee24d842f03e91e7e2798a2288972dcc296840d174a11c4225879f0f0e3c841d5803b14f52e963df8b7309e62b3c2448a228f7f2dcc5d287be97cf0f645394ba5897e13dc20584e707e6284c50e847118061a1c5d247bf96e613dc202840b09ce0fcc5e98a1d0d0e2e7a3d7cb2f0a391eae29e862f0a39138e1fc84e28f231bac2f2457187820f645f38e8714e9138e27b84f307ea285a270d2d909c2138c5b98521075a104c7788405005a014c02a879107ca29945268a51056a3cec3d844e189c215c41d692d48ae30f945b98571090e0eb4969457196e6148427185cb0d0a1eac3d687af0f7e1f5c79f44e1a5c24b745b984e307ae172c2908bc909c21a145de8ef7176e0f9452e91470a1a4b142b852e187ae0f2c1f28bb325bf0eb453052dd87c22d7a96dc04d01914b661eb8b42a5af0f2c5d944e387ae138c5a14a1f87ca29722b8c4f309ea124c8a583f3143d138e2b884150822101c27183ad16e64b5424383e525a54b561f28a7089c70eb4271879187ca292a271c3ad09c60fac1f28a6489c70eb43c887ad07ca29c41d684f309c6067c969d111149915c61d683e514e90fc627b84f3012215c41f852d185a2454277bc56d257e3bdc2c652cf876e31a4536849314d14b3621791c4a5970acc77d52c588da121c5de911f15850fae27b84f307d51eae27992c4889713cc27a85ed0895138627984f50bda11b427087ab08951386279868508da1382964c09900554b1e04b802aa58b1a1427052c382d62b3a960c09301323bd295fc4f709e615b41f452bd84ca2f2a1f5c08f07d54aee090802aa57318ac7bb52b78be20bc295ac2bf0e8d4ace2b683eea56312cc92549ab808e01944d551b7a36e455c77a52af870a18b436d52ad8b361472904c6e724114aa603892a8a557156c28e4edd9dba094a954c54b07754a9e7558224a54b18cc25352a38a16159a623c3c3188d038600c80e104a23c2a2fdc5ff0bf61b6a950c62f0db617fc254529f9f1e14fc8e280711e154a762a08250a537) (ReplayFast.packedGroup 6 0x3dd427983eb14650fc603f85f70bf217ac3c743eb80fe17dc2fc85eb0f1e172c1eb83e5148e11445bc83f107d511462fb83ad1de21044534805314e211bc52643eb89e613d45db8bbd152604642288ef907d50fc627984f50f3a10545db8bbd164a04642288ef907e1291e5e983ad14e91e763a48b6c8f1f13cc27a8bef1702300408c84510f3a1e3c95f83f107d6305c59687491545276e03f89db148e1b445308a658bee3dda530c6d1220629845504a4793b601fc2788ef50872291c1d88a61074a1a4a530c4f31135276e4ed838e948f4a6c2fb85f303da12924edc07f148e17dc36891030b7a17044ed851c94a329445e183e1179d29461eb83d5180d292e1eb8c16948f1b445418ac293b71b2c4ed81e307e6393421a49db802a16e436c86cb0da2129c252842d1de22e1445188210886202c10287cd0986064c20d886d0182212c1b48b3c9213143428883b107d113860c6802a888b1ba432f410387f2139c2ce841880ff040c03f817189a60eb40b883c907c629820b8cbe1079a29b203fc07f0206138429f8c0702e20f8c54d407f89ee01fc27a8a1502062dcc1dd800f088a05743158a1b09ee284c77884b117f611c45e144458776003c6348103088a3bc452392cf07b22f0a1f4caa1086610e41fe81eb254a147203fc90900fe276c22983a702060fa42698ef107e60054550843289a7134c5e183c117c1134e1e483d517650fa603f83f313b60ec4484807f08a60e9c08184e109ee13cc58a83ad1de20054016804f00aa2a84521851d1dea15ac0f284d30822292c1f18c0717da2a7457f83e91811292e27b84f314ca29cc5258a5114ea0fa61f482b518192c5658a83d516852c560818b5e959f1bbc2b086db24e6290a563c6c30b72197c8a449db80fe040c1f989db158e05c429f914514b92b1e03f83f313b6040c2708ac7180e14fc56749db89ea276a563c3c907c64b7c2708ac7159f2e6c1de4ac78a7e2a6e1d68a72921301fc1f9890894bb291c5e183d914d9291e1f183d514b9242627a8a4700fe040c5b98909153613540f28ef50da21b0c51086090cbe1e6254dc07f09ea291c44a889709c22dcc3658a43086614fc54d8a20951f078c0f58a8f09a9291e03f81031586291c3688a838d9610b487884a4948f01fc52381eb071d291e0818ac300fe1294364838f114f079421784d480ff040c27b84f309ea01fc44e8a2b142e226c4538ac307622a0c5238ac7094a037c360862f11b614742218a330b3a1792541c10300fe2a0a563c4f3020601fc27a8a2b09ee285c56183b11136227477a8a47094a18bc3494a4789e6291a561c4a3094207ac3688438914f2dcc081807f09e6229c51b4a8389e613d451586d11eed291e27a81551455229e27984f51456288c30492b9146905c608184e1180e0f545e7407f874e040c5b984f709e613d45158a171136229c1d983b1150601fc0ee81f101be038c21788db088628cc5618ac7148e14742cc841d0096010c0b84a4789e613c452385fb0dde28d2563c4f311360e9c01581210ef2288a561cef109e613d45158053009205c203fc4f709e6285c5418ef509ea28ac453849d07620ecc44d83a7020613845b984f107ea0fdc28e85ff08ae288c0158ac300fe291c51a86ef0ac21b6c9578975070e2c3c4ee8233137d291e2798a2309e218242588a37148e1bac2fd407f89e628cc2b2844311b602f403f4ac3974a301c202847d179d01fe279889b00fe041a541c4f309ea28ac453849d09ee285c08184e10d8616e451984431446236c5418e9722264522541c4f30cb6301c2588a34914f13cc27b8a1709ea28ac1d38103114e10e4368909c914f13cc44d84f7142e13d4515810303d64a9425386d10c5e10cc349c3f50a39040e27b84f309ea040c4538a2b142e1a4c24984331d7a16e446d844314651a4e08184f709e6229c50b889b09ea28ac44e869316e613c4455849907660ec45418ef503ca07740f880df01c6236c2218a3315862b1c3378ef6958713dc2798a17162a2b0c778804f037e13b42088a370c1228d43778f1095872b0c5de8489159d2b0e2388ac2962b13cc44d889d20652a6e600847108ea2a6a541c8a709e6040c27a8a2b09ee285c45583b10766126c24c8437113622743498b730d961b642dc8aa1086228cc302844311b62c5c3e69013162a2494831818515060eb4023804500fe40744ba8ff119792c5627988a709ee285c2dc8a330886236c3498b73032e2c5258bc201162b0e7c563c4f3124a28dc27784df158d22ae21984350da207ac25448a796ea040c27a88a7162a0e9c58b8b99146222ac5c54b9996ea040c5cc84e717fd2e660818b75114e2c5458b85b90b821b6427a8493228e28b422188d9172b081490a4b1789ea3bd421981e509262e445184b15914e2dd4081890914920e8c58a8ef514b20794455867309a92c5608186cb09aa2dd44538909149210c436c83b309362f7458a844309ce23844558b94962b040c5ba85b9114e2f742738a3a958711d4561490997ba13d42738a30914f2dd43498103039a13d448480bb114e225c44a84b513e62c5436886cb0b8216e45508bf909aa28b4302892303c6079422182eb086a23648439145025e3f1258acef50866079407384d5077a1b2435f853f0cb9229e081890916e61a4c5ba860914920e8c58a88a714b1)))) (q (q (q (ReplayFast.packedGroup 6 0x28644cf8f7d039226ea0eac07f0c0e1adc0e686b506ce0746520868e834f07fc0df40f580fe063427b86b703a207340ea80a7018e02fc4cf88d3034e161c20c820905520acc12389ed1f0a0d3c592876f0e1e0f6407a424789ea13dc50a8887110a02dc0628eed09e6285c5ce84f10cfe43a422a8a13048e2eac5cf84851579082627a84f7142a22142798a17110e2e7405b80c51dda031c0c484f1041219fc87484551426091c1f483eb861a0d721f4cb0315da121455542478706031406380b71fae3f6484890c0841313dc4cf8f8504122b741568ae8841313dc4438ec91ea9069e053807f031a13dc2798a1712460624443888509ea28540e681d5173a02dc06380c50a3a267c0d3840f09d64054267900908aa27b414f861d00561e3412389fd0d6626ea0d3c18d17a615c4525418d831a191c10483eb0d861afc03f879707e62e1434f84331dea0fa430e842d093e07940ee80df0de20fc40d38a3b088623821f8ca25088623520d3c18d0d261afc03f86070d6e07440e686b507e204bc18781a706ba27da1f8c3f102e51a4e49384431165191e1f88209031a1b0c35f807f07e63bd41f481dd03d6457c0b9442d8dde1bac30e43f184120fac0c6807f0caa1e5c34f861c841313cc0c683f1041213d451586390d8201fc35d86b703a2191c4ee8f2718f60bac118842d140e0cfc4ba8eb5196e0c3c4df89f50d26236c2218a330fd21bac3a68a370eda0d9c1a6469381124842216c18d07e218e41f5842d00fd191e279818d07e2082431c83eb00fe0cec503842d8dda1872104c3f1031a13cc3238209146e1bb43758a07085a28ca104c64707e219143f2877f0fba1d740c686bf09e607340e98209140e1e741c64209831a13cc3798a330886162c46d82091351191e1f886450fbe1f540c6807f0c0e1adc27981d30d6a191c51984430d26236c3768209146e26a4806868f06ea2492323c6eb0de628dc3cf8a068c8b01fc30386b90d6a191c1f086448f3f1afc3ee87df0eba1f54347879d86e60d9c49289f51dc245dc1758b2113b91a4e27984f514560fc431c818d00fe172422185510dea236c34e80df182e1e742b1442d80fe181c35c81cd0d6a172c21643f1831a29141f586c309e6227444d8a350dde28cc22188db01be1e743498ef487d70fac03f85f7031a1b0427984f514563ddc1f584f3031a01fc35c81cd0caa0fc4519879f08860eb446d87e79de2013c08343f18caa1bac37983f1140d1e7e2798a3500fe17dc2868a330ac615444ed8bcf180205ac511847315a90fc651b8a350956288c66089dd0f320cec492911918e21f944fa877f06ce0e321f5c07f0bee063436186bf07e60fa621988a71de9063603f86b7039a06343f388d909ae0fa42fa85f70be60fac21b88ab0f3e2fe405d8a8f114e129477a8bc90b7224744f78a251eea0db422183f111aa15442e58a272076436c4ff43eb831a13cc1f98a2287d31f9c0c689f307d60fa44468aa107e629621f4c7e713e60fac0c684f1111a0fa21f5c3a7074a0e8c52443e9954224241f48a430a3a0ff477a81f107d61b6a46cc8d913e713cc0c68a2291b31f9c0c6807f07e62f745ff83a70bee0ec444688d91486422a46cc5bd1ee11fd61f9908a8fcf13d40c68a208f330cec3f3418d8f3218e40c6807f147e1fd446c49238bea17dc58948d989ea13cc51583f3227a2f7244ac1930176117444a47f589ae1e6431c807f147e063427a8a3109e628ac30386b70c3a17d42fb83f309d2135405d892303ca27cc7fa836d145a3de43fa877f172e236251fc4f309ea0634515807f09ce13cc27a8a2b0ce60fcc82185f717b926960c988958cfe0d723ccc4f5031a2694491879900fe186c518889506e623661ca8a04912b06343cc84f5134a248c03f861b1462137c44b8617112a2a842798a2b0c0e1adc35a86910fea1dfc1f98ef503ba037c1cb88d924de28124d2c18d09ea1e6444a889709e628ac03f86070d6e073435a861b1462185c3c68aa1140a269451f8a418fea1dfc0424a3f8d221a3c26b858707e6287e20c9221083d269627a8a31112a225c2798a2b252e0dc44d290f905224a540e341d98a7e45120c6c18d03d607c406f81d9143e01fc27984f1113a226c46d8a350c56110c51985b925361b6c51f86570bbe15d428e83b10f1e101c2194a3f8c56129422f80131de216e45288a5d0ac2495250fc1d9031a07c4278807f09e6037c46d8443146616e494d86391ff218724edca1f17ce2f3a216c391163a19121f5c6c9093a229a0ecc18d03e213c403f81d92536037c0f283f3172210cc1d183b107d612cc31586db0cf6290428e880b14a229742218acf11450fae30e807e83b306340f5807f0da217042de8431094e12a41d385f703b2195c520878e83b31b440c681eb086212a403f85f703ca2e4430e418d87d60e3c4ed83eb22fe0ecc24d849300fe28fc365842d09aa06340c881d917ba0e8c2738451005605245238b59156a11cc5a14a47875a05ba51fc4b313b5287e1eb8a1e88a3146c30e43eb87d6114477a8a3f0869290677880150a3928fe2de84f311363dc23cec5c1076210e23c7cbe507ae4b5a228c3eb074a13cc44d845108720ec4349445191360e9455043eb87d601fc2fb85f909e613c40aa8a7b25360e145878a3f13ba0c8452043eb93b610dc77a85b900fe) (ReplayFast.packedGroup 6 0x15443da4bab844e479256ed04f10f9188e1d183a70c42188c56e4ba587460e9475e4b9f86da3f3253ecaa316591e762d7879c8be3208c53e886e823317c408c4b9983fe06f40f1817295472a8c4484b9186f22b525c5c89d170b02ec43745d78dce175a5c0c5af0b62221c55a885896f313b44114b77904621bc0ff81471fcd2b0e1d183a715852dd60558bba96db2db46944b73a46234a25b6cd9b054e32725afc1e90db51e4e2988f2a8eb714b42f786bb0eb61f648c047538c5a0cc2179c3210d761d4c3c9805e823304641a382f31dde3dca5acc18706b12cb659683a3247d2d0e1058039011e411a552c53115492cb61d08df0964b0e841d18e02964300cc2959169044115c63168570963b14c411045398d921afc32f405f8a72017a58bc6c90d4d2c56113827496272af401283a109da02fc3594b038112041a57fc3a3074a2a7a576c0c1058921161cf8ffc81a7034c2d7884495d31b441714add90c22f4444b46e391521b8c4524ad5a1d621f2569ceb31d251c460458aae8a8b151403c8710959f208c26f8890958705542514abd874a0e9c3398ad2956b17141d183a501d210ea555cecd1d4211c476a4aa3874e12c425688a91376225a54fc5b908652a7636490669537062484b4a93818e49a2547cf970cea0c3c35446af81d21aba270c1ff028e0702123c52d048d060e286855b09c1050e0c1814303812a0e2ff845894f73b9c84a4a7583fe428a539c979096225ba538c155096605ca536c6a10d361b6a534c5fb08bd29867c485e694bb151c31b914494b30d9c87d4a518a8e18ac8a24a4d8b724922525c5730aea1b6a524c5a10a39291e27786b2941f0b6c830919e93f33df428e857905c924b625f84ee9217283c496890b06e627e2496c365125929162fb845e94831b4436186628803038c2004a3f8c2a147251acd570c7a3562518c1ff24f205ca516c21700ce0e8c02192c6945718ac25249dd8af2277250dca8906252866136822e942b34e431d8d3a93eb0b3c04b82c693e71b0436885e693db0d1c5bb828693bb467c14d809b05cd10062008ef493b716e476349d59c2a383423e8dec93a7037417349bf81be1efa4ddc1550c5612cc25247c98b461792346c57905822a1a2e8c68d0f9217424bac1531e11248e76d8f808fdb1fb469782b119451f2e31b87ca92130a4433e836091b30c3479348d384a23e2c03482e4889f1e6c22748a78bee12fc22f488d8c5a3c3a3f4c2f51fa91d061b290048b270ab42c987411ee506a626e81a88fcb16e41d984388fbf0a6407191b68fbb12fc88647d18a26117a3e7c4fb20a51e9e28685668f43031c855479f8bfa0c223cec4410fa11e662f681172251072e6c88dad068e36fa07ec045257503de07b81cb01f905fe370817f09ba2eea3cbc0d324991e3e1b2900502fa42c23c6c67922491dfe9228f8b0bcd1dbe14c809b23811db612b825918811d7691b8d668e9b130422c46458a561912378ce4b19c11ade35b922d1ce91bb68f78bd08d77046495b46b98da23b4c19a46b79cd239941e58e62829b10f42d7814c8d6b157c28e46b388364a14211445188a20c52349c60913a519268f7910d0629191e09084a48c8b00e415a8f7a83ab075474146438a16158a2f4c21724e915c62b0906a89eb18b419944f1a0c606f2270cfbd0bc1134e01b819d015d133e295916917a9127e37785e4888b195c2b3442b8b6610aa216c61b08890fc619c82331acd0fa667d8c81034232421c6c051045d0ca627d84fd01e9091e2388bb1198e352a101c52f0f9e352a0eacebf08e23ae20e9c11708ea17b422741cd975a03a495441a789b21fba0c8c4db20fd06363d387a082e33ef42f340f58a7e0eda03fc19109c1014e02192c8809f014c27a84f7031a285402781a7093212ac95480f5123613cc50b807f0c0e1ae40e681d30d6a284c0b8854f0cae14fc50d85630c863c3c87e87dd13aa27f43ae833b23c62c843cc924305d628740c98f9682e313d427b818d142a014c02781a70936124c443888509e6285c03f89db18d214340b886c7085a195446e861d0fee139c8174171831a014c02784f713b631a4286924909ea28540d38499092613cc50b807f09e205c430e867309ce1b6c0f385e882e3063402784f7034e13d42598a14809f3bc41d6804f020e06340298ef1001e0eec2868f8f15c6013c03f84f7142603d448d88d311ba10b42ef84110b46169c50e899f09be02ac54f405382e2063427b888709ea285403f84f103aa05542598a1b0c3a41044fe8203075a3bc4029804f00aa091c19d833f1a0a3f144ea896b03be237431b867110a9091e0c684f701ea246c0e686450fca1dfc1c6836f133e08262d482ce840713dc0c6807f01ea075427a8a150966187482089fd143612ac2798a170c0e1ae40e681d30d6a1e3c2a786430fba1d7410186492486064c7cb907705d60ca44ea4203831a13dc2798a17110e13d450a833b067e27544b58637020621520eac5f70be6185c83341a7831a29745288e8709a503d60c684f709e6285c274818d09ee13cc50b80f5244206247788053034d03d607a807f031a13dc2798a17084607544f681c50cfe0624187835c83ab13d427b818d142a221403f84f3142e248c4438b9d0a3a18cc2c381890d6e13c40e181df040627f40ea8a1d0d3a19cc2d185a90db6)) (q (ReplayFast.packedGroup 6 0x199c1ac81871ac2344c584850f908620a44248813067213740fd817f0a1e40dc01c852f254e2f5a3f8c219042a085c1ad83590d92415a3f7c587014e0b323f5c8170156201a3f0c5110ac917a62ec82190426410422844f7843208547dd437d82aa4ac21a5cdb5068e3662192c8570bd222143f588a30b5e13dc10c8215042e31ac88082e110161f8436886c30d96032c0f281dd214a0d8442f886d064a0e5c43d432586fa086410a82170dce07f46da8d991ade0d241a58323064a3d623f5c215042e3cd23f0c80b10ae17a422088848f930d9c42047c78f8e204c1b288408f8f0d8c1b788168f6f210c440836b10c91ed622088748f3b07f43ce47a586ce49ba2f4c0e90b8a17a23b6c213042a144413a8564831b06343f741a78c4a069a153cc99054e34923b1c213042e42ca0d4c213042e0b1c1628587014e06a23aec0c711611cb610c821716b11ca610982170b520b1a38ec2151ad11a3e36f858b0d1d1c4610c8213028e0c4a371c213042e2bb21d7c193075d1b7610c82171f851af62df82e88d6f025408440b1802e081435b807d21c602c483646b7802e041c7f480db01611a462a082711f4919b624990788cd30d741ac85810c15192e06f810a8c47193c32a86da8be341e42eaca5d1e1d16ce314854c8a330124045450f8dc240d41c544bb960a143c25d8c468a2b005c33c867d2555143e25d8c630792319225dc3d107c60f74740446788fa119c74d446388f211dc2318e9e8973136c26f8a3687d30fa46c0448f8b7204f2223ccb11ce6067c67543af8432085c33f8360874f005c0f580e301ce05dc07e8172874b1bbc7f543a384e215921d0c625091d0dee1d78dfc802f005c5518b2d074e0e841d1920b23f605ac32b8f3d11210b6637785610cb900962d8802483ab1ba48fa41818eda1d7205dc7630e5900a636586a8804b08c416c401f8c5a0cd200bc0170176007c2d18b0d164a02ec00f904107460e9c25a8bd10176168c586887d11520e841d18aaf0112171c19f882c803f2ecc1d183a70baa1e4405d4017802e02ec0c084ed06f621ba00bc82315461af42238b0d03aa2b0c4548519004a0e8400b83a3074a0e9c45588dd003e032420e9161155e2ae40b585c719e2192c31e819d0d6d007e223801f01762af42d48028803f2c3400f83a1002e0e8c388402987460e9c586815509521b545618bd100520094287822723a609dc1638fef02da0b6c14481950ed1111e1d183a702aa12a436886c10f9202ea0eac0bb004a0e8400b83a508322f0c20d40bb915a22440c083a5074e02ec26c8b8a8177111c44888a90c121b740ea84f703022a8c1d283a710de2e4431180bb113a19a434887f10fd61f845db91190b66216456a833b067e218441c82f504723eea223ca7d0302146428a850f088e21f41b98371104621340638b76888f0e9c1d18207072e1b04833442985ea408a0eac1d5030222a41d283a7110e21bc5c88623115a2bfc05d86dd114a22745c0855109e619a478041d59122146430e8429097612e41e0847315460e841d183a7088e075225cc429074612ec28c861d097112ee21485190c3a2a8c1d083a3074e11c424483c107b2075467e816b18d912e61d383c11d75111e1ec8cff02d631ca214c4bb085213a445485f10a3218741d083a71d3e0e941d18f8d113a111c44383a3074a0e9c4558896885312ec21485190c3a0e841d183a5074e2a6c3368ea71f1a3a7c25c888308362bfc549466d915217c630488ac897710a428c861d11520e841d183a5074e12ec2f8866d0dc6182441388a109b63a6c7428447084e226445588888dc70e841d38ea71d3e12e440f84df114119b628c861d030222a41d0887310d6182426c8ea68be3146430e818111520e841d183a5074e02ec5ff887310ce18247c644bb83020e941d38b8509dd10a628c861d030222a41d083a5074e12ec7458e8f0c1211b423a8873085233bc05d917c89770e8c1d283a7097611c41e08eac8977146430e83a3074a0f04757442987420e941d38e8d1d8611c4762437b830e13820c8c6c90d5106060c085f11045060633681911536224444e84d90301064644884d709d2060633688a90c1219ac28c81910c3a0e841d18623113a13cc0c086e3097612f438e88a515fe221c1bd84291d1211cc0a38cfe86f71b74335837b0e521fac84f8adc8e3b182436e87b48dc7188c36e866b06f61e943b987eb0f6e427c5c0887d21fa22920d3c48f031a069a35ec4b5165919b60c888ac8be306444568197159e224428c81910c3a22a42f883a106da18241d38cec8be319ac45486dd06da182434887f30e4204bc7e78ad483232af444e81911152188c2d1866d09e61bac1a2837b07420e9420c841d09ae13b405386bd0dca17c438e901b0e511af687e887c8bab1b448338a7c8323229444e86e306f622a4279866d0c4622445c087b70d7a1dcc3a78ab509e61b8c45488910322224437188a907422c345de85510f6a11c474a419189e62e0431187b70ee61ca43e3819116f2208c44383a1074a2c4c20c880d0b0e1752247c447091d2ad628c85150742143c1d183a5074e2ad45d28859101a3d94141884d0b5222ac20c889709ae1fba5e1c5a90191274e1cf89d2977b221c21e88a4976f0e941d38729220e19a45c54bb3961a0e841d191fa8f6b188c5c88aa31702) (ReplayFast.packedGroup 6 0x1fbe00b88688fd7005c42a47e5802e41923e5c0171d211f2600b91b08f8f005c76447b7802e2a823dac0170fed1e9600b8b108ee7005c5724763802e438a3aec01721c91d4600b8bfc8e9b005c873472d802e2fd2394c01721a91c8e00b90328e3b005c7a64711802e3df237dc01721791b8e00b90728d2b005c6c2466f802e3f72310c0171f79187e00b8f0c8bd3005c3a845d7802e19ba0abc01702ad174600b8eea8b1b005c776402b802e00aa28ec0170a39146e34284fe8a2f2c3c583825f15cd143e36585e689e7079c5af44798dc21e92233c47908cd11463708a58880316c42eb43af83fa48221c5c04116390e262ff874c86ff295c570432781ce1f92191c52525790b568889198854f16f4200404f809e2d4a141c01705a20c947ec4259807244d20fdcb4d157d06060c08d111a3a097461741aba44a34920d4c2a71b3105fe294858c82f737742358dd48297037c77a40d7991a0a9464340238e22008c06b85a919ca008e42580230432085c06b8fc3064a0a0c436402381ae41040118219042e035c7e1814b02f6210a0a5c72901ad008e10c821701ae3f0c0a5802302fe2192011c2a30432085c06b8fc3004600540d480c90fd632320a5c21702960da46c941a9a0be035a0a5c0d702960d8c820881882ff0a8c10c821701ae3f0c0bdc7c71b25052e10b8d9281af0c9406b814b0506085c0bf8d92829721b410c821706b2061c1d7814b02f6201c0fd417b8432085c1ac81870352029c0d5814b0dc205ec0bf8bbb104107ee405881c835717a443d41a982fe1d8c06b417f8296035c15185e90432085c1b883750f6e2d6440c414b81ae17a410c82171102052c1b1836f10e22d64412414b81ae0c9410b814b107a1c7411988630fe24154438414b8432085c19280d702fe0a0c43883590296203c1098215062a07ec0448f6f0cae09ea0bfc219042a085c6b08da31b4a0c847dd88628297035c19285e91102085c0a590e110e1052e2f4888103fa0c9406880ed01ae0a8c1bf82190046085410b8015075e0d643f88187113e05ec43180c9104a13cc1b780ab1916329c19083230df60e2206bc84b01ae17a410c8213042a085c45882c704ea432c0a5817f035202240d585610eba2d6c207835b06b21b2c0f28ef511ba371a0d5d0cb0426085c16385110b4e158a0bfc5e90fe205fa0d4c8b10426085c163814b082a08640d481ab1a3636c45d4872b1dfa085c10c8d8f0426052c16388b10bd20c4c0a38b5b081e0d147b98db28357052c1098217058e22c410a8415064234446af82591ad62ea43958efd1ee61dca0d4c5e90432084c4318313028e06a20a5c0d70296084c10b82c71162085413a8415014e09541928219003a144416a8dbf035635a46ea832117521cac39b810d00be1aec6eb8ddd228e0ef46ef87cb10c6022437083d517d220120d5c2131a3d052e06b85e91086052c2f4888111620c9c43283af10f20e2c39688190432085c1ad866704260b1c2c380a70432084c1898315025e181c0d587230d290e2e26e80c710310d2610c82150ea50c9e2f488810cd6084c10b82c70b0e0c9410c81fb06260c5486586070a9e15840a3887710fe20642d886df09be174216ac2191b5d07ee109821908a1052e2f48843116217a428785e9110205fc1098217058e22c410c83af06b60d64396840f10f21b2c0f288190b4e105c26e8ef510fe1ed470740d78bd20864109821701ae052c418884310ca07ec12c8327068e0b5468b43278432084c10b8d1b05ab095c0e542598432085410b8d5f068e35920fdc8b10bd220c406081fa8297096437183250296035c2f4851b0432084c28b82150a22085c42988410f921b846b48b3d1a3e364c11982d504ae20fc1c587cb0eea211c8838621111a213a12cc14b01ae17a412c88531082200c3e486e103fa49bc59e87ee84b317a445881fb018e2d6a0fdc213003a085400a8d691a3e09640458c428297035c192837f0432085410b883d105220bc0fd86e10dc620046b48b3d1b2636bc06881fd0f4a0b541a4877d0eea075c883814b064e187c19b882a8f931f2442147ef8efa1dd4192837f0432085410b8d691b2636bc11982d505a60d2441f910703ae187c8dc41fb907a0d9c417417f8eba2d6a06bc0d7107a1fc443183250bd2220410a83f081af086410b8359030e1fc42f48325042a035c0bf81a903f60fc440c4773881e35b225ec03b224d07ee19285e90432085c1ac818701ae05fc3f881a904660ebc1098373108621e426e81fb058a085425e84171ae5143e0608808897b0d141098215042e34546b18d8d081a36247b98efd0e56104c5d48d8283f717a41b98843042e084c58441a990b60dcc40a417f90620dcc40840d78bd20c940bf80d7046606a4414417f8432085c1ac818706b6199c3f883af0426216c41f885d102a07ec26e817e81af08541098d130432085c6b08359030e0d6c33383af068a17a428780d70353086410b8359030e0ebc418883510221b840fd81a882ff05fc3f7903a81af17a41a283af0432085c1ac8187042a35840bd83250fe6206440e86e106720e2c3be87750ee61d2c06b880b0dfa12f2405c4d910351fce10a82131a26085c6b083450fe635fc4058d7d081610446bd8d791ee63aac5d4480b875e201e26e889a8fe7085410985e9068a0ebc10c821706b6))) (q (q (ReplayFast.packedGroup 6 0x7d244ec62b0966197a44dc89b113a34242418cf2913b11ac2368cf8913733d468648999e4e454244bc09f03e9224686b861c908314ac10f4105820a21022a1c1050a850e8608283a0903b041440e4623820a188a444c105141d221e0828a4a910b04145344883820a29b240dc1051035164608285908edf04143b7479f820a1e7a43ec105131921ee08292a090db0414940486b820a47222fdc1050bf521a6082929a90cf041476e4865820a3f1a430c105255d217e0828f2290b3041459745fd820a17f23d1c10521851c76082871c8f07041486346e3820a1b8a36dc10520a1018e08280628da7041478d4671820a19c2362c1051f4117a608285e889fb041478944fb820a3c7a27cc1051e9511260828f248237041408d4329820a1b6a0fac10503e907be08288410775066608282150d2e1a742ce8fa10a39044e0898199027504160f791a506522d540f7810509fa3a1c1e083d502d62f8a194c1ef06522d5408284fd149e3a1c1e08ac8865307bc01f8b55020a13ec27c84fd07820f5c1ea914b17c62da44308beb09123c844c8878b16fa1c6c7ab917117bd0b562448a7e841f0194138901883df0b545a241e99e5200e489941e18a1a1592082c1e909f6041443284b505aa195c8d28a5e820b07bc0f08177020a44447d6410583d229e408284fb14be3eb48b68a6b0f0612d42f6863910cd07a610781e91106041413180330d8a13ec36984b50c7219747d6832922da444443e852f04461cc43e284490c1e21ac1e387a2889321642f683c717bd083e442885e83d3221442f8fad222221845b481e910d22ee2082c1ef03c221ec1078a53155a04145b48329222221b45794105841e294c2a7810516ca04bc2248a8108260f7c577486b90d62ed2434c3e514bd2196434885f90ca217c5b44865865221945f14869910a21a45b483e114cd21a6194886914c522161f383d107c62da41948bda910707bc0f0887b14b62aec441832922222e341e38b86910704145b28b6908922a3420983df170d1b3631c9196841f083c0f781e11f8205da107c20f042604145b286cd0d8a1b4c27c865d1f5a45b4028830b0c0a051c27786a70b3a16a435a822e8f0729e4535847114bd083e1078b6910c20ca48978782841f07840f7854f041e05ba440c78d0a3921ce2cc85e48f0721cc5f1878316d20ca453183dd17691e0e1ed878290ff008414f487d94f22f641e38bea90f704bc0b748799dfe1e6c4d348778066098c10148758a7e0efa439c87314de0f1c5e2487387a20f0c52f48718a821592434c3d110d121be8c8840290db0f1c577486b90d62ee41e38a6690bf2fcc1f283cb10be29ba3c1c78309f613f45e28bb507ce452c52f486b87820f3452f486590ca29bc434c3c914cd21961e883cd17e5218e0d0800489b715442aa88ee8757148c01f83aa820b136c082886509f6186c25a485fa3262f8a1cbcbcd0f250416082839710be218c5b0485f820a289a427c33f13b10e5e26d861b10c907ce4278a12820b1b3443286c509ae041435541e987be2da2082c4db1f4621940f981e109fa168c43481e9177e10540828bf083d3219426d8fa310d22e9c2d4885f09ae1b140f081e9090a0e5c568486988de11ac43488650b46217c436886b082a21bc224832922222b345658427159121be0f981e109fa2a5c082c3ad020a2372435c46f08d621942d4885f09ae1b140f081e917422b141cbc397151e224a434c8650b52136c42f86cd03d2463c207840706be2c9c5d08ac5152a0c3c15581a311e62dea26dc6c50d9a135c43284db0d49219642f886510d228a2432c4f90972219426c892890cb13e425c892489b7217c27c886b10ca136c43784b90b4628ca437c4f91249136e26c84db1252168c493486d90da136c27c84fd142d2196435886509f213f443784db087a285a437c86b10ca217c21e886d89fa246a432c86d17e245b45fb848710c921b62368bf690d7135c36686c510d21aa4514486990be247427c84dd1445219e2968fed2061219656c846d09062b448ca8ac490c713ec257c4af1441218632b8fc090bf135c0f484e090bb287421f88e090b7006404548598bda17bc5df918916f516f636886c30b8216f442bc84d0cbd145e553851690ab166428e48538b3a2012427c4411449213630b851c909328f42b08847a1ee18823e9c5ef0a4e1a1c2b786110fa63bf408689ec889b045c239844c8df314b424186850df21f8a421c1e703be4a2a420c06f15bd19fe0c9867f21d211741ae40f9815603e241fc80b037d20f60518583053920e60ff8faf037920d6073802a90630a4428e482f8bee20b67ed8f9690572eb421b92a89053019c28c4009888222da000c001001204e2413c5110acd209628885410a7e01cc01548238a2a203c0ca48218ce61a9a40fc6d10d86197240ec51d0ce2158a2a1c541042a194c789929b0b0214721d1c54107450e862a19282831b06341d04017802e3c1240dc0171461206600b89f8902f005c51f4815802e2922409c0172521060e00b81829023005c84c40fd802e03f235ac0170d69014e00b8052901f005c52147ab802e1eaa03fc01700fd13c600b84f082e3005c0b8480d802e49da405c01720c5202600b90d2900f005c8014805802e4a52401c0172055200600b92aa8fef005c95647f3802e3b2a3f8c01723fd) (ReplayFast.packedGroup 6 0x2c0c1e584150112042c90b920b0aba2e521e5c08920e2269c581804d1eba084c1e590af017e02cc62d835d05f62eea62dc2a3112527ae1b7837506d227aa623c29b0532142c8dd4c218dd61a9a60bcb19055a2daa1e5c3cb182e041c6108dd5082a10242f189bf0aba47147f44c21982e310c60cc3d91bb5305e4d382a3163644bc5fb43cb9bb6375c1e583cd18850f2e6ed89a705462c6c1e58de2934f269c2f18089243e2c0a608cde318860f4c6eb49a798222c0c04484150aba042c4d34c11960648841518d9f01122c0c2ae9123134f08144d34c0d985e0f646904c09a2a2482a603cddb17fb2ff46214c03a552482a600cc5517ff384c1e68e0497fb0f646ea4bfb9c4a0acc6944bf9985e348c1e38d2097e722b4848488997e6376a180c88906012fde6ed8bf59bc62fce1eb8dd4854b2c641528ae097e30f046eb40d7a166035c15882ab1a2d2fbe5f782b11a5a0f846944bef99420f8464e4be3854644b45f147ed8fda347c64882b51bc92fb67728df097d737046e38be78782370a5f2c6eb02e12f8e58c90b515090abe6ca8c93055e37da5f0c03f19752f7e1f08df4906714ac4194bdd96120b925edc5771de92f662fe880082bb05740f58ef497a72cb41994bcf965a408a5e6cb1b22612cf62fe8b3c9793114c57c4bb79f5e3c0c5db4bc583ba07ac0b94bc3976e09d25dfc09f053d2ef6025817497771d8c3a68fe8977314b42988d4d1ab92ede2a088668f9305243e4442d8c5610b25dac2dd04e92ece36886c30cbd2ea633c867d0d692e9e29f92a495930e0c19484f989f22b225d2c6d503da129a5d0c5850f552e2e3648b8a972335141e08d4e95971744565465b900a196a317c6eb0c5e0ca2226cce31ca2394c7248f211ebe11325c6c8870b552e2e2c28b2c8923010c04c80530b1a1e0c25241fb83f635542488d50970f107421183f909dd19be2ce8b2c86c3062c0fa812306c118be1d083bd0c5e19ba5c2cf2720f12e061fb8ef48a1f1afc2874b7d820a0ef25bdc5250ff92de6596832896ef01a412848d78032235a5b4c10507712d9631681d496c316ec1688325070e1bbc402832896bf1b141284b1d963a3b5a5adc48511352d6644d84891f712d562ba8ac98cf2147246bc00f159123363e786330a39231e46688d70676231a5a9c817103d2d3625f918c968b1e0c7ca492d925a107259ec5fb02592cbe6738e5f08ea3952596c6350c621472593c57f06512c964268318963b12242438ea4962727741714b118af21472586c22f00a2008c7df8fd10a82150c377862d10c22c1c18b85150b02203c3008680956b2ad45868c5d0782316a586c3cd07b2398a584c1dd03d622c40b74b078046175c5674aff8b7e1c44638829e95e7308465583c71959042e0ef81f10215279e04d80ea922b24541b489e695b32b645798e7f0c7e39e2579c63d0c8239ea577c1ff03790f3e5778e69079e398a577c3c307b639c2576c8b123b205ca573c8050cb92b960b1816903e92b7e0a3883895bb0e4c1ca81dd20992b667228e410c7638f2464c8c906d6234256acacf0d920752568c09501910cb61188b0f0bfa0cb4443851c959f186c566c6e90d4d2b2e0c581f4852f0a5c440c02311012b2600d880c838307940ee81c0958b1b2435f865c837306e40d981f48db7008c06e86db10312b0e561837106de248236dc5bb1fee41c436d868c828707740a14ac394060dd4488406d812e01b484148898b762c7c021880d070e008c34688890316055c091869106ba1afc2f34abf98320dbc1b888f0863721a42fe831a80db025c36981b500da1c7255ec1ff0ed12aee2ee85790a8214742fe869104e23f542b34ab981ba04047d2880d0316254a55ace6d18be0f1c7324aad900a17a2553c2fd06292a8e34e88689543008c5504a938bb62a4a180c04300ca182c04b850b06020a62550c6fb06bd2a6e4c68e86952f20148354a9582da05940fa4a93804615742ee86db0a390c06011802b04a6062c1808668951f202c0fa4a8d823e00aa540c6850d16379a53fc0611a8d16be2d78fe094fb203c3894a7987060bec537c86b005522f62e88f30917722f445d833b118110fe21f88be94db48047094a6b9c2634947078c9917aa067c005873294d3427486e4a679a4a32641588dda94c7077c0f8810894bf157442a4a5b8d821b442f2400b806e3dac385800a94b31ccc10e4a5790a20c6200fc01f066a14f42b1443f887e267a529cd971c09293e2978bca949714ac79b8f410441292610c831883d30ad40f44a438daa1b1c32f4a3f8142027442f487990e61472411c29d10464a8a439c5b510e5208e3a3829d2386142c24f85648f4b1e942f2401d8036007400c855b10451c4e2bf84028b2722342b3853d1e1d0e462b7859284d709ac1c84709811e067c01b870886af0d5c1504515870614541944427822e067c01b88790e2604ea0f4c08f03d10fb621383ec947b04245b7812d0e9928de102919b02e528ce2b782109463063c50bc18b0055283e2dc8e9693f322dc21f896a93b347ec9249216934f4854905498d881e26fa4b2c1dd2059254e1c2815303e923ce87c91ee916305040a48282915b081406e81f49157304492a443d92ee10f445b8c1112d522a63d590be914b3e742bc841c9147254c19f8964914301b403481f4889b17b4226489f835e)) (q (ReplayFast.packedGroup 6 0x203c31083288ebb233419441838dde060a325c975040a31b2248c3850bba166442a8b2d0bfa0cda037c49100de08140838fe901b602f43258f8f1de2482a39fc5f70259196e5f98996892301bc56082552355109e36488cc823b201432d8697065101be041807d040a0954037873f023a083c951929d1fee03744068952823b0954037910b042a020c03e811d02a612444138ff701ba22b404f87b5084e1d740ca919f024e43bc1994827823a01bc10a8255203a142c5e78153040a01f4041910b104e254c63b812714dd209e12a901d0c6a085406c8728892304740a9825500de442c10a808300fa08142488ff701ba22b404f8b9089230954037820500fa020c885811d02a605cc10a901d0a162f3c08f874d0056254c4358b6e823b0954037820500fa124439f8f5d02020944444811d0a9205945348dca8e7f09540378ca72216020c03e86ef027a156c107929d12ea3fdc45688610b022032248c9812551047612a910b010601f4128824b0a163fdc40688ac80df26d408e806f1eba2c6c080849111122f9c645449184aa164c4da406f9eba095441383ad1fa6020c03e820502022e0c800849103b2126429f816b092601bc2228f3d11121cfc6b3498d875a294a248c82701be26fc5c1900103b2405c36086c709212606800898d0bc5047608e85b50b6e293452483ad14a605940b58b1b040a2602529cc8d14a62fb2524c81f18c627424c0cbef02e521e656483089097261c4ca83f11301047609e8b1b0dde179408e86d50d9e2c3c57082571671047609e8a49016603fc58d855b0dde020c1028101109621e42e887630bfa07d408e8312949304f4377855b040a042406c8b6f2336298c2f28b1b010632440b58657149231ca648c20502e6050462fc0230e9930666f88b2b1a5121e6425887897cf0eb47438be71b8126d612a91ab13a1262e1b6898a831f063c3b449af934212c44d748fb91f60dcc4da499386ca264a5f9cff313612fbe32b831c97431b245d04acb829205040154abb8f06117a534c4ab14d12a6e2fc86209313254c0508762911348e44cd83391311109e1c184268db70f541e48e468d8b18a40ea449f846209341e5cb0f0d890c0626c89a882030a8c1e591ab093e168c0804201955a159a080cabb093e040420a920b093e2aec44481010db61d24180810b20e23d7429f92151542080448246db8bba3f4c2a086da860304046218abb093e105460c8dd48203222455d8f5d0046040407f830115360a9405f80b3120a01f40218acb00552a6e55d849f082a37546ed8bf1093e2a6c55d48899576127c20a921715763d74011849f0086143c1808415111202fc059890523f60d7c0338a1691132aec24f8301082a222490e43019576040424f82a30e920c047e94abb820e127c06b857917c6008c1e582a31576317c24f80d70af22f8c1518a6723362dbc5f98bee98bf127c06b857917c6008c1e582a3197a2aee2ee85db15763f4c4ee8c9118bd32f66f182a301ae127c2bc8b6f2336376c5f183e11bbe2fce5f98a94884f28c454a41c38046070c0e280451015055e2378426814b078c052815686ab0d540938308947b466c51e4cb793b2179a658c4ab1ea247c2656c8690c3921ee43d92a50a3918ce319854c99573e5426a4ca78b763b4a4ecc5b913b132464028514991b37f46f683c31c19322e6928d6f04ae371a639c599100a21543b183290c0217fc0964b1d8bb61774530920a94a70f541e48de8893f127c2f148ef89664752154ca530566294c1548da88e0300cc38048e5890a2c721dfc8ef11ca0cec474406f98f60cd4401806f013226fc1df4c638426213261cc35b0329294e69e8d189047143430e460b8806131c211449f87960a8c6318f550c164a644118a53093e16e48aa8ae3249234bc0d5800f24563bc41ec9206977b2ef43f94a539046182c94c82a30796318c7aa849f22aa348c0d583cd078230bc1d68b0293d700c43cc482398c6208c61c8a5313d6102424f8fb518aa0f646fb449f893e182a4f5c2a30c164a6461c89bf13d63e3c0078e8714a6208c1e58c631eaa31541ec8ef1160527ae7c780190dde470c4f54c399046294c61c8e05079a315261cc3ad1c0a0f046fb4a539c26208e30592990796294c61c86ef1e22208a61cc60b253231cc6318099187131ce529860b25320f2c4df8c7310473e3c00c800f1d0e0aa41518823187e3bc41ec8d9498e7182c7c780192532318c61cc3cb05463d5441181aa94a70aa461c860b0dde0a8c1e58c631eaa179494c915514a630fc1e681aa9873182c37782a30796318c7aa83ad0bca4a648aa8a53187206aa636c8ad19712ae64b1836f11d5182e3058ab898730f045814ab998c60a8c1e58f551b3d182e1e592a30546318c04b860b150e16ec06e8fd30a823fa40218ab897231744015811b02e527ae10b855b188e0edc315851492332e441e483d51a7d243e61c8d40920b27ac487890506d62462635c3850a3a2cb42fe815a98cb16041944c638546041c58d87ec98bf4a8c8488c7698bb36fc68e82b31ba1316e6ea8bbb87ba310a4bfc6ef030643bc2f0865d0b6a21324b4ca8516d60ad4570495792ae25a419d897e972b0f7c62a4923924648147c04b03a40e37da4d3c2050f923f12406c09f053e0a740c585bb10190386070829a921f0d8c1b8890e8797) (q (ReplayFast.packedGroup 6 0x15a44568b7302ea0e3430984271a2a24fc8f88b6c9a2b10545c3442796e6176c2ee81551ea22e9c0ef80230c0216642134cfb9dc624fa5b9c8ad02ea0e343098cfb127e47c45b94cfb82aa2e9c2b348ad915a15a2561c2170c9605d48128f930096025c2e848ad82ea0e343258613002e1b4c2b3853d0a7e42748f88c63127d1b4e10b804b012e448c2e886d2884f17ec213464b83ba3d6a309c1751a2a184c68a8175071a060410a854112ea05dc0ee864b24be15943778ac31f66234c67a88ac958715e442b464b82ea0e340c085410aca05d41c681810a8225d40bb81dd1a2a1bbc3258fb3049a26567ea862d061e197a325cf6f119a05d41c681810a82192c6a28d4b1a2a35140ba838d03021bbc46685d919f6150c00780710a7221847788ac3240634fc4ca4d4582ea0e340c0854112ea05dc0ff81dd1a8a1fb26a5c5b9087e34ea67dc6ef253a33ec7ea830f0a71352629f8b7c9a2b352468a8ac093bf213c25889df141535260ba838d1f7e06026a3c7ed135d351600b8d3300da35067d990189a7f3dfc1318d3108fa34824cac98706722652627cdcb189e09746b84ac39586372a69ec43901ce406269dcd251896098c6e34d3990b21472585cc7b076e2c2c2a383349a33171468c4d1b8c560ef268cc0e905d1234e2a088d29a2f444420e4d159ed2388a689c019032a2282688cb8b1099343662a8c2f056a307a684c64d0ca6186c5c64b8b8afa160427e46138c2619825c1c1230611184e1888ac08c1b184c280860c940718a45014ac3989e098c6944a1d9142406250bc4dd11b5281e78c8ee70942128c2a48f08940b18ac8354a038c4e18024f8c7b7086527a61ad835d052a285a4e7c8e71216273c2a9836c8e2724744ff836513dd0db65c189e906da2842262c423083a131438949e38a2616aa483ce6f12f1096e12d890714060db44f149cf91ce242c2a9890c84b7241c1b9836513e1087e12d821e934728ec4708441143906364e78a07140a06344f246bd8a163e9435e48f59586268c4ca837311e92e0e486891696b71a7434b8b789333078c5c1495380fe135248ac6d11715048e091895291f323e448a8998937f16dc2a6489b937e226c2438b5a9a0b221c34b85aa9a03333c2358cd297bf1ba432e4b2797be47aa3e8c57b164d0cde3e88402860b0c1419b4cb3854632ca25fc4bf08b531d663a803f0076320267fc7110d7133f68a591450b82052a67dc86116bd2f7e67d8bdf1bd933ee1ea8cf987b6384267ac3850c5a221a43dd00710f533ce3748ae699e31ba43544b79870a2de265ace73196a06746804a7b94f642da4c8c48913210916146824499df16043114ced8e8a3e143574ceb8c5a1ca2487c50b121d3396285856499c721345d94ce19b820f546e34cc799a2121c70a4cbd9bce33342448dd4996720f47714b4d883a2d342114c9d88d63b3a1acc6791fb60d62648cdd51bbe0f0c6eb492b80ce47ea490cdc1199611cc6e4411d8dd20472483c90712420d9c48848ed83be06f226dc4db1256155c476463ba4a647e46e7863b1ba500264bb800912d532363db843898ef1c441734c75992600dc66744c98992130420d4c7384861d42636cf67079531ae6e58dc107b6373a122c2450a39200e596880284b336ac12c8cb298c734a464e82b11bbd2e0e0ed81bc80db453c03645158dde145207cc36f01f127ae23a89ea874f07741d3481980462062278c02309e1297e0118a5e822700dc0894811a20220423f5c6370fd51cb6011872c8c3f008c30f48cd919a2cda33cc679170525764ae8b368b2b0af42ca4bfb857e467242ac15323d11806011885486ab18041aa4bf38b2e2f66011851c879708c41e54b43873a2d0a2a2c4430a891e6623a8798958f1b445634bd383163e425bac36f16e9133e15a84ce970f489c8c247e584321f92394d15b0e511fc601187f094032fec6ef499b91f6266a4e5cd211bee0ad464947d39cb2396c71e8e350fa6369a4dac423125a18145c3851c909f213c4e5833d1401243e28988a48c17182c20e485b8022216a39fc90f1aa501be2fc873e802f01bc060801689232f4c10a832e802f01bc81489b50922005c8cd8bd914b60cdc1c2854116de192a5f7c351058d2f6600b821900de0bdc0584b5b88de2d6c74f49718dde08642ed8bd8915b176c2ee854118d5124603785a70921200e8ad8802892301bc06080170bc622b424849618bf612924a7c971129e25825f6c29305912e2640b865e92a7049c0fa4017802e03040374837906e2ef2466cb0f04ba29521e0ce371c760f0471c401792a6233403786911fa6008c4da82cf05960eb4023841d215e2dbc051801700361d8a4afcb4107862e22056c0ad20b23cda42bc55b0dde201442b495d961e095c57044af895e289a36dc6db1c920f0c72748fd922e0cf447e49599ad2097c6f148e9828205ca473c8e911cd23c64ac894b06762572474cee906e60d944af48e791e2239c4744be785f60d625c1c2fd06b52d6651489ef06ce27fa59ccb93063529be63a8019237d29a62c684a4884f109c7bb4a49900e30824dfcfb916b23f2c44d49b58b4e01ba4c0c58d092601ca4a9d1d100dd2336814806f80de0224080d1af040a3fa406c80db0f922592037c06f020224fa456c2391fa51246083919b041e0cd419786d10a7a296c10c8490904f) (ReplayFast.packedGroup 6 0x1b443ae49278252350a1a1c459235a0d0a48dc9271166110448d49138d921b4436a875c91e7346477386ae91df11b474c487f91e644da17ac2f508521b241ad46779a1e3a74683847119ed060e33b81830f3f008c423813c8157247405588d4834f16041a9887f0f3d060e0c185a7034d060e33b856111de060a0d3c6770ac2002425981a7045e003c88d920a834f19dc2b089130bb6002432880230a2a277425984ab0ab622340c085a3129e2c1401185db0a2a156c2b086ef0652203c06b81a6929f103c07a920a922719dc2b0800911df1bbc2f28f1111de482a26ac80f09a923f62b58874877f23f41df484f909e253a481c019233d23ae26f88ea91fb23f419f83391205196e32d89b5141a0dd448949b586e20dbc49446778cee485a49ec9ff13ae0cec513490d973a2c0428e4897912e2b7a452c5d70d4d1a4e08281f503de038c01546778d262bf42ae890d114a0c441858141028e008c9058b8702d226d458289df096a07942ee85db0046126444384fb1592147433b8195127a028477a49df82d22b940f7810501c61f224dac02314b642bc61089b4914b05d47d789652262229455e84b4914b2bf42ae913113be1a4c7d790fd114a301a4efc6eb0fe2176c4688bf28fe31bac3f885e4914b27dc2ae8aa111021e34452469395fa1a4c113890c8d27243457e80230d26157490580171a663e3c2dc89de95fb159c29f920a80e717440394897828e225a49acb2d1e1d243613a89350b4e296c787818121fa48ec486493584ea005c0048afd02d2058c0a381410292184c582894512692c165a08b5107b2295257ec27512ca3c2c57e8935963a09d40c0893512192bf613a801700461a4c6998b1d04ea43f4004818114b63c3c486920b0a7e0ef422284931e7a253a49ad0fd14b610747878cb312691a4e55f91e8867b239c12d836d067e0cf43494897818602d42e88f9e8137026c44b484189fe3d044204ad980263b02248c4230922107255fc0c5016e174255cc163128b21ac841493b877a24ec5be493d95fa07bc1dd893b803206520bfc4830d0a05fa499c8091e8524c631085e4834f24c44a28933127224f40d3893a953718a468d46e19ffe39843448e5c83a31b840e8417786a605da539cde71bca1a146f04a6599420f7c60f49dfa5b634cc96083ba82ff05fc3f149b3990203cc6684995991e36441558dbe92c3008c5e48620921b370462083d91b8d02960f580a491a317f4434831691932a8c34b83a117e50d8e464837111a20d8c465417f9e5a05fa0c1c1831c45242601185d71b1521ee5d3851d0f56258243ac52b22d208921a1c5fb08b1060e0c1887502ea44441a1475b93ee36fa1a1c175028205240c190fd00120d0c43d875b175a12ea43dcee7160a209e4ef8a728eb716ec639418382ea44441a18023121a060c41381750c7243f47b7814110ae051c2898f9510f6352c484831106161d6a484c175004624340c188271ede43f44ca834310ae051c28981411f2a21ec6a585b50dde18e44568009121214e483a879f0eb735c47138db71be2385c190875a92133444163487b8012313c0c0887b06220c2c4848b071366096c5dd49b388fa119470f490d82ea444448649378ba22092486cf890975222618a9163063921ee622825d1ad521d601181830dde4a6452d85e51f16056c54d865e8c2716ec40845f38ada2c8207ad22901e912461f984ee86db24341b64427911224d21f3c55513650d0e6208dc107ba372a103c3430176088a0bbc5810d0104769548b0a8013184c49f8175028e109c0048207148205dc4568613023a2afc1f38dde823b008c2ce811c87cf00240bb8613157e378c1f38c42840f081c309893e840f081c21380090c2605d42f981530b5e0c3c2ce84908be7002430985af0046081c0bb8427115a184c34e86970b3a17cc8f8923b1b9517ce0aa875d10f61b445328f70840f05dc004861302ea051c55f897915b244f430e85f31eee47c46ef41778bb2081c7b090fd084e4964103817702a23d4c004861319620ef463748378c96409401180b31779109e41b802302ea002433083110c2624fc6cf84270fd920de004861302ea21d449f88371b3d21d601180090c2605d4213893f0fda20de18885af8c7625e2213c64b02ea1b4c04b820517790e360aa8b35254a0942004c4271a7e20dc00488ad0c2605d42d7802318260e3406b893e8b5f192c2078d4c801320dc69f842702ea0e34456864b0c263dbc55c85d9204a008c0048c130b5e07fc55e817702a221d46fe81a9126d16be00485ae982715e48ce88050dd2197c6828859102d2ae668a883782ea0e343098ab919f6192c7f48d3f106e05d40118d4521063a5c9604837957205d41c6861319f6184c6098205016620da609c023182635160ff80b71779304e3098d3f0012109c2ec85af8a9e16ba561c3bd24f6304a55cc1750c962b0c3698d3f1a8a184c55c8d4f107a21c484a4d4f82ea184c69f8d451586192c3698ab91a9b3a5c2b2853f08752ae61c6800901ea29b449b8dfc8b5f24fc4bb88eb12c62ae42d7896a9a23085c6884d4b92e612b44b74d459a7e05545d385649a7f109c69f80230b32215a69fcb73084d2656377899496e71bbc2f280231766185c31048ad83be07b40bb482780461bbc0ba81551ea218ac515889d03be17dc413910c884f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2a076c01701da17c435c843c824744bc18c41018d46167a07fc97712e625ac0a6895081bf027c279858106ad0376683890681b7037406d80d903d602244d340dda04e014e0808089010608bc06e80df096604040b58053075a195c4d08f3d08ba0c62029c10100a6037c0b284b3040a07c40f28b69075a47ea06ec0df096604040b28089040a048c0f281f116d2037458d8f6923f5037606f810102460594259820503e207945b480ff01ba022404180171de247ec67289208247040404491ab00a7081408480a701be04040b5816500a60eb432b8b9310d60c6410c81230ec5014e080816b040a042406f922109660224041807d00a647ea05dc0bb0f01037e00b8101011215a40b284b50252037c49f925113a104a60448083040a085409480dd0e9a073488491dd197104a6044910b042a01f43da812904a23b9c2868549157612a2094c089221608541028f270216048c4c4882a81bf040404491ab21a204040448d0f01be331459b40df802e04040448569010604a406e80df01fe3bc48fd91c50a16248684880d68253008c0808a9502ca005c0448205021221ac687816b0ec604a41d686ed198a2482376c5690dd92aee10287b515751bb6427896f1a0e373a085c6ed1e4d04061028107020212cc0859071234e2da45e1d22124151f9e5e1827e8203040400b85690fce485a4d3d1af134d2ee6261841882f32ee40bc4d4d8c3633c26a2c21500e200aa6a1d0f70f6d34fe3568fc31d6d346e32b85689353433c4d44d0f98f6223425a4cf18046175c6784cfd922212a2029c0ff014e014c1178b9302460c4a05ecf071a1d02ce05980bd0ba1316e62d8dde80a7451467e851100a5345683c8aae965b2cb48ce4cb9865e0ccc2a48cb8982b15a48fd49418ad2380a1f3cc1512820f9a682d0d91ba1249e493842085d341e41748d1923a921be094886e925f1b2435f8d0490df0284265886e922b245481148fb91f60dc41b7892e928f43a47c2829f0cf61332215c94712e62544215896a9a1f19e428e4d078aae155451c42a9855239f20c7d139031e44da096c1eb025a20d267dcded19f638324edc6ef13b52dde1528b3a847308e484a49df919e277c5044a79804600ac53c80c881cb0b9c0728d0688d7120c2358e1e85c73ecc5bb82e29a0f27a458949db93b6179a67dc47f19a1055e64c8e0719a2055c7074cf799ee24d24bdce111a4a09946e348eb91d625ea052c62d014923be36088ee849309243944cf991623eca637cc6f1c1d33de1968bce9907096c6ed4c779c3211c47164c6d89aa13ba5dbc2db13cd22c60ee81eb116205ca50dca1b06392b9e64181f294f3202c096459f8b3e1a845734919841e29e2292c217123106de10a81b6843f149410f4ba1804631da588c06918d925a65f1896885bf15f416f4a8d84322a32586c217162129ae5368a6a95ff453c5864201a4be08024c0c00f13012a863688ba0931308144c44a79a2622eda48ccaff238520c610c8a78852f0a5c550432d84320cb236ec6dd10611cfe48c873e92b325646df4cc5a47a48ea492c9251239267e17e89e8872b26c44d484dd11ed07ce0f988d487270e541c986c321e519de378867704be3312220c9ad117e11044cf4c839236137c4d141a39952068c0d08c8299bf49644f18818998f15dc2d54cbf8342376a65ac2471c15111e2238cb49953337c71f819f195102960528332965b15e48d4903c834f069c19442df85be424248fc23918f5056e286863102b5244e141871105c90d2e1a58dda92231b0448948ff9fc61832465ce0d1b8e18fc70a433b91fe247c19d8910916b054c3f7cb2d0fdd22be8f988af11960d9445a4cb183e21b6477a418d831a27fa64fcef5086a17041de4c9d8c0604ac64246af80ca146221dcee70d5e10ea644ccc71c1d2c0621b8bad1601055e0ab8e0a990b20d43db8ef498e738543448e0e96432c8401b803d19112c8665f80391909111e590844698df31440798c9e88eb386466b84751c5931b616d824a989f08ec3a84c218ea2094a08ccd9b1bbe38246db81191c2d0f3e1e78e66982720d421c4c07980e334470584731bd9301e6f68aa51a49135603f84d4970300ac41a8b80964f2c9c7068cf91bd92da63e68b6894cb2994649407b806601ea5f9cae922a12f262418396977b32ec5958cce977749ec07280e907710c1e30f830705c12e9e20782c4973b475c714437f87060dfc4734b358f564272590c1a10346321258ec6970d3a21b2039c0730055236e2448dec85c30a0c17044d991aa238426c88da96172ba45d64b079bde37e42368df2960b473c2379260818702d4061802a836f1a5c34e8619036d2c0621a843301ce48d2574c7452552187c93182e0957b0d6444d4aab83ca07740de430595d20c124fdc2e30c3e0b8436886cb0506047c4fd42679a4a38441338c4a945f0a0c17249fd9a5638a41338c50860b187c17081eb060a0a0a21dcbad04964914034843a93bf11044fe483581c620d24dac069087118ce3db863280531b0c01448ef8d8615320c8c6c1032112b625884ad145d18ce1d88632836f0f2c40941b1836e06c40fa44678bae1aa2127cc6d049d118e2338463136a120c47749b588c63274751494f82aa1294494c6c1129d0d6687c91ef06b1119e55584671d4e1194768492592521364492494f8d92) (ReplayFast.packedGroup 6 0x31441481cd050520a60ff8147030e06f405b805301d625923d1c7a3157e3f9a3fcc6510a2901fe03f845e807300e415a913317a91bee17c815a8c3f17b43fc44a18046186c524446390762b521e4cf290e661c2c3958eff007215b404783ef202202bc25b91a284b307740f5861e80db169c036415d8822167a036c82900da0396897859e80db118c41483c90bba176c0118a5f0b3217ec036892902ba1282036c5db1052118c2ae80f500da1044257924e80db118c414855d0bb603d454f856104aa005c03684ad14a610541d68b6d156210fc12c406d9052118c011855d0b3201b45aa829f150e004493e406d88c601b4008809724f901b623188290bb617741e48a5f10d217f400b80230e8e1bec18c806d0096039237dc8290bb617741e48a5f10d217f420d91110631118e414855d079217742ed80230aee14742fd84631f0a20f405186fb0eba2eec85b840b128e100a231c8290792176c2ee80230aba15dc28e85fb10d2101c2b0840b081e118c481894f0959240e5b689a090530f242cc84fb0bba176c0118829100221a429c4829905217742ed8a6114a513ee2ee802309f62164402856691a7169c7b4487ba53a240c4694829875a26221e4c96916a22d7400b83c910f60f544148b4087932d441e48b4692d32d742b085a7225a26bc4b4859f16ed25a65ae89af082a44bc4b449898b4e002243dca5507c62d420aec53f01ea057443d498184de21c24b9c263026d25ae29f916e92bf067447b486388f6218a4a8c52f0066098c111433194ba0cc249cc05323ed248612b8bca923709c448bc065120f010c04548fb80ca022a475c16911d523b6029813f15b123ae0298ab891d3028454a48cb91424a72452c6570d321872425c08f175e4164825484585b60b1a41dc0230dd2157c452477b827e1dea41bc2c717262e2a404c6c1162d1a7e0f388ec8d331a7c34c88691a71127e1c2849f03051f8606d81f488d72c1c2358c768a3f00e48a0851e8dcb035c1f488f68c3f01140b94441942a190431f8d5a860f3e5423142e58d4632b215cc6eb0d2e165c2ed8aa31a710a5e194880919590a56029804704e647da0fbd095253d03fe07f8b130b760b9401187110c321b2c36186a909da139c20885730da24254014821b070e161c56e829500a20c2c4fd860505022efc16f916515ca22743b481f7052e275448d89df088242e41b786e5010a3fec15c429783e6232c51342958d06186418b86031e7a07cc0a1cded1c2a32d464c40ff81fe011c02889651f5e1e345d040ff804608bc183829501fe1b44365871105ca0b7c30c82fd0c0a3e5c4f489a5062e459404089811edd03fe183822f102203fc18385791022062c7cb8bfb05ce07ac0ee801b004627a414b8a930d9215345768bba8053008c7d8804d0c3e00a43468579012e19d43e689d325b6105c29281428f9b08ec11e899f0a39187e0268fb105ca2c7c30f801725b6105c0a1826d047a1804638868d17b9050e408814305cd187e7d88cdf13c6467430f826d16110b962dd91788053211420b802305ca1c4430c802885cb013458f82e5145e050c96d45df8cba280c2ef42878ade0a1a3dac883083512362468f5f178d10064c784008f031ba4429859d17111d8e24483968e9b0c845e0425984b2354a376c8eb12dd1ae637590af0d4d1ade00c80110117014c04545f1955a158a257c561095b12b4257459f84de09cc0c1451f80720882036c2db00d9132627681c4895345444da8252887b004c00d808a81d70184075442b83ca04b21bacf471bed082627686ac840b2e546fb41c38b020a720bbc55111f1053620a84130d5904a620a883a821323ec5088375122d041e62583d31bf903fe01082fb233d036e24b8b4481b31a245408e32819738ac3438e2c817f17f40bb83288167262c4ce40838a4e147c718407d8a6e08da029c053017e298c02980bf0196020c03e8053040a03640b0813f0166070a06cc0cb00fa0814029808309e1032e85d80528167317c0d840898d861b2c3534053840a005c02980b303da2c3c5ae80d9019602241d68569148605cc1888ff106fa352c4af82570e7d02ce06580b3002e036404487e10106014c10280ff01b502ce06c80cb002e02243f08053040a05cc0598053146d03fe0a788e881b71d343b186b710bd036606583ad00a62c9a065c20500a620da058c84b1271014e029820501823d8c53180530182036c1028017020e466c5b7810900fa020c0b587cd01b2032c05884b30bb22da41d6814d041204a407f888d23f6195c2158e970b22132479e442ba0422fac1abc33913ad03fe102810901b2041c041807d01fd073617d8bd2825304a432b86510cb23a5c2c881c709923cf4641412981da03fe675910881db371c708825f1add02c60658053018208148cd8b6f0f9a005c06d856900a60304102810901b2041c0b58083233612d40948c7b13a2084c89780b1029a115451e830d0cee434437640cb80a6030410281090196466c5b787cd020e036c2558017039a12cc1ab80ed01fd0d5e02980db0182041c041919b040a2dbc3e6810901b20734259807d19d612ac215420989ce3f220e6c023039a036c00b8c15039a014c06082050212041c0b5808301b6452c8e28493147a25bc79e8823061a08220e6c0530182041c0418ef0829b291c2d4841d231a)) (q (ReplayFast.packedGroup 6 0x9542cf83010bf62a7412a80c50b3e0c042cc85610bb6177403680230eba12d2180c0230042006400885db1702168c2d386cf168244b41fd8b77002e10fc7078af706020e5a062c0c50b4e15842ae85db0bba01b400b80230b32168c52f84b502aa1eac19e800f1a660c9c778841b148e29f41ad432d9be60e5c69540c58b32169c2b0855d0bb617740368023096a03940ff8155121a1eac0628ac9001e006c0408327053e3bc451786b3230e06bc001832d0fcd06fe0f281dd037d0cf62d380c5802e008c2ae851d0bb6177419e80a7082a167c06290831671031620a80170046147439188430bf617f4062433d867a008c2ae851d0bb6177407281ff0e4606fc0f3831a80af021c02b433d8046157428e85610bb61774036833d101e12d43d5835b88a613cc268433d8046157403685610bb6177425a87ab15920a7c07285a300da005c06b88f7135222fc637816b0dc90cb6793832d18f50ba60e288f6842317f452f41f180e2152c1de84990776454c10a8655110e14742fa85f90f9e171444c41cba0f2346493882e881b3163467e40838006020c0a388eb01b105362b086590abe119c2bf40d9a25e020c0a390830126012c568800310be2e1a065ca7301b2032a041c227010504666ef8dd5020b0f6c6f1408386160464041814103e2041489785650a7e12ea082c0230006012c888816302d21594435853f104a20d405ec8dd2419020e0f8831102320af41618083158a0d6c566912f21d631840a388e7121622bc2aa807918a5020e18880a705860af408c90eb03e21a941518023020a0d147e180bd05ea0d64299814d109e072c6de8da11c66387c2b780830421072e19e86870396255c61f82691b390cf670e847108da37dc2098e2a8397020c3438b2312ae1f0c3b88377067e0ce44f0414d9b5a374c6c88dd11b92149c5194105800615340a381f102d2008c0b1886b0f92050405382c3057a046418890eb0d4a05340828dd3039636446e88dcf0a4e1a1c1c889cf1b8a1034356414d922a3eec5e783f91a25041618882bd0586000c19e836d029a34fc0828aae867b0c4408c82bd0586228c19e85530c7a23c46de83471b410cf642780031c6236e47178d9d18a61824293833d068e1ab469f88f107221034450825d1b0d1a966218dbf1bc6379c134863d12fa259c45c8edf0dce2fa43cb89490e8a25b22a6c1f1225e388a0f8c9ab06163eec00180b9018e059c0b590eb0622046415e82c30046012c21e886523ee34fc0f88569075a14e41ad89f7192107c6330863b03e20db41ad86c90d96153405e41f192b236bc6df8d690642255208cc2c30bc6012c08c8ef10b3d046618582bd0096050408c85410d2a3ecc1268fd51f7d0466188830b057a0b0c897814114b6060c025893902d63eec87e82a3213a04a43d38f99095a04642068307109e1f4a094c6ef0cbd000e05381290d4a2b840f8840d15b6140c5a08003082e2cec5b88b3316322dac5a5852d068e1a1c1c846a58436029c094850300060c520f8c1291682000c0f886a515c22dc45e48b628d4b2d8c05381290a06000c36786c70d522cdc56d8b0f07060e145b88b3316322cec19083470d12271a0f8c255014e04a42818003161e1b3c36383850daa25747d886a5119a05ac5ae865f16e22ccc5b18b6b166e0c84342863f13c104a602987a3000610245b883a90d9e1b640f886c70252104c8ba8b511dea2d8c34289a28f471b6436385e70db21b1c24f851780da179224fcb0f046205ac888818280070c4459b8003093e145c0a3830f09632c3c1c1838507022ccc59d83211286253224fc49f115a127c025800312722e945ae895d1a95127e00186cf0d8e0e1c0b591110cae127c2b4400380060a9658782312241000e3fc87a32246095418780230962157c426856b15c22c3c59b8b1916662cec1a38321054a000a258cb5d0f4609541c18381221e051c5a08ae1072e12c473b8b3a8ff32c3c11882768f472c3c1188277230605ac040802322222d0412a82a315c20e2c3988765061e1b640f886d50f464b0421c80fd0ff11e8e5ae8053161e1b543d147f99eee07623d1ce87213a12b4257863911ba2dfc5948b8e8dc31b847228e3f0d0a390a3a3d15905410c0618089b08d87090449a41a18342121401f8afa85730ae458e457fa4b220a42b144e1a29217dc310448f8db21b0c36885db171907360ff81cd02e5116622c848508fe388222cccd508ee335a207c0870ac907360118abf173104b60ff812d028e05cc7f38023157d071e01186e30fe5070e5dd90b6830f10cc16f8434825b07fc01181470f46051c4b281c3091e073407180e9028e42842598187070607fc0118d43038e04b435f840f08662df4285829d2181103e0a384e0838f061c1c1874720ba49645be8433081e102c0df412d828e073401181c31a8604b432e8a5109c210ca096c147039a008c0e18d4309660e0c3278869075a071c22c84e1025903160628a7889c3061c0ff84e1081a3f9a096c187083a031441a82fb0259070e24781cd01c603a40a390a10966061c1c181ff004619646a4891912ca3f9444681c30d960b7c86041c396360eb432886590cae0e0c2c881c7086615fc33a81c317522a0c2d588ab1e7a031477180b0891f073401185b90ff2123a414c6590ca22e320e6c14703d612cc0c381ff037a) (ReplayFast.packedGroup 6 0x140e0a38b9889f323dc059c993016512f62df8ce28493152412444b186261f2c17d874685cb000c172449f8d9213e2220c00302ce1b8a1f7c01100420e021ccc6f308d90e1e001809b17210e1600181ff151d0e0e15f80fe8703313c408437f82a6206a174c7ed07d20ba21b3c35100c620c212fc25f13a10d960238ef084bf097c1d6825504be011c02991f723f50b864588f0a84c307fc278425f84be0984134825d1ae9097e61e8c5304be0982169c0030ca619342af8887102e2e32156c51310ae1e9a0c3d0b7107a061a14dc5b9216e34f214cc0230dd22d9441d8cf50d6905be040816e83db16e407a8a9e83cf32646688e0f0a5e086c0f6878b176237b40f38e13080e381c533870883cf1a140f34157a25e34946688607082a3bc42088c99080e004c7078c891c0e055c04781ed0f2a0a6428385eb07de12dc22f42998fb214bc303861118e6376a0f6c19f0e35079e29786071e52404439885070ada1f143088e07080a32220efc773103d06b62208a351a6d06860408087146102be11d82e08153095465389d081231cc43e2861e811b02a437b403b875a09d2001d10f1682000c1eb8b50800702345a08b0f07060e141c38b6716762c648ab8b4b000640f4891829b05322dac542851300420c24599803b06422cda01dc2b707060e141c08983130a0d941b3884a80070e1c1c1915716962cec5a08b0f054602440018a850076023c0d08197015e1c14386870b021a3bfc3e18733035a0c2c8b38b33166e2dac190856d25663bec35d84b716e244345ab41ad9682257425e41a1967602440018b37034223340d6830b22ce42ac25841ad961e08c413a82cf0b520dfa0d0c09102d62d745a083d516a1024689882a303da077c0d0809102e50686063869e8123014c59d809103422a142ca8b9281232cdc55983870706455c5a58b4101222e4c570895d0a62147a048c053070e0e0c8ab8b4b070a0e048b3859504e62dac54283bf055a195c5b8408d8706077c0f38381012202340d68b6716762dac5e682c3037a014c2d485a712160e6445741ad811a0a040ef81e717262ddc05381bd058a140a046c09105022d041c1838100060b4c4ae8b77058a2d9c59d8ae1150a2dac24f8531071606b404687330e16412c0cb88f90733110c5a842d381220c2c0018b0f07060e141c3838116ce2cec5428b3316d6014c1558347093e2cdc1908983136e23144e189c5044e0b4c0fe85451295024614085870122000c491839906220c2c59d8b710f022cca1ccc091000604bc4ae85870502248c5a08ae107322a12048c5870502077c0f38091058e2e4c6cf80a7037a140e47b81a18f462aca048cab316762cdc0488b332272140c1868b5715162dc2048c2810b0e2cec60b8b410a522c3c1c18385068e0c8408a898305da0684165875516c61d0c20680911695137e0408087005512f61c58ae0873314c401d82210e661e241cc872f0f7a1c2c3958efd035a137c25e449f893e01b226fc1f91e662d245eb84bd1646137c36f8b9f0e3e43d2331c8590cc51f0624991728f77328c0798e128f6b244453444d3833e31f2060c0c101050ab615b856d011e3bec82c84d2850f38540798ca481230ab41a38091050d1c6e38d80048f57002c3e045478a8e479a1e7d1f7079d1e8e0ce8b3a8f031a1c293856f16461eec77e810d0bde27b23bdc8b105cd1dc62868cc104a11c7658088dc8d57014c4d545d78a3a175c44386aa8dcb006c009808a8db3098c78a46d580da2a5a24cc61b08c50d261a484988da7000c47544f789ee22d21b0c38306c118c631891de8d9f014c36946c780061c72224c003089100a61618028829f053c3bd46b385ba29ba0c5c18b17cd1aa60348bb6836b012c06481b50006227a352c26f15fd0dfe1c0837e8c1311b453045538046244a10cc2191939153600189448a8f16e44b045198dd6232207ac53f01e9091610b8244893318b43e5446d8bce119e02b85e4876b21b442c8780872312645dd4389872e37b21bbd22f04fd068e0d18ca9195e0674673435b8a822c5219ecdbf1bc6099468f432783fe20fa0a5c5c108660ed429f854b02960c9c13b8518864f0d6c1bb83910b823bd407181e508660ec42a383b50a7e152c0a58cb10a1a142c233846d0b520cf41c48ac5083613bc1938caa871317042198ef501c60ed40f581dd0a222b2c0b9835b06ee119c28585c11962052c21985471dea038c1c8846d0a9614fc1da833d0836144456582a30762188c1c4827713a214ce60384d192ee110c45b446da14e1ed42d5446786b6170421983b1076a14fc4ed43918b8210cc1da8ef501c614fc2a5833d0a221c8c55543778b8210cc1da853f0a960cf41b6435b8b823bd40f581dd03ca10cc1d8853f0a96052c658827706b50db61d6841c86b7219402284b502e50cf6021827701150c9e13b843c86372b2c18e42e58b220022152c8d701150846167829c82bb09dc1e58fee818b0714372405780ae105c0624057818a05740368057054a176c2ee82110ac2176c2ee80c505ca057418a4057818a0574208805714be031420585db0bba008c18d8ef5196207940f58b3d10690c6e2d380c502ba005c18d8be3087e2d4218dc5dd0bb603140ae831b14bd0c066f683971a49031606280111de201b406280190046008400885db17023e3c52f85610bba))) (q (q (ReplayFast.packedGroup 6 0xc0e3457f800615fa15cc00305710536001814c8d8f000c51f46af800623a204dc00301351a6600186988d53000c45244fb800613ea14bc003052d1a9600188ca8be3000c2f840db8006036a1a1c003068502fe00180be8d3f000c3f34693800632b20d8c003036119ee001894e8a33000c28c4671800624ea0dcc0030371197600186928c5f000c46846238006342230fc003143918460018d108bfb000c5c545fb80062e322f4c003125d16fe0018b448b2b000c3e84591800625c22bec0030eb9080600182008ae3000c5be455380062b922a4c00315291516001862e8a87000c5af453b80062ab2299c003114107be00181ee8743000c1d045258006207227ec0030c4513e6001888689e7000c44244e98006220a26ac0030b211316001876e8973000c43e44b1800621b2207c00310d50f4e00185fa879f000c43443a58006219a1c3c00310c90dee001876886cf000c42c4351800617f2194c0030f050b7600186e280c7000c03142d9800617a214cc00309f9046e001811a8523000c19441f5800607d2144c0030fc1093600186eb0ce62162119c24d0dde3c442f192990ac208cc14485e30ac2258c03c8c4a84673a1c107837d111a08cc4e6837b139108ce4dc8963046635ba144c017119d093600b86ef1e222ada10bc067120d069e00182dd0a85037e0d382bd05b20a640258217012e037c5658291049a0a241a890eb22220b04560838686a343ac029816b00ca444416089d111ce0f3a126c2910532085c04b80df159609340b580672222294a160c7a70c39093602588230ba24444160824d19d21872160c1831122485a148c299042e025c56581a701022c540388bc281bf0a640d382bd01be0a4413f808107490a4600182171716185c35a40df80060a64025830f012e085c14886571716194c326814110ae2134438853b0ef6037c0e3844103ba24da148c291012e069c15e829900960b041b382d921d60d4447389a509de1bb48888b9c86a30d442098c6085233f5404b81a7057a0a6402582c106ce0b64875821702d6442452083a500ce185c88885b30a3a0a444738118874b025c10b8aca86cf097c560806504962a347ea42c185b20a640d382bd05820a241d2830f1faa0d9c12f8ac1162201940b386c686cf43ac47390ff12ed0d463768de085330d9c14c8175034e0af432b827f1582488425982c10546014c10b835108ba25fc2994351834e0af41894299834e0af414c8312861313bc20689528533000c10b8097008617441b381a7057a014c1e981730caa193c32b835106120794030829910ca00ac07484b104ed0d46001805305120d441a9806310ca1f940ae43d386ce069c0ee816d06120a441a982fb0006010c04b8217005628b4032884d100a198c32988ee861317e40218367012e085c1e9802b0612019444643d3875a0d9c0d38053087a006c2fc82bd0582025c05382f70e5a45743a3883704ed0e1e14488e718c10d9e0d382bd14350cf6001836685b3031c0d3429980060794354827710c9069e02980971e2e069c02982990b2a286a14ec925219e12e45114299834e2bd45438c710c39069e0018097042e069c0ff8abf025a051c292817319de0a7a0d3c0b300a6025c8428595214e05d432a864f0006069c2be8c64834f000c30b8097042e0a7438881a706250666097831682e307ac8f640bb80060662059c5d9000618b4660888d1faa014c01180b30dde02ec0b889ab061a259432e82d9100208bc3108887001e1a946a04171800602ec31680b30dde33040a9888d00a6008c18e861b0c4221840b8906b02ea01b42b888571e62019435789070fa219ec88b417181760c7405986ef1982008c32b81708177000c31680b30dde3f5417b8cc1111a008c1878149028e197432f82d91fbe1a5440091110da62b9431086710fa2221c279880f222d02ce7ea82f71982223414c80b30a82083c58d80bb241e33047ea82f7111a0a640598541041e02ec58d806502a6008c458831d176605240b38387145d02ee0018023109a103c5c58552816718b421481531faa0c7c31c81d501661984186830f1e62093c6df8de3199a0cf468f8341007a02ea127c90509f102ce001862d03aa223414c80650166014c2148cc11faa008c259816b0d5e241c42d89ab20f2117418d8655171a0ba41e9865b09d2093c6768711098a21821e9cddd199a375419e81371a3d0a66059888d0c5a215400484b320f20a640ea865b18210a660598871111902ce4468fd501660c3c14c82710cae05d214cc0030046223412080b3109a3f54187830d0c3618b456b928f05ee10a40a9827f010e0eb41a4829907a61354538906f0ede45cc32a80c50fa231b226ac0530c5a2b5c7ea80b3061a09fc1d680870692054c187829907a6186c17b842902da290426a8a6709f2376a26ac023170223721e9c00302a621ac0b68b268533000c0ff886b04c102ce7ea862d04aa22346608153063e18e414c80b30cc212cc83c845d07a6196c0a3885523b60c721e9cdbf1bce378c6eb8ddd0682148437f87d907a6187c621816b199902ce6608299111a18b4214827104de215418e911109aa02cc4828c5a816723dc0598c5a89ab000c446826f063a052413888550046330435a8299048218b456b84b3105219643698f990fda1f444d884d509de032a294c26d01fd) (ReplayFast.packedGroup 6 0x15c06c8df68347002c2cf802d0127024c89040d9805a002c2cf817104aa17246f98d21188a14ac01980d904421cbc3de84ff0d16375206cc00b0b3e3484056c2b31ba900b60058057005a3c443758561096a05540b8818301b23e7c4b28ff509dd00b600581710dbd002e91081a3005a002c0b88c51001600b40568b9b1f1d02b670783cd1c0100b6016911102e2015c12a85c9082610148978ef1001e3e3c056820304a629b407983cd1929094e12980f31c0e17cc6924253992e17cc6434203989215b460f84cf185d02b60b88c7f00ae09542e480ad1a1a094c2b68203186a133c611425382e23122101ca4b183a0fb461b40ad82e231fc12a85c90159074e2b58a56815b074c6918c951bf60ad429580ac83a7074c1e68e0683a715b41e68c99099e3492016c17100ae3bc40078f8f180100462b08023052e1bac89e400ba442015c01184d70ac2157420f81a300163bc40088013066e0fe428e84530969002e01680570406002c3dd825303a6045c2f68487006244ac3fd41d38b92095402b800b04a600c4016848703a644bc69342538016080c8889221136500b626b9111005a33741bd8252805b002c10184d700ae4884143837b005a328c07282551936321c295876884a73bc4007856100ae296c12983f4805b135c910837b01ca002c101911100ae0954079926d0dfd002e910817100ae315489785c902e2002c60f911100ae09546868c570a3600b43e184e3185100b62e48171183e067c02b8d0d090e1eac28d400b89ae44440b8805704aa17249108ef106f603940168d0d00160e5460d8c25183a11bc08b852b0442210443a8a770e56141c26e844e872b30ac0cf8c4d08de045c6028c2e8017135c2698c79185a309c61d846f0016296211fc23f1165080e101856124423bc400783950d82068c1facf8f20cd0e561018ef1001e119c2b086d10b722b8c833420389ae444402b802306f64884499820309ae158402b855d0046107c25a829d07f2114c28e437b9de2004c2b0855d004645cc89e85f7092a1bac2eb423f942e2382101c4d7002e29d426c41d3949e1cbc3de81d31936387415a851a83a7293c3998f6b0e561e6c10181d309ba3c720d1c5b9222205c42b081a3096a124c4b284388347015c88881710ac21574129823f0e8a3c4437586f30b7242bc00b802306f6107c37183f50a3a18c42548b151246071447b8395034631bc45d437b880a06d2129c0571e221bac8888728847f015c78886eb0de642bc52d911102e215842ae8017047e08e480784371f3a101430282fd211a1e8414e8c6f04a611d44634253853a2cbc46a423f80ae44440b8912f036206d64b287be83630b3c41e41718a4a09cc907415f9b8234746e987631995046e692813719a1036606c911104e21b7a049c0932222015c21140d981261e0c888856100ae15740af842302c6046c0f281b101b1046e0b480230235057e02b809307e6345a08dc5530a66038c074872304a612d406c810b06f6108206ccf110dd613ba049c5610f064444137827100ae15740b484b502be058c20780170046296c06c86d3012606d206cca5b096a058c0b4840f0096031c06c8c0904761d44090811b01d205c206cc0230b6a18842dc92a901b21694229854682bf012c11f815f1e4e103c5464783a22209c45c340eb81d61522292c0170cae1494222843d058214f429f824d148a419a292c7a30f0614923d1c2731662195c8908a1a8a4b157401186570dd6149414b85f7149a419a3c1c05714b51ca62b08a8901ca0c4a392c0070e011c466068d248dbf300c0c146438cae3dd432190d70d511a7e29690448993025c853438580da1fc219ac38523d10c96011862085bb0b44192871085070f9c3ca8e1084132afc0b941c18f06082430c8283028e0c4c16e84ed028e07fc82d8fa90382424c7d5840f0dbe010c394806506690b761418147062607fc10486190f46008c3518fa90382424c7d586df19fe16745ad42838f46468410483111eaa13220ebcfab1f5207041c2404f809e441a0a2c04f0e4904fe02781d6807b00f45f08d20807b010401e8cce812706bc0a2813f03fe024c141872305ba1a7a3d1c4ed0f8d1a7e56b869e841313b43e382088f2b22fc22189ac8f07051c2644209828e082426447818b462372104c147063a3ec4104477f960a34048e745298a5249420adc5bb02b649140c1477b84da349207cc0f9039e2dd23b9c65700d91a361b88ab685b3105416c86ef196d0b6603685db09aa1bbc32884f90046156c40782d90a2a1a042c8868d0ac23ec420a80a71faa0b8c3bf818302d62ce23b7c3cf0a391da608b846f1e291d765c28bf28eab008c565471b8ee6158c38d851c812b024c04a85488e87245c12f471f8d3a16741d0851c8d271a8c03685dd0bb6195c349471b8aea0a62357c257072d0a26029808283ab130c144419180ae13ea04ec09d0d5d0406080861b03220752386c16b15f90dee1de842f06f51b7611382c68367010c0d98386870b008c043808107090bd666086dd05e91c2636380fc8b4b16943f847058c321cb237bcb530a750ae601182b888eb11d437b928719a51bfe5358cd089a730b42698c268def11d423784871c3d1b8e2dc87f48cc7312c70a8cd11a4a382c29789ea8007000c33143b580060ed22ebc0030bad1b7e0018b82838f)) (q (ReplayFast.packedGroup 6 0x232078c6d901df04546da40858c7209545e587310eca0d043998f6b006e081c1bc870101de03c413a823105d6069c36c8113000a044409f819d0ebe1df419586b10109069e14f81a7050d0a7e6f88f3d0c0604ac15a41a7890e09546378411080a1eec5368e07053e04c45a14109a2a2069c5f940bd8902218c34488fe80af04244cd40558426015437780570ee6185c498405780aa1bbc02b8bb30a2d015e05e859300aa005c21e8b1b0dde156c109816b0ca2015c3178a0f0549015e37780570fee0ad43d242a5817a011c04580610a9205ac14a837d00aa005c21e83ad0dde18bc92f82a508b621bc5dc42a580aa02f40b582950b2643ac1d6925f0466097679e8beb06ae25ba05ec055225e060a02ac639042607842b2853f00a6097405e8013029201544b28175191a195c15a88dd1c2a382c6f68c4b19a214b44f5425d8aca14fc1d6825d02d6294a12ec0531d2e011c92a88dd075a159429f8cd104ba195c529425d875a014c74b804724aa23746f6803f087a159429f81e10c72385429687991c160ad44c640bd8aca14fc02981e1042602f44b28175191a195c46e8ef11bda371c6258d6f1c2a334412e848912dd02f602985650a7e3a5c10981412222304c05e425991a6060a0d1c5670016158a01dc0532442068c01d800b04b23da43f6911105d2002c7df8f891ed20eb420281b1087e3d3c49f403b8ad2158c2a0912f0075068e91082a50ad2158c1138541063a068c16242a5a442169c89782ce84b34784910800b0bba159c7b48fbf082244441b380c5062e0d4c4ee424380a623720fbd07904e906c6507843280b31cdc08687a900b104a60218047059d004600581290d8206c4004801102aa129c743908d085229ea008c5bb001606c400488d703ee01b400b802305c215044ba881b00221fb42648d9e802306c4171801121b906c617181290d82002c00885bb00460b842a0897504b2090c1bf82e5054a010c0d842ef9a622cac6fc41b1875a01b425681b10949096600581290de609640088cc484b304a437586f3001616ec17782590c963dbc785901f0d4a07fc3ad42ef85c60b94173c3ad19c10a962dd800b05490b962dd82430046192c0ba8fb305162b2a171c1290dd61bcc36085bb00460b8c46b82e10d220b941bf8ddf0852093a172c8b10b760b8c46b800b1f660a3401185410ee21472171c00b0022192c7df8f0a84b31a44170412980da3d12008c2e50ab6004431681290c2233e2008c2e50ab6002c2dd802305c6184429c8b61051a004434882a504b20b9a172c5bb02790ad62598f94853f14ac15a851e852f14fc12942938d3a0a42134c0230a161b0a129d16f00161112008c6ef0ab60b94171849f0b020042110c0b310f5087e12a81831ed20602106c00b0bc5080e40384d483ef2c6c00441ef8b3a1bda0f1c56d073a148429b820d0a121cac10f41d39c2209a4625417180ca097a072c053004605547a88f7702e6019c42d80fc81c3371c6258cd11bda25cc70540578046188443c401181c20a7a005c00b02e20042016c10f09bd004600880e5005a002c02b85610046172412a803d1c4a34a466a8df103a61de423984591c2e1ca42708699140223f20e9c3971a51004607280108363108c2f286eb1259068e0118b15010205840b3809b159505c68888093875a05d2016c02d075a00b48888092805b167c2ae800b00ae158412a84af02aa00b4040801102e607740ff81710776296c84e41719e223fd436086eb1eee44f4277829d0ef20cb206cc0231701026605c8bec805b167c005802d0127002c0ba40118022002c016c78304e90046008800b0f06015c2ae8255004601148a284af1c4a35c46e58dff005a141c2b5856d0ade14747048d9b0d8e024c00d861322ae0d1417e8db70642017c39c82ee8127011454680fd1b6e0bcc70b402d8b9238946948a0118150046005878300ae095401185c9002238946948a01181615ac2b6856f1c12366c0518275008a22a43da806701f90046008802d012600647c780e30f7d024e008800b0f06026409091110126015c011802b0096107204cc55d002200b404c800b0f06015c25286c11e22024c1dd409983c6076c0f587bf03dd00b60aa80110016158402b8023094e2a84488802d012e0a4c6a3402d8046002c3c184a3005a024e0408274805b03f413a40118016015c0118011009602640168a5b217d00b600880990046012c2c6800b00ae00b41d98a5b0c8e00aa016c01108123a1c913401180161e0c2b08057005a07dc659801100161e0c0fb8057036100b60058023005a160c59a402d8ac2015c7718011859226ba005c1a300ae002c52d8011005a036412a877f072e05c2008c0930ac2008c270801082e3002c2cf81710e21024e016800b0b3e015c0e980931a5638ac0bfc2b31bc1024e06c802d0016167c12a817f072e024c923417f80ae0364005859f02e217246178d2f1a6200d40bf85070df1074e2e4805702e2002c2cf80d903a6080c6178d2f1a6200d428d8f2d0d3d080e005859f03a600b469541d381b2095455281a30406015c005859f02f20364016855d113609541c5872f0f7a17240e9858e8407015c005859f005a080c11080931a15088612a80d907161ccc3c480410d3e080c005859f005a024c66e420384aa0364016800b00ae239455240d98016) (q (ReplayFast.packedGroup 6 0x3494019810d19a22a640708d2500be385403e8c4b12a2371a086ce0b00be38548888ded08e20384076c07d1a760c02070c05f1c2a01f48978e0b1bda11c40a28e11189617b4905852d006a14fc36681a280bf382c076805f0622046c668405f9b8e382c03e8d251a760384668805f222237b41878db50f261cac08686bb0642044c6b7405f80be081e8888dec81c301f46928d3b01da382c097811708de0384707819b0826384464c8b7b033a376a076c20719a2444407642079c16045c03e8c4b006204e438b8731033638441ef87851bda44bc692419b8cae094c29f853d20cd03b603e9219052e482a03ec3ad1bda05ac668807d1c22017c023803f026e095447d80ec80bf0ea402f816b0752485a02fc97b00be3342084c2072416066c084420780fa3bca084c53f04a6074c0848ef283a7124c7ab8851226e0edc1fe889483372e1c905801f02ef14fc69a41459bda312c2a780351b8e074c09bcded0a46153c0a28cd1242e0f7c59391fb00ce05dc70a8dc700be18f4109821b008e022c3bd8d6f026e00043cc8e0b0c0604ac249913708c200ac8a583ff112905de2a7814519a2485c8fd80671b8e017c10d8047061a022c3bd80011add05162a79217027705ac5934137989637b41e285d51bf9046e239912f1bd904260848e0a81ab14fc0d1407d825e01f470580d5021338545488dec81ab37b432b85250ad20954139811a80fb371c011812f00fa094c32b85250a1644f4321856903824104707926509ee32fc19d407d9b8e014c6f68e15091201f413989ab21d601542c9884e80fb37b470a84890a5a371c029803f00fa095438c8c8b087a36d42a08603056a068a03ecd251bda1d8c70a405f9bda38441ed8e0d2432017c6928ded1c220f6c706838908e6382c8a391fa80bf34946f687930e661e2402f8f211c29017e6928ded23f6019c2a582770116004c09b87c11c1501760008d6f1b6a0454097825500ba09fc692800b0a82017c6f685311e2a33ec244916f1c29017e0008d6f00ba09fc2a0800b1a4a312c097805f24fe094c31c8e150cc64884297866d193202146fe405f80ba09fc0008d6f0a82002c6928c4b042a36d408a82551c1a017c18f807d1e2a120470a83d11bfa042493f407d9b6a00046b782151896017413f85411c1a002c6928031022a0954295852f1c26385403e8733043a0a8c169856280fb34947b5913b08f61044707405f80163494018811504aa2f0470a805f0446087490985010546384c17882070eb2383c7b5847b2275017e00582550e621d948b5834080bb00046b7826f00b344bc90b40019b6a045412a82310642000413e8c4b04ea002c02c8761068218e48978ea8800336d4118825500ba09dc69283ad064204540978ded0f261cac3998737021a3dac02f86bb05e237f4705850515d608dc67d800080bb09cc708812f062e153c118827d04ee01746ed85371b6a0c8408a8255075a37b4291803f078a37f41988227130e01f411a82d101aa1d64176834506961f7c62340d5807e450a03ec1150e7a1cec7b5875702760da4176405d84da35bc6e382731c22095410983ad1bda11cc70585f71bb6017431c913d038241044178be5044e05da02ecddb1bda00fc70885231b6a2d3c19081150a6e0d043b087670eca1cdc0868f6b0f7201f411a82ed0266156402e80d50b6205f41a3819b028a1d3c16b42078d460b4c9354201a48e3e9c23541df8d3a1a5c2ce80230c3214744f883670287101c8fd410b879e02ea077c6970525035e12f871d04cd027e2ce869b00461a8404f8b79082e102c27385a30b52014c35180d724be33cc14180ef096a12b40048c63040e24d2077c10b105631ea06bc59d013e1fac34186a300a616a42d184e70816105c208809f0046167434d86a116f2035c3378ad701de327c0f587ee81df23741a1814281af08e448f907b0f66237416f84b90285027e8208411082e139c2d1859d0b52014c01186a10d361a8c341829f01de0d9c2f884b10966091c0ef8795013e035c16f8ac3030d027e2d4859d00461a8434d83670402168c2f8851d09da1044139809f11262ff2123cc991c2a37b41238e0b23de459418b40ef8b52008c350859d0d360a7c3518cf3096a15f482084ed0822105c273868301de2aa464c8e151bda091c705809f23de20b2077c0230d42167434d829f0d4633cc25a857d208210442d1805301de23742e0921723f605ac8a38f3d12790a7e20885a300461a8434d83b5164d027e2ce85a900a61a8c33c878d05fa027c8d48315239a03fa0efc5a3048503be350869b03be03bc14f841118d50a7e350869b0d4610442e391fd074245148a3848b02d6495c22641df853e1a8c1528bb324be077c139816b24b5077e15285db0ae61a8c01181df17661044350869b06ce16a4273840b082e13b4158839f096625946e3879511ba10d4561899485630e7c5d986d1096605a48b28605023e0c2c15882fd0ce10ac61e08c5915e61e541588c30854b1044350869b06ce008c27484d50a7618ac6e5857701ea1b6a14fc0230d46214c5ef428780da176c1014207808e28620d3c06510e2004480c413f8ad20d6c0d141318a82068a089c54104a5044628581a281e31354077c36703450216105805b00ea0e6c12a8bcb079a1c0439583c707a20214078808d01de1ff2046c0370262) (ReplayFast.packedGroup 6 0x9c662925681df14941d6892a818b16cc25983b8802b03bc03280c5002a19540ac401581de0314032808b02b2193c05980150bf503be2d3806502b604e40d386550c9e03bc59884fd09f207c41d681af08160eb459880531602237476c41af80a6245c35580651a06106c0d788dd12f61bb456941af87e642dc3408429049506a611f84430ba5069e2d4806502b1056e10a850d02b60942062c06502d6245c35586970d3a150c1e580230d46056c58680c482b7144c2fc8bce82b31dc430e41578c6a0bd20a2c443000104e616e9234826f111c0e281a911ed049604b91c68247031c05b88bd03fe06bc47681c6804b03440fe86e724de10043ba854f0e96009413d411b91ba0002089cb850ea503ae6908c2f07be34b2058c00b04fd005600a800f0f3e212494e4063804610f442d844080b303ac058806300b103ae0058053016212cc32b80630dde03ac2dc8f1124aa07b42bb8591008e0c62075c00b0bb2156c02980b10966451432b806310b60eb43778023156e21cc40080eb09f6497c67b85ff04b903ae37788732532182c075410d8d560152058c06d16e5018e029800b087a216c022808b02ce018c086811300ca2234030816b23ee0584925806d075a1bbc011814710ae0ab400e85830af60fe435e82990bb210f43538ee3059a13bc18380b0822705ac01183110616051c42b85390b060fe461c410d82d601b41b641098c52156c4df41078dd2214c14840a1906a00ac0508ef481db1b1c56540e58dde177a05ed0ed014302840fa4093975a491421c40919bbe36fc3208de2810b0244527407d8a4a346a02fc15501ca129a002c17500462e6402188bc8003001402f8001012500de13881a6800b02f469280371c2a021403e805f19a237b401f800119f638340768717027211a4002810f022a382c6da8ddb10c606747078c99114e010c10c8e8714a503b6398879304aa069c64540bd810a01f40008106806f017c01b8607063900de02f8cd1000238346e3863f01da00fc01b8ded1932376c05e84131c1d03b60768c4b008e0004084825512722632084c0011c1a017c6688dc70c7e376c05e8e0f01da312c2408109000a067464c8413026e041c70841098002383402f8cd11b8e18fc05e8e0f01da312c2408f6b0fae18343438e1308222c9c083c29514a503b602f8cd1000238346e3863f090201d46ed80bd1c1e03b43eb860d0d0e384c2088b8681db017c668807500023dac002819d02262e1a02fd11100fa444402f808580022c9a02fc05f0002383414a83ad1bfa0f0c6f6405f8002444459380011c1a017c705808508ca081a042c05f1c1634940008e0d1b8e03b470a85ed0a5e18fc042860f18961f640228053075a1cd46f6879314a609548fb40ed9a4a017c70580011c1a0c3c6da91111bda12346fe853f07ba312c0ec80e19376068a042c52f0c7e44544a8406b80821f8a02fc05f1c1e0004706806b08ee081a035cd2500d6376c8348b2b040d01f60008b8680d744440008ded004601f40008e0d00be383c23b806d1a4a17dc38d854119160e5a02fc00100be01ac208807d80462e1c52980671d0e2b1c1d387091de901ae103805f1c2a349409080011c1a11f41cb8b2b04aa34ec64582a314da06ac02285410d2a1b3a02fc121000217dc3ee8e0700d6017c7098d250826326453683c880d7443426085f722c21a4c329864d0c46008c001881480bf2e1c52980451d0e008c6424001800201f402c91112415000602f8059000201f4888805d242d016e02c805f000244bc02d811b00bb124c8b284c3223a01ac2a9405ba25e048a02cc059225e017c668802700fa371c02e808d08b9016603e805f19a2009c6e3805d08ba124c905807d004e09fc13a85410016349402f800119a2371c02e845d092637f462592210822094c64c927f10660212000c001225e016a000c05b00b23344013807d028a3844005826f1ade371c084800080b7009c03e805b1c2a023e13f800b01d9016e0478e0f00b233442438d252442079a02cc05b00b2009c02f807d04f219b4083405b804e01f4005805b01c23854076c65724fd038602d9111011f37b4707848301d90236249920a80b701f4013800b0eda312c8888ded006a017c707898106223854905853f223e068c2f586f91c262c540a6402780fa312c02f810d03c6084c6fe805b0736009c0188e1501c24444910912f19a232240ab8c99164210146928e1314da1ec4703820b03d21cac399808f011a44fa091c07d241500c632b8253058229141268568804f017c0918497021a078c1098013021e009c00d812102560564668803102223bc46f692650912385427086a88247017c22e8123021e006c0928121096a00c603e8c4b19a200c46da81e30cae13d470a821d1b8e4a746928d3b0e9a35ba091c05f08ba078c03e91731f2a17fc3d381e109aa056c8888122842714fc249911d076e006c7ca85ff0f4e283c26a41e3821a017c708821319a2041c249845d1b6a016469282231c2a322424485ef1bda19b42088413080a35bc7098a6d03c6381a111c07d00be1f040098ef124310876668810d1c2a44bc46d405980fa0162083ce1100fa041a109d111023701f490c410d80fa043469d896e8227104c64c410da25e038602f807d028a3844905866d03063fc202fce0b00fa312c02f8e1501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40099221019a2914273867307f6040c3f7887f0f8e1b4c96d8312819b070456c401380fa195c89e8031030a002c01180cd148a004c77886430845033601881850016014c273841f08460fcc888912f11ba04da03ec657227a00c4005896b0046061c03e85830146100c7c284e70ce6132c33f83eb08aa137c93f407d8cae44f4018818500a601f452284e709d619cc1fd8419238e107a03ec031001625ac0c38657227a061402980131de22d3420c84ed15b100c6018807d0cae2bf2055c55302820652018cef10336004c018407790e20602012c0250a8202ac03b87908157008c14381a2814b246c02c40258046002c012838500ee080c37585e50c12005420a920a80ef0e142ed85b704a61ae2012c5a300461bac2f285b50b6e009440b81a2804b1bac2f28f110016208401283ad225e1bac78880170302013e4fc8000804b005c0c1841d10b62be2006c02503820032012c5d913fe235401289ef145211e43ba876b0efa1c3c3358b59001a289437381fd03fe051c03b8a7113ae288422187270c4a284c02785b1137a02941a78281039642da052c4790efa1c3c0fe81cf15e203ec053807515bd01de5128fd502a60bac8f490df00ea073c22180fa801b17644ff8a25004a27bc46a891d0e821ddc3ea87750ed61df4387872102fa1c4c0fe888b111e034c514866b207e2e8c1758077034a04bc08a83170c0e1a3c0e88589001901de48e802513de17644ff8a2511aa1d043ba876b01a628a45d182eb207e0a0433587770faa1c4c0fe8023014e02ac4d0807708a21e740e8829d033e284c3038ccd07e60c5402880a5044e275c479843b12de0fc44de407781562684053891d004a27bc2ec89ff144a1d043ba876b01a628a4824903e801b110c373910517d203dc06680cf050a01dc00640d38bb227fc512802513de235448e87410eea1dac3be872102fa1c4c37380230c36034c4d080ab16ea1e5c26b8a1301f24a342c38107057617144de40f9944a199c0e4878f213626f2069c61b02fa16a48e58acf09ae199c7e781990699009651285d913fe2354011844301a607e44de80f91342089c096891d004a28a4374861b0cea12640808aa706ce204a07cc2a301f107e610380f981a623542ec89ff1342289422186e7025a24741b780f90e4e135c509900b053a07e46a642079f36046a069ca250bb227fc37388d503fa25bc1d7855501a601e44de8a13212a08c413583390fd2275a0fcc55f0d8907de5d9865f0a72041c7db419985d60662080c10115a907b61278abd11e907a62bc883d21221efa054c50d048202a206dc14703fe036c41c808709e1079e3b786530345024e7df8f8b0dde1bec192886080d3092c034809283c7014c08d41b19fe206c20e3d0d701aa27c20e2c16d0136137a0c2c00b004607142af8185104507160d186170e3506ae0a381ff1cd600120c4c1d903ed061600582b90b52048e01182d281a3014c26840c3a466314a012c0d103f22e5c1b9877d004a1c3c84740bf8c4e181205bc02302ca05b40438081098a28c44f38548816b0bdc3a3408f875a023a03fc0bd083901be0fa832900fd01063308978805706240158185008213b489e404180821f1c4b1402b8082258c3e381890082258c0e28023017e010c040880b030a051c01580b50186174403781c10c3900ae05f81c5031201044b183ad030a0204021814700a6008c4cb80b7157e13b40918417005629e4506882301be094c17d830d13ca06ac581836b07ae0aa20c4c04112c6051c02980bf17560c744678029031107160a389650082258c05f8023157e0cd2020c041017e06360a381ff00460822020c255031a061405f81470082331442a874303673d5403e831c808306344cb8185017e014c467807904aa310400a8255122e097c2b4804118b9063606380be830b014c4678185031305145044185817e0b6411940bf817e282c0a38aef030a00144cc8aab066a3e7c0d9807d075a06240ff90c9148a27fc4b185571c3502fe0a38aef030a00144cc8aab066a3e7c00a84ab036607040c481c509ae07fc7f3802314e2193c30b8655031a3f540598cff061a02fc16641b393fe051c4cc8aab066a258c577818503120c5c8f780051f3e0c74023826100ca44bc68786770de2015466241af8c7642b2072c81f01c9069e12f85ae832320c4334415ba12606cc7f34159804620d408d4157856e257a026d1ef062d00a60ac81570082013400b85e32072143c2f380290dd61d240ad8ad106be05be1278bf682b701042f1801701063ec420b81d682b301048d94157808246cc4ec804180163d5201ac035008230ba0a8c1570851042e34e810a8133168404c41398b720362077c00b0535036e0a8816e815f003c05740038c52000a054c5110c65009e0f5802680b708543e6402783b6036a00ac02724a20052013c027002b05ac00a831c804f0d94029816d008e0e1c8fb802310b610f4015816b002a0c5c3558fb100b6009c2cd880306aa06448fd402782d600540138243081629fa013d247038a0fa448e401580fa02a400a805304be134401340a98b4e4944292801701de16e405489f9004d03be292813d0b4644f4077840b002a05ac29283ad04be1dfc4b740ef8046166400a89350b4e494429283ad01de241c20d81390c0245840a580c4827317d41e784fd0de6) (ReplayFast.packedGroup 6 0x14c033822701220c4402380411d2e22ac08d40578d56014c0b0830b065e019c113885b012244bc0a0831100ae05ac87581470106011c01180090082184c165805902221e9c45482a101f6269449e80e189de080202bc05700cf0c4458d804080af05ac35580530622089c0488003121200241c28809137d0106355825f02d6015c31d804080af09cc0b586610c7602040b3814721d6019c0b08755044e0c2c04d80571f8639da033c3ad1baa05ac6ef8047011609cc082402b80a60244139912f02761aac029809104e6016c036800100ce011c875912f00462fd406b826103fe2afc40580c703221e541b1844300560dc451d40d7844e196a037c1d920f209da01bc0670956008c14a8e870a7e076406b81a300de00dc54d865318f603842fb851d0f6e17f42ca84f90b0a19f489b831281c3076429f80e081af076429f82950956014c01180d7008a05848fb8167001609c463d80e51456435c0a0888903421972072c053008a47dc0ec827118f6019c0b38e87052a008c07e83a7031e0c5206bc295063901be7438067008a058406b8167074e17dc03740d78a7e076451581a2818b0c440ba40b79fe22ad2058c05b12ed01260298048804b009402d40a180123c42024c0090091005e1eb8000800b016c00282a3163600243f64005802e002c42d82a30086028406481b30009029600b90fd00022adc4fc800901621bbc07280a500b2223444e8e870ab6031c484885d016e0ce40628373120103165f88dd4816f1b8420684ef112a27dc1e040b180b6005c87e8001156e27e4856833f1d0e2faa02fc16b02ce017a054c011041d02860a38449214d024602391f680e700242f2406da12a046a02dc0090bc5013e004820c804f008c0d080731f2d0026013806d009e00240a18a9e809f000400b85a7004e01b44f9906b215a1e04875805b0121009e2d38027001247ec01380010012101c54f83ad002e013c897827e809f3da456089f8804f166400585db0bba004c0788015004e3da40a985910075009e364800b0bb6008c0c18afd0a2a0882010c697079500262d380212552002400b821f009e002c13e40098042047495485a30012005c0118e8700ce00540b5924918d2452c24983ad014200a4294822b016e031487e882301b6009c20584ef01ae254a013c1ed004d02860108009002a3a1c09b405b81ea2172010c5b900b6002400a8021001604f4355816b0b46286a010c00900b6005400582770b72002402d8015001604f4010849309690086054805b212a011c00480150016019c0b285b9004605b40508021256a143c897839902d6168c215814f06c2169c0b740a980b6011c004801500ce05942dc802302da0284897816b0b46049c2dc830d021e0e6411382fb005206f41278ccd1baa0b546f3405b8152002c13e85a7015202c483c80710a96002c2dc80230a1e08ac2cc860117021fac17f915100b64232058c0b1015316e405480090bba03c406a85750b22044c773818304b2054a054c0a9175a060c8888407036902a600483911776425424d83b11dce0ccc814908d06061802004c5a700da005c054800924a247dc0228103140a286c08185a70152002400b843d149a019c01186eb0b2e151433984f30cf5040e00b85a7015200248fb8045149a49448a281030a320c72081c0230a161b5450d40f58d1a10fa054c0a920f20462054c0f5023a01b401180a91e323c9c301851d0aee0e9c3df40f58b4e03d42a59079255245445f980e90af21efc84680a300da27cc2878f7700461804428845706ba137c7b740f58b4e01b413b827d008e293408c8a05020615e44ee880d11020ec400b850f07d603d2081c59900da09dc08c8017004619ec50285a704fa293403380470a1e15140bd810308ae04e20bdd13d01e90466036827d00ce005c2d3827701fe0ee41de850d03d2040e03680290a06011c87e8023225e2f9409c818b049e046207ac1af0001035e36586bf08d9016e02d8c0e809301243c08411080e035c01181b1038e157c0c28cf081af101c89783ad04fe035c268404981ea101c208912f22223bc41d68313001e237402485a102f61b2c2e08851099a040c4dd8965193d040e93f8377020505ee46e89651de9012689780490f2903d607a8411222245ea07ac41122f210542039111037e3bd446e4049880e0a8c2088049082a16ac8bc802311ba3bd415380e70e4606fa024c2a30046054c02488dd0822278c8da9179080e27c477a908b01ea03540f591ef0afe28aa024c2a3082246d48bc840700920a748458ae680933bc4208804913fa09fc2684153a2220c4a09bd2a904ed04be12f827d03061342096c0550301040e26881a913f9021629780848203089c38281b7108902be2af86b505fe2c9200dc01b01020e045da80ae81f712b425a8dca81f310f415a40f797a2075422f40d38aa215544bc40cf84fe25e2066c01302e901ce17d8675051e137a018c023001e006400d80810c9601ca001c04502d6033401880cd02d6198429c86e900061592018c08b00ca15a401840cd808a014c8fb816b2222186c4a0407d8dd207da018c661034d004e009819a804f37846df817b1279004e018800b0cae004c113802702d649fa013c657002617dc0188227004e002c0c280230dba04fc189812b0389004e2fb80270cae44f401880530046)) (q (ReplayFast.packedGroup 6 0x21c0f281dd238a10bc2b880e900d203bc1d286370bf60e4c37a408780c6021c07792a90062008404fc0090b5645e45ed40878062008400489e324b22064034c00900c62eb40ca406381ee47ea010c02100c600c4004806901aa47840c281e30872039c0718087163604da043c0310012008403491e101aa078c21c81e503461504036859d21223e1c82081c1000201244498ab480d3018c077806900fb00040248b27015601c60008049242d01a601880090176042c2fc81e30b8a077c596875c8043018c374806901de16740a98021024d01a603180310012048c04f813500f9018e0e0800903c6027c03186e9023a01a45ef807d24be005407885d90cea002401880010092224c05b40698c2a1a5c0a681de80c700242b4800100922c9c00a9216806316a4875803100d2021c0578063001215a412f897701a6378c0188069010e02bc00480c100e20c5408f814902b2018c2b4825f028e25bc2a988e71de22a9c0c980e080e300c40348087015e018c004856904be25e44bb80d100e212ac2c386070c3a43ac37a83cf0b5a33142e740c18b5201a40318a1a815f09d4077816b030a0c72043c07100120464034806300120ddc018816b0b52286a03bcae923f501c603880770482168406482f9031501de0348063006200242b4801515820572038cf0f198201da034c2bf044e08b40348071060a1bec78780778c6a0322038c069001208b411382bf1616078c2d0874503161bec17b811b020501a611382bf00e200240f1874500d101c6004822700c600ac09f819480c7002403181e300620054000804901a201c415f822d0e8a01540978b0100d20fdc12486fb019101564c0805480e3002403b8ac080c700c400481e30b42089c03180ef02de09fc1d6816b00e2102c00680c1248d01c621b814b24ce10cc3f5915080c700240f18031030a089c2d0809d154e19649498315029205ac17c82ff06a22c540c7811b0d6601c45d38434806300c42d08129005605a40318185010e02045d9800903c602bc06c416982520eb4593412982ea44445c3403182d200240188569001204a40cac25f02bb034400041298012046677381e3216e01a2018c11901de0354018800921ae0654094411982d200242d490eb0dea046409490b703321b2c8a4822702b9066600485a921d61bd40b4811908720646073819082331684954907900e2152c08c818f07a603220cac10303232f140718754831f17148df416982d203dc59341698012068c134856882c7112c121406380123fc40f081e300c6040a011c5c30045018e0f28bc500c6192a094c00903c502be0a080ae81ef012400040ef84ee00ac13e40c184ee023c0f891fa817b06542618926815700ac907404b825223ea00ec55302d2058c0a3841d084602f426380aa8017051c36990fd004a02e4060804b003a002c0b59111030615040b48013000205043aa8d450d2a14cc077831517de002c3d38013096a05ec07a818102720cfc37080f711110076005816b2222060c0b481470cb23d1430f9019003a024a07cc2db0e59008e01184bc815f008c057405380a603e20c5c023179d01b6029806c825f014c09741878046137a0c0c05310b90036029800c82fb008c0f3407d804601f20adc05302b50566029815882f7014c85641078046041a076c02301d9018e029806282df008c6a1412580a604920abc0530991054e01181ee829f014c141414d80461c7a0a1c023164904f602987948277008c184413980a62ada09bc023063504d6011814c8267008c5d44127804633ca08ec02310a5046e01188348233008c33d411580a61532089c023112d04360299084820b014c69941038046323207fc05303e503f6011884681f7014c21f40f580a627e2072c0231099036e01185bc81af008c1d340c98046205204ec0230d69025601187f28123014c853408380a62302033c0531185015e02988de808f014c45b404180a6238a01fc053119d00b66e08d2104c63112015c083005a00ac89790eb00ce000406d80d717e900b6016809f0d5644bc01f802b00820004029811b212a1e5420e883d124500ae02b8083008e00ac0e08090805744bc033802b23f501061138082807f019c02d402d80ce016c01680671c52005c04a402d812a015c041912f0192019c020802301ca03d424283e9084200fc04e802c81eb020c02080c901ca336c64080470102008c19383e9199a0adc07d40e5808e015c0b6816501060204064802300820c9c35583e901ca03d46668c8119920aac07dc22711ed03d6041804101920fa40238081012a008c193848512390396029809b07064ad204ac0470106020489780c90046010419380951be6010466780e5022a0c346d840e58082020c6678c93033e015c63a816502da1aac0298dd502661c5438385351b2a026c11381571bee03fc95a40c98106015c020804703ae02461138090807f00fc09a87170f0e0eac3f18e2e812b015c02980e5012a01040418047044e075c06440e5808244bc04192470d56015c875804700a6008c04083271a1e003449e8ccb1b9a323c0cf891c8123014c04a80c8810744bc029809123f6019e02b804704e60eb458d8083002615a40d185b700a64954052405780ae019c041c2730219019e02b82730d56164c1d6829521d6331436d8dca80af44bc593404180ae) (ReplayFast.packedGroup 6 0x1ec036912f170e482c0528085014e20f42068f3907b20aba053c087004a44bc11580d5015614fc010841d014e12cc93340a782ee1b2c21881b9020a447409d40a580f6482c58a808681430214000409f80d2000202bc44300ad02760698092800b00140b1400d800a0032036c00500d9024e0028976811b00144d64089800a2822043c0051fe101c60028070810b001409e407b800a260203ac00501b901ce00284da80d700141f34069800a034202ec00503c1016e0028ce480b300148a44055800a090a028c0050de901060028040809f00144e0404d800a28e201dc21b063900ce0008033009200242e583ad016100d656080ce806744bc696402f87c20002016c0050ad1000e00280028053007c1634025800a078a00fc01f004a004c0159222804b0a240158174803f0b0c00f80250d5a02240028289081a000407f8ef500562592012c01f018e0b0c15e82a3014e0094065840d00510096514801f8512007c8979246803f0a2415e80c7004a007c2098cbd21d627da012c2c305120092014c005144a002400085cd09ae13bc07f90f90726001407f8425123a27fc12d91bd1bb21bf46c940258d5a104c79e84e70099007e1ac8f3d082611d200ecd2d07ca30ba003c0132222008400e80070e21007601082892222107488880210512014400f830b045e009432886590b2a0274009855f24164b34211805d017e04cc00e402581aa482a00fc069000a089c02a4007800205ac0038c5707b237e2005c013242d001e004800b188a00cc0038df30d0a007c6f580ad2299007e004800b000e37cc3428c450436181c0008dd50d5a199439887c50f5e37bc32483f30301001e004800b188a007c6498f290e661c2c381821b13960004079802f000e00b403d401f8066002429381bb081a1b4c6f582a30ada089439787bd25963752005c01f001606ec00086d305462cac238920b242e0f6402e8c4c8017007c004802508e200d401d800b189a00a4624403b8c8a000201acc9b183e0f1c532805d192900a6090808d097d0096004821b072e2cac68682632199007e10d801f004a1fb4595401f803e0096241800b18a1007e002821b006a0024512801f004a05fc595402580d61be43428b2b0f0e17ac15187ad1f4e1b4c25b819709c9007e10d80350012007c37c8b2b0bda0acc6ee401f801238646288b2b0b1621dc6e64009803e3154004816b003e31547128025075a37da012c01f18aa002401d8e330052119423b8e1d1c560094886915f006e139c1be913c805300146e880291a5e007c62a8025009e095c1d18d76809f00a41cb8d2e8077374401d8d7708fa00a43578d2e8077002400f8c55008a01941ed808b04e238ba014c01f0056315200fc009001644446fb400b87b20002004c00918aa002c71283e30001002e005912f0012315400f8e2f07ca000200fc005001231546e88d2f04c6002c66d80131c6649fc31c80851c3a3bc4007911d17fd002e6e8800918aa37dc1028e2f00260dd40058d2f04c60e5a005c00519b600241028e2f002638cc86281770a7e37dc4c082d51322007c08b8dbb03a63872004c3ad0012002c7124009800a002412a802b1a5e0eb46fb8cdb08fe374468282570ad235dc3488b2b054602ca012c3db1c5d00260158d2f075a37dc66d80091c4a11fc1cb4009875a37dc0158d2f0a62336c5e587330f120022005c0090f161cd466d8df7005634bc298800b002638cc6e88c67124235dc48d87ec801700ac6978cdb1c5e0c8c6e840099bee336c7908e330026005c7174005800a44bc002802b004a013c0c18fbf00b5001602d80050012060c01480250075002600580090fda002400582cf009e0014012893f02622b02002c087000a05ac014831c800b0014054805a800b43f4787800500b20b9a02fc3d500010166012804f104d001687e8005004a002c02780091b960b3c2134029804a002c027800900b6068c009853f0a8214f40148059000a43f4787909d059e43742138dca80b3009402d81a30a82004c0c1911102e900a602d801300560312012c6ef004a027c07e8025804a00a4027800101ea16ec365800b00b2024c09640298dde01ca012c6ef0141004629f811102f9002e01480250002002c0278075017643f400880b7075202940058075009e00a4000802521fa004405b83a9042e016c0098a528053013c0058217122e1bbc084887301ca002c012804f000202ec1d680a4804b002c02780430116018402f401181ea05ec19f81388017013c005922103062eb4905400b804a2c247d980df00160044014831c80230af418e400b8012016c0058010816f02dc6e040bb800a03ea05bc3ad188102c613f8ac1016101a61138068815702ac30d802108c502ae055861b158a207c0838ad48157186c05586d71fe2078c02a8b3f08720c740738754815f051c0e640ab8012128204fc0090bc1021e0048a5a80fb008424840718ad2053a034d1110e19018e021833c80bf085c7a4403f888600fa018cc190c7e0bba010c0310012008492c805f0afe123c66381a303c6018c04f924103d6035c5154063804200c4004805f03c615fc4f181910205017e034806300620024010925903c646743a28071005629448a2807d01663fbc02f407d80d200c4004802100fa45e42f484fd03c62f1404f406980c600c4010800924b2))) (q (q (ReplayFast.packedGroup 5 0x3bc0808024804f245c0364025801200ec000800501be01da004c001000a43ac05c80c70042002410d804f0062009418980290502009c0338046804f03bc0408187004e02d2012c0050076008401240318076008400280ab004b037c014401d851603bc0c382ff01f1001610d8021059d00060248009013e0014010855f0076193400986530c3603945e28595003a000420e8055031a13bc06d838e803b008450f40058436002404f800b009200840008085000a0c640bc802502ca05b403d8187021e04ac00e40258436002c3bc815f00620132002c013178a001200ecf3d00c1002602180090436095404880250d6e00741d6803f03fe05b4028802d038610b403e4051807e05b40ed809100ca095404590eb0436002402187710d6e007402286e519860eb403a8a070ffe0e3403f849d014e139c260829100a20914059403f8122019412a808b21d6086c0048021008600943b886b7003a0b6c02286e5075a01ac01f816502aa01d683c8e0280d700b453881c2807f05cc0fa82550016086c03584b300ea0994038803f1fb602f203ac0751b9d01ae83c85bf043600fc13285c6807f386c90d401d84aa008480e850b04210026010809104aa43ac01f800b0086086c1648009012601ac059801d221101ae046806b1b3a373c650833f0fb60ebc041409384aa0b2434880b30059024600583ad0086086c645802101220b240424091921e322c20e80a30422425402a406b84aa01aa030c21b007a002c1128f6d1779010e12a874304aa010c49c890700c20174000810300a9019e049803f0dce42a47b28cc50e9605443ba895b24dd013e0338145009d022600580a080e3002c03881ab00420224048804b1a1d029e0108422807f00fc0004089801621540898426807f00fc044409183fe051c089802b0dca056c92e8090812f05c40454095a1ee0b7202bc6390129013602b804c801f003c3aa402980520b2a04ac55701390246015831c80ff47bc522831880f702e403f4069a3f6004c39f4049875a001a005c049001605d401c802100161fb46cf8097054602bc048400b804200e40058d9f0fda037c01c80490639002e01c80211b3e1fb402482a3038204940ab800b063901260a3802100720a8c3f6810d1b3d00e60158006803305ac003400f801e00640408094803b1d140124007800e000490b8049003a030c89780b0803b001c90b92210002012400483e5194203cc897801d0a562b043928038800f04a4003801300d2029c054807b248d02a6034920b001a0352034d12f00d202a490b4069800244440ba80a5158209fc03440a9970e029e00380a580260c7203dc0010042) (ReplayFast.packedGroup 4 0x21c25d401b80920064018805f0075001601c831c8007089c0018055000a157c0358275008a006c0a481410032008c610401b80060014035804902ea12cc0c4804c800b000c11480ef04fe013c00d8043075a018c0348755003a00fc0a14003844e01d40248005005209d40018051029201b496840298156020401082cf13ea00a406f813680eb03bc13f83ad045201b4968806680db13dc04c834880d709c4035404f812a013a034c077009d007600e804e800300040344033800200ca011c023009d01ae036804e8037006c0274067800207ea032c00101d5018e1f7804e80c300040d64055a51e013a028c001186501360008bf8808f000469640458476013a021c23d009d00fe146804e807700046904031800234a2013c001197500960008c2e801f000468e400b800234c2004c0011a45001e0008d26800b00640524003819a0c72000c00700024444000816b008a000c49c8a528007000c010800102c2059c0a38115010203b420e40038002059c0b080450436001400480210006022c016805d00ca2234167802901be0c540318888801300040b5816702c2086c0078449013600841644005800a00040b580451272380a002c00102d6059c0b0821b001e03bc04c809b23f641e43f58bf28003002c05083ad0002001401d8009004e)) (q (ReplayFast.packedGroup 3 0x25e404b80348003089c000801900620014024803b07ba0f0c0128037001100160238001003200c41ed9111007500061138003000a012418e805900220002002c047000a001c0178030800f011c04780170075001613f800f008e009c00580331cae18f401d803d00ce1e641ed806f000e124c0184003800a000c006831102920064888801b007600c449c83c3001100360028003001a012402e805b00262f6429f8a52801b00e400180050c2e009c0118021001a00a491082ce8053019401d805308e6001a011c047006205d400ec3db075a00ea00dc0190062009488883dd00750016002801900061984024801b0056) (q (ReplayFast.packedGroup 2 0x328466c8dcf033a002487583bf225e236468a8fba800f00140008003013a034c02b804100f2001c015801f1886307c6208009062230ac0ce8072801300040018f8300e1001e0018001013a015c069804100f200b412f8025009600540018001005a011c00e8030800b00e40018001005a0c740a4801900c2) (ReplayFast.packedGroup 0 0x2240028003000200b400380471bc600ac00f8311061a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29112 : (runProg 6 (evenMask 217) (s29112,get4 s29112 0) p29112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z5736 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z6663,Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4550,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1023,Z6036,Z1023,Z1023⟩,⟨Z2152,(R (R Z6887 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3175,(R Z7734 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z390,(R (R Z5123 u48 48) u112 112),Z390,Z390⟩,⟨Z1273,Z6216,Z1273,Z1273⟩,⟨(R u49 Z2511 49),(R Z7154 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R u15 Z634 15),(R Z5320 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6439,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z7356,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4174 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R (R Z5839 u48 48) u106 106) u112 112),Z887,Z887⟩,⟨(R u102 Z1975 102),(R Z6719 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3024 63),(R (R Z7557 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,Z6088,Z1075,Z1075⟩,⟨Z2236,(R (R Z6956 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3217,Z7759,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z441 65),(R Z5177 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z6308 u94 94),Z1343,Z1343⟩,⟨(R u49 Z2543 49),(R (R Z7205 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3456⟩,⟨⟨Z690,(R (R (R Z5399 u48 48) u106 106) u112 112),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6496 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2789 102),(R (R Z7410 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,(R Z5907 u92 92),Z952,Z952⟩,⟨Z2040,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2040,Z2040⟩,⟨Z3091,(R (R Z7640 u92 92) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u102 Z289 102),Z4797,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1112,Z6130,Z1112,Z1112⟩,⟨Z2327,Z7047,Z2327,Z2327⟩,⟨(R u127 Z3249 127),Z7795,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5205,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z6362 u24 24) u88 88),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2624 113),(R Z7250 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R Z720 u94 94),(R (R Z5503 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u36 Z1819 36),Z6550,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2849 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4456 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5995,Z980,Z980⟩,⟨Z2135,(R Z6836 u94 94),Z2135,Z2135⟩,⟨(R Z3121 u92 92),(R Z7687 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4900 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R (R Z6178 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7108 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z593 76),(R Z5261 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,(R (R Z6384 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2691,(R Z7296 u94 94),Z2691,Z2691⟩,Z3581⟩,⟨⟨(R u79 Z746 79),Z5652,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1835 36),Z6583,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2907 u88 88),(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R (R Z5747 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z6683,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2977,(R (R Z7541 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z184 76),Z4648,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1051,Z6052,Z1051,Z1051⟩,⟨Z2156,(R Z6910 u104 104),Z2156,Z2156⟩,⟨Z3196,Z7740,Z3196,Z3196⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5134 u48 48) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,Z6226,Z1287,Z1287⟩,⟨(R u49 Z2524 49),Z7162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3376⟩,⟨⟨(R u79 Z648 79),Z5350,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z6458 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2755,Z7375,Z2755,Z2755⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R (R (R Z5849 u48 48) u106 106) u112 112),Z902,Z902⟩,⟨Z1989,Z6731,Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z249,(R (R Z4716 u48 48) u112 112),Z249,Z249⟩,⟨Z1083,Z6102,Z1083,Z1083⟩,⟨Z2241,(R (R Z6971 u92 92) u94 94),Z2241,Z2241⟩,⟨(R Z3226 u94 94),Z7767,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5189 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z6328,Z1364,Z1364⟩,⟨(R u49 Z2547 49),(R (R Z7210 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨Z695,(R (R Z5408 u48 48) u112 112),Z695,Z695⟩,⟨Z1712,(R Z6514 u94 94),Z1712,Z1712⟩,⟨(R u102 Z2799 102),(R Z7441 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z963,Z5939,Z963,Z963⟩,⟨Z2095,(R (R Z6798 u24 24) u88 88),Z2095,Z2095⟩,⟨Z3096,(R (R Z7645 u92 92) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z294,Z4838,Z294,Z294⟩,⟨(R Z1125 u88 88),Z6136,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2338,(R (R Z7068 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z7827 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5220,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1464,(R (R Z6368 u24 24) u88 88),Z1464,Z1464⟩,⟨(R u113 Z2635 113),Z7255,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3531⟩,⟨⟨(R u15 Z726 15),Z5600,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1823 36),Z6555,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2859,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2859,Z2859⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4486 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z6007,Z990,Z990⟩,⟨Z2140,Z6845,Z2140,Z2140⟩,⟨(R u63 Z3127 63),(R Z7694 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z5062,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,(R Z6191 u94 94),Z1181,Z1181⟩,⟨(R u102 Z2383 102),(R Z7117 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z604 76),Z5267,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1508,(R (R Z6392 u24 24) u88 88),Z1508,Z1508⟩,⟨(R (R Z2699 u100 100) u114 114),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,Z3587⟩,⟨⟨(R u79 Z750 79),Z5661,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),Z6596,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7522 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4122,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5752,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),Z6691,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2990 u26 26),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1058,Z6062,Z1058,Z1058⟩,⟨Z2214,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2214,Z2214⟩,⟨Z3200,(R Z7749 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z408 1),(R Z5141 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1334 90),Z6256,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2533 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3399⟩,⟨⟨(R u79 Z659 79),Z5361,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R (R Z6468 u92 92) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2777 u38 38),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5859 u48 48) u112 112),Z917,Z917⟩,⟨Z2022,(R Z6752 u92 92),Z2022,Z2022⟩,⟨(R u127 Z3057 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z276,Z4757,Z276,Z276⟩,⟨Z1093,Z6112,Z1093,Z1093⟩,⟨(R u36 Z2256 36),(R (R Z6985 u94 94) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3233 63),(R Z7777 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z466,Z5195,Z466,Z466⟩,⟨(R Z1389 u92 92),Z6348,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2551 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨Z704,(R (R Z5414 u48 48) u112 112),Z704,Z704⟩,⟨Z1808,(R Z6532 u94 94),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R (R Z7491 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z5963,Z967,Z967⟩,⟨Z2109,(R (R Z6802 u24 24) u88 88),Z2109,Z2109⟩,⟨Z3105,(R (R Z7667 u92 92) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z308 15),Z4858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,Z6148,Z1129,Z1129⟩,⟨Z2344,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z7839,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5243 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1490,Z1490⟩,⟨(R u36 Z2664 36),Z7262,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3553⟩,⟨⟨(R u15 Z734 15),Z5605,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1827 36),Z6562,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2881 u24 24),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z6015,Z1006,Z1006⟩,⟨Z2144,Z6853,Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z7702 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z364,Z5072,Z364,Z364⟩,⟨(R Z1259 u26 26),Z6198,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2401,(R Z7130 u104 104),Z2401,Z2401⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z613 76),(R Z5296 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1515,(R (R Z6398 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u49 Z2719 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3604⟩,⟨⟨(R u79 Z754 79),(R Z5692 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z6632 u104 104),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5832 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6712,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u90 Z2998 90),(R (R Z7553 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4692,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1070,Z6078,Z1070,Z1070⟩,⟨Z2223,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2223,Z2223⟩,⟨Z3209,Z7754,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z426 1),Z5147,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z6294 u24 24) u88 88),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2537 113),Z7199,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3418⟩,⟨⟨Z676,Z5370,Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6483 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2782 102),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4240 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R (R Z5869 u48 48) u112 112),Z948,Z948⟩,⟨(R Z2028 u104 104),Z6759,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R (R Z7634 u92 92) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z283 102),Z4782,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1098 u24 24),Z6120,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2300,(R Z7021 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3242 63),Z7782,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5201 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1399,(R (R (R Z6356 u24 24) u88 88) u92 92),Z1399,Z1399⟩,⟨(R u49 Z2610 49),(R Z7235 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨Z712,(R (R Z5460 u48 48) u112 112),Z712,Z712⟩,⟨(R Z1813 u100 100),(R Z6544 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2840 127),(R (R Z7498 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4356 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z973,(R Z5983 u92 92),Z973,Z973⟩,⟨(R Z2130 u106 106),(R (R Z6822 u92 92) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3114,(R Z7680 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4890 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z6168,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2354,(R (R Z7092 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z551 79),Z5247,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R (R Z6379 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2669,Z7286,Z2669,Z2669⟩,Z3560⟩,⟨⟨(R u79 Z742 79),(R Z5636 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1831 36),Z6568,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2885 u24 24),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4534,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1019 u88 88),Z6028,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2148,Z6872,Z2148,Z2148⟩,⟨(R u127 Z3163 127),(R Z7724 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z377 u24 24),Z5085,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1265 90),(R Z6208 u104 104),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z5308 u48 48) u112 112),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6411,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R Z7343 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3616⟩,⟨⟨(R u15 Z760 15),Z5706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),Z6654,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3986,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z5737 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z6667,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4632,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1025,Z6044,Z1025,Z1025⟩,⟨Z2153,(R Z6889 u92 92),Z2153,Z2153⟩,⟨Z3177,Z7736,Z3177,Z3177⟩⟩,⟨⟨(R Z400 u88 88),Z5125,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1274,Z6219,Z1274,Z1274⟩,⟨(R u49 Z2512 49),(R Z7155 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3357⟩,⟨⟨(R u79 Z645 79),Z5340,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6450 u92 92) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z7360,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6722,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4710 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,Z6091,Z1076,Z1076⟩,⟨Z2237,(R (R Z6957 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3220,Z7762,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5179 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z6310,Z1355,Z1355⟩,⟨(R u49 Z2544 49),(R (R Z7206 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3458⟩,⟨⟨Z691,(R Z5402 u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6508 u94 94) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2793 102),(R Z7412 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4270,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,Z5915,Z960,Z960⟩,⟨(R u36 Z2049 36),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3092,(R (R Z7641 u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z290,(R (R Z4809 u48 48) u112 112),Z290,Z290⟩,⟨Z1121,Z6131,Z1121,Z1121⟩,⟨Z2328,Z7058,Z2328,Z2328⟩,⟨(R u127 Z3250 127),Z7804,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z491 90),Z5206,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z6363 u24 24) u88 88),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2632 113),Z7251,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3521⟩,⟨⟨(R Z721 u94 94),Z5587,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u36 Z1820 36),Z6551,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2850 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4466,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,Z5996,Z984,Z984⟩,⟨Z2137,Z6839,Z2137,Z2137⟩,⟨(R Z3122 u92 92),(R Z7688 u94 94),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z341 79),Z4901,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R (R Z6180 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z7111 u92 92) u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z595 76),(R (R Z5264 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1502,(R (R Z6386 u24 24) u88 88),Z1502,Z1502⟩,⟨(R (R Z2694 u100 100) u114 114),Z7305,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3582⟩,⟨⟨(R u79 Z747 79),(R Z5656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1836 36),Z6584,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7519 u24 24) u88 88) u94 94),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4034 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5748 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1958 102),Z6684,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2986,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1052,(R Z6054 u92 92),Z1052,Z1052⟩,⟨Z2189,(R Z6921 u94 94),Z2189,Z2189⟩,⟨Z3197,Z7742,Z3197,Z3197⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5135,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z6228,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2530 113),Z7168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u79 Z656 79),Z5352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z6459 u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,Z7387,Z2768,Z2768⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z904 90),(R (R Z5853 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2002,(R (R Z6734 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u127 Z3050 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R (R Z4718 u48 48) u112 112),Z261,Z261⟩,⟨Z1084,Z6103,Z1084,Z1084⟩,⟨Z2242,(R Z6972 u92 92),Z2242,Z2242⟩,⟨(R Z3227 u94 94),Z7768,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),Z5190,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1367,Z6330,Z1367,Z1367⟩,⟨(R u49 Z2548 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨Z696,Z5409,Z696,Z696⟩,⟨(R Z1737 u38 38),(R Z6519 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2801 u114 114),(R Z7469 u104 104),(R Z2801 u114 114),(R Z2801 u114 114)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4298 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,Z5955,Z964,Z964⟩,⟨Z2104,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2104,Z2104⟩,⟨Z3097,(R Z7646 u92 92),Z3097,Z3097⟩⟩,⟨⟨Z300,Z4848,Z300,Z300⟩,⟨(R (R Z1126 u88 88) u94 94),Z6140,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2339,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7831 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z5235,Z512,Z512⟩,⟨Z1465,(R (R Z6370 u24 24) u88 88),Z1465,Z1465⟩,⟨(R u113 Z2636 113),Z7256,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R u15 Z728 15),(R Z5601 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1824 36),Z6556,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2871,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z995 u24 24),Z6008,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2141,(R Z6849 u104 104),Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R Z7696 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R (R Z5069 u48 48) u112 112),Z349,Z349⟩,⟨Z1235,Z6194,Z1235,Z1235⟩,⟨Z2384,(R (R Z7121 u94 94) u104 104),Z2384,Z2384⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z5288 u48 48) u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1509,(R (R Z6394 u24 24) u88 88),Z1509,Z1509⟩,⟨Z2700,(R (R Z7310 u24 24) u88 88),Z2700,Z2700⟩,Z3589⟩,⟨⟨(R u79 Z751 79),Z5662,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),Z6600,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R (R Z7523 u24 24) u88 88),Z2912,Z2912⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1968 102),Z6696,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2991 u26 26),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4662 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1059,Z6063,Z1059,Z1059⟩,⟨Z2217,(R (R Z6949 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3201,(R Z7750 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5144 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z6276,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u113 Z2534 113),(R Z7177 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3412⟩,⟨⟨(R u79 Z660 79),Z5362,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z6470 u92 92),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2778 u38 38),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z5863 u48 48) u112 112),Z922,Z922⟩,⟨(R Z2024 u104 104),Z6754,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3061 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4764 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1094,(R (R Z6114 u24 24) u88 88),Z1094,Z1094⟩,⟨(R u76 Z2278 76),(R Z7017 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3234 63),(R Z7778 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5196,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1390 u92 92),(R (R Z6350 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2594,(R Z7228 u92 92),Z2594,Z2594⟩,Z3495⟩,⟨⟨Z706,Z5415,Z706,Z706⟩,⟨Z1809,Z6535,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R (R Z7493 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4310,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z5964,Z969,Z969⟩,⟨Z2121,(R (R Z6803 u24 24) u88 88),Z2121,Z2121⟩,⟨Z3108,(R (R Z7672 u92 92) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4879 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,Z6155,Z1141,Z1141⟩,⟨Z2345,(R (R Z7089 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z7841,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5244,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1491,Z1491⟩,⟨Z2665,(R Z7273 u104 104),Z2665,Z2665⟩,Z3555⟩,⟨⟨(R u15 Z737 15),Z5607,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1828 36),Z6563,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2882 u24 24),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨Z139,Z4512,Z139,Z139⟩,⟨Z1012,Z6019,Z1012,Z1012⟩,⟨Z2145,Z6855,Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R (R Z7714 u94 94) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z366,Z5076,Z366,Z366⟩,⟨(R Z1260 u26 26),Z6200,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5299 u48 48) u112 112),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1516,(R (R Z6399 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u113 Z2727 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨(R u79 Z755 79),(R (R Z5694 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z6636 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2940 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5833 u48 48) u112 112),Z864,Z864⟩,⟨(R (R u102 Z1972 102) u104 104),Z6713,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u90 Z3004 90),(R (R Z7554 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4694 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1071,Z6079,Z1071,Z1071⟩,⟨Z2224,(R (R Z6953 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3211,Z7755,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5168 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z6296 u24 24) u88 88),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3420⟩,⟨⟨Z683,Z5371,Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6490 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2783,(R (R Z7406 u24 24) u88 88),Z2783,Z2783⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R (R Z5870 u48 48) u112 112),Z949,Z949⟩,⟨Z2029,Z6762,Z2029,Z2029⟩,⟨Z3085,(R (R (R Z7636 u92 92) u94 94) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z285,Z4786,Z285,Z285⟩,⟨(R Z1100 u24 24),(R Z6124 u92 92),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2318,(R (R Z7039 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3244 63),Z7786,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z484 u26 26),Z5202,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1401,Z1401⟩,⟨(R u113 Z2621 113),(R Z7237 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3503⟩,⟨⟨Z715,(R (R Z5484 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1814 u100 100),Z6546,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2841 127),(R (R Z7499 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z974,(R Z5984 u92 92),Z974,Z974⟩,⟨(R Z2131 u106 106),(R Z6829 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3118,(R Z7681 u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4894 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,Z6174,Z1167,Z1167⟩,⟨Z2355,(R (R Z7093 u24 24) u88 88),Z2355,Z2355⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5254 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R (R Z6380 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2678,Z7291,Z2678,Z2678⟩,Z3561⟩,⟨⟨(R u79 Z743 79),(R (R Z5639 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1832 36),(R Z6576 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2886,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z2886,Z2886⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4538 u48 48) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1020 u92 92),Z6031,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2149,Z6875,Z2149,Z2149⟩,⟨(R u127 Z3164 127),(R Z7726 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z378 u24 24),Z5086,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1267 90),Z6210,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7138 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨Z618,(R (R Z5309 u48 48) u112 112),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7345 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3617⟩,⟨⟨(R u15 Z761 15),Z5707,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),Z6655,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5739 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1955 102),Z6670,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2961,(R (R Z7537 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z179,(R (R Z4634 u48 48) u112 112),Z179,Z179⟩,⟨Z1046,(R (R Z6046 u24 24) u88 88),Z1046,Z1046⟩,⟨Z2154,(R Z6894 u104 104),Z2154,Z2154⟩,⟨Z3194,Z7737,Z3194,Z3194⟩⟩,⟨⟨(R Z401 u104 104),Z5127,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1277,Z6220,Z1277,Z1277⟩,⟨(R u49 Z2515 49),Z7159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3372⟩,⟨⟨(R u79 Z646 79),Z5341,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6454 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,Z7361,Z2750,Z2750⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4186,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R (R Z4712 u48 48) u112 112),Z244,Z244⟩,⟨Z1081,Z6098,Z1081,Z1081⟩,⟨Z2238,(R (R Z6958 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3224,Z7764,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5183 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z6311,Z1356,Z1356⟩,⟨(R u49 Z2545 49),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨Z692,(R (R Z5404 u48 48) u112 112),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6511 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,(R (R Z7423 u92 92) u94 94),Z2794,Z2794⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z5931,Z961,Z961⟩,⟨Z2083,(R (R Z6796 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3093,(R (R Z7642 u92 92) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u102 Z291 102),Z4826,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6132,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2329,Z7062,Z2329,Z2329⟩,⟨(R u127 Z3251 127),Z7814,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),Z5207,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,(R (R Z6364 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u113 Z2633 113),Z7252,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R Z722 u94 94),Z5595,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z1821 36),Z6552,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2852 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z5999,Z985,Z985⟩,⟨Z2138,(R Z6841 u104 104),Z2138,Z2138⟩,⟨(R Z3123 u92 92),(R (R Z7690 u94 94) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),Z5060,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z6184,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2373 u38 38),(R Z7112 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z600 76),Z5265,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1503,(R (R Z6388 u24 24) u88 88),Z1503,Z1503⟩,⟨(R (R Z2696 u100 100) u114 114),(R (R Z7307 u24 24) u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3585⟩,⟨⟨(R u79 Z748 79),(R (R Z5659 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),Z6591,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5749 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),Z6686,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2988 u26 26),(R (R (R Z7547 u24 24) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1053,(R Z6056 u92 92),Z1053,Z1053⟩,⟨Z2191,(R (R Z6932 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3198,Z7744,Z3198,Z3198⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5136,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z6232,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2531 113),Z7169,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R (R Z5359 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z6460 u92 92),Z1629,Z1629⟩,⟨(R Z2774 u38 38),Z7393,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z4204,Z35,Z35⟩,⟨(R u90 Z907 90),(R (R Z5857 u48 48) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2015,Z6746,Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4720 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1085,Z6104,Z1085,Z1085⟩,⟨(R u36 Z2244 36),(R Z6973 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3228 u94 94),Z7770,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z455,Z5191,Z455,Z455⟩,⟨Z1382,Z6339,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨Z697,(R (R Z5412 u48 48) u112 112),Z697,Z697⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6520 u94 94),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2806,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2806,Z2806⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4300 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z965,Z5959,Z965,Z965⟩,⟨Z2107,(R (R Z6800 u24 24) u88 88),Z2107,Z2107⟩,⟨Z3099,(R Z7651 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z302 15),(R Z4852 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1127 u94 94),(R Z6144 u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2342,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z7833,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5236,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z6372 u24 24) u88 88),Z1470,Z1470⟩,⟨Z2645,(R Z7258 u104 104),Z2645,Z2645⟩,Z3538⟩,⟨⟨(R u15 Z730 15),Z5602,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1825 36),Z6558,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2873,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2873,Z2873⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4498 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z6011,Z999,Z999⟩,⟨Z2142,Z6850,Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨(R Z1256 u26 26),Z6195,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2394 102),(R Z7127 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z609 76),Z5290,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1510,(R (R Z6395 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R Z7312 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R u79 Z752 79),(R (R Z5683 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),Z6611,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5824 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),Z6700,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2992,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4678 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,Z6064,Z1063,Z1063⟩,⟨Z2218,(R (R Z6950 u24 24) u88 88),Z2218,Z2218⟩,⟨Z3202,(R Z7751 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z414 1),Z5145,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z6279,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u113 Z2535 113),Z7186,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3415⟩,⟨⟨Z669,(R Z5366 u106 106),Z669,Z669⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z6479 u92 92),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2779 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4234,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z939,(R (R Z5864 u48 48) u112 112),Z939,Z939⟩,⟨(R Z2025 u104 104),Z6755,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7573 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z281,Z4767,Z281,Z281⟩,⟨Z1095,(R (R Z6115 u24 24) u88 88),Z1095,Z1095⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7018 u104 104),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z7779 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z481 u12 12),Z5197,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1392 u92 92),(R (R Z6352 u24 24) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2597 49),(R Z7229 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨Z708,Z5417,Z708,Z708⟩,⟨Z1810,Z6536,Z1810,Z1810⟩,⟨(R u127 Z2834 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4342 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R Z5974 u24 24) u88 88),Z970,Z970⟩,⟨Z2122,(R (R Z6804 u24 24) u88 88),Z2122,Z2122⟩,⟨Z3109,(R Z7674 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1142,Z6159,Z1142,Z1142⟩,⟨Z2347,(R (R Z7090 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z7845,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5245,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1492,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1492,Z1492⟩,⟨(R u36 Z2666 36),(R Z7275 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3557⟩,⟨⟨(R u15 Z739 15),(R (R Z5628 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1829 36),Z6564,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2883 u24 24),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨Z141,Z4522,Z141,Z141⟩,⟨(R (R Z1017 u88 88) u92 92),Z6023,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2146,(R Z6864 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R (R Z7715 u94 94) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z5081 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1262 90),Z6202,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7133,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z5303 u48 48) u112 112),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1520,(R (R Z6400 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2731 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3614⟩,⟨⟨(R u79 Z757 79),(R (R Z5698 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R Z6640 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2943 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4170,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),(R (R Z5834 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6714,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z7555 u24 24) u88 88),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4696 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1072,Z6083,Z1072,Z1072⟩,⟨Z2229,(R (R Z6954 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3214,Z7756,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z6302 u92 92),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R (R Z7203 u24 24) u88 88) u92 92),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3451⟩,⟨⟨Z688,Z5372,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6494 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2787 102),(R (R Z7408 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4250,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,(R (R Z5871 u48 48) u112 112),Z950,Z950⟩,⟨(R u36 Z2036 36),(R (R Z6765 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3086,(R (R Z7638 u92 92) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z286 102),Z4788,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1108,(R Z6127 u94 94),Z1108,Z1108⟩,⟨Z2319,Z7043,Z2319,Z2319⟩,⟨(R u63 Z3247 63),Z7788,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5203,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1403,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1403,Z1403⟩,⟨(R u113 Z2622 113),(R Z7245 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1815 u100 100),Z6547,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7500 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4450,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z978,Z5991,Z978,Z978⟩,⟨(R Z2133 u106 106),(R Z6830 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3119 u92 92),(R Z7683 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4898 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,Z6175,Z1168,Z1168⟩,⟨Z2358,(R (R Z7094 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z5256,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R (R Z6382 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2680,Z7292,Z2680,Z2680⟩,Z3572⟩,⟨⟨(R u79 Z744 79),(R (R Z5643 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1833 36),Z6579,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2896,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2896,Z2896⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4540 u48 48) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6032,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2150,Z6879,Z2150,Z2150⟩,⟨(R u127 Z3165 127),(R Z7730 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z379 u24 24),Z5116,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1268 90),Z6212,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨(R u15 Z621 15),Z5310,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6416,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7349 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3618⟩,⟨⟨(R u15 Z766 15),(R (R Z5728 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z6656,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z5743 u48 48) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1956 102),Z6679,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2965,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4636 u48 48) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1048,(R (R Z6048 u24 24) u88 88),Z1048,Z1048⟩,⟨Z2155,(R (R Z6903 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3195,Z7738,Z3195,Z3195⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5131 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1280,Z6222,Z1280,Z1280⟩,⟨(R u49 Z2518 49),Z7160,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3375⟩,⟨⟨(R u79 Z647 79),(R Z5345 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6456 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,Z7374,Z2753,Z2753⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z901 90),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1978,Z6729,Z1978,Z1978⟩,⟨(R u127 Z3045 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R (R Z4714 u48 48) u112 112),Z247,Z247⟩,⟨Z1082,Z6100,Z1082,Z1082⟩,⟨Z2240,(R Z6960 u94 94),Z2240,Z2240⟩,⟨(R Z3225 u94 94),Z7765,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5187 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,Z6312,Z1357,Z1357⟩,⟨(R u49 Z2546 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3464⟩,⟨⟨Z694,Z5405,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6512 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2795 102),(R Z7429 u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4290,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,Z5935,Z962,Z962⟩,⟨Z2084,(R (R Z6797 u24 24) u88 88),Z2084,Z2084⟩,⟨Z3094,(R Z7643 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u102 Z293 102),(R Z4831 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6135,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2330,Z7067,Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R Z7824 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z5218 u48 48) u112 112),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1452,(R (R Z6366 u24 24) u88 88),Z1452,Z1452⟩,⟨(R u113 Z2634 113),Z7254,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3527⟩,⟨⟨(R Z723 u94 94),Z5597,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u36 Z1822 36),Z6554,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2855,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2855,Z2855⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4484,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R Z6004 u104 104),Z986,Z986⟩,⟨Z2139,Z6843,Z2139,Z2139⟩,⟨Z3124,(R Z7692 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z5061,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z6186 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2382 102),(R Z7114 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z602 76),Z5266,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1504,(R (R Z6390 u24 24) u88 88),Z1504,Z1504⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3586⟩,⟨⟨(R u79 Z749 79),Z5660,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1838 36),Z6595,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5751,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),Z6688,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2989 u26 26),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,(R Z6060 u94 94),Z1057,Z1057⟩,⟨Z2212,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2212,Z2212⟩,⟨Z3199,Z7747,Z3199,Z3199⟩⟩,⟨⟨Z406,Z5137,Z406,Z406⟩,⟨(R u90 Z1324 90),(R (R Z6238 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2532 113),Z7171,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u79 Z658 79),Z5360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z6466 u92 92) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2776 u38 38),(R (R Z7398 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u114 114),(R (R Z5858 u48 48) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2016,(R (R Z6750 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u127 Z3056 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4756,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1086,Z6108,Z1086,Z1086⟩,⟨(R u36 Z2250 36),(R Z6978 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3229 u94 94),Z7775,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z459,Z5192,Z459,Z459⟩,⟨(R Z1388 u92 92),Z6344,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2550 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨Z702,(R (R Z5413 u48 48) u112 112),Z702,Z702⟩,⟨(R u36 Z1770 36),(R Z6528 u94 94),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2814 63),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,Z5960,Z966,Z966⟩,⟨Z2108,(R (R Z6801 u24 24) u88 88),Z2108,Z2108⟩,⟨Z3100,(R (R Z7653 u92 92) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4855 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6147,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2343,(R (R Z7085 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z7836,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5240 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1471,Z1471⟩,⟨Z2647,Z7260,Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u15 Z732 15),(R (R Z5604 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1826 36),Z6559,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2880,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2880,Z2880⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4500 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1000,Z6012,Z1000,Z1000⟩,⟨Z2143,Z6851,Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z7700 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z354,Z5071,Z354,Z354⟩,⟨(R Z1257 u26 26),Z6196,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7129,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R (R Z5294 u48 48) u106 106) u112 112),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1514,(R (R Z6396 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u49 Z2707 49),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),Z6619,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5828 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z6703,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z2995 90),(R (R Z7552 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4680 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R Z6076 u104 104),Z1064,Z1064⟩,⟨Z2219,(R (R Z6951 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3208,(R Z7753 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z415 1),Z5146,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z6283,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3417⟩,⟨⟨Z671,(R (R Z5369 u48 48) u112 112),Z671,Z671⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6482 u92 92),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2781,(R (R Z7402 u24 24) u88 88),Z2781,Z2781⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4238 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5865 u48 48) u112 112),Z941,Z941⟩,⟨(R Z2027 u104 104),(R Z6757 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3063 127),(R (R Z7633 u92 92) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4780 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1096,(R (R Z6116 u24 24) u88 88),Z1096,Z1096⟩,⟨Z2295,(R Z7019 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R Z7781 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5200,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1393,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R Z7233 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨Z710,Z5431,Z710,Z710⟩,⟨(R Z1812 u100 100),Z6539,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2837 127),(R (R Z7496 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩⟩,⟨⟨⟨Z87,(R (R Z4354 u48 48) u112 112),Z87,Z87⟩,⟨Z972,(R Z5982 u92 92),Z972,Z972⟩,⟨Z2125,(R (R Z6805 u24 24) u88 88),Z2125,Z2125⟩,⟨Z3111,(R Z7677 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z320 15),(R Z4887 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z6164,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,(R (R Z7091 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z7851,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5246,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z6378 u24 24) u88 88),Z1493,Z1493⟩,⟨(R u36 Z2667 36),Z7284,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3559⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1830 36),Z6566,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2884 u24 24),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4526 u106 106),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6024,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2147,(R Z6866 u104 104),Z2147,Z2147⟩,⟨(R u127 Z3162 127),(R Z7722 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z5084 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1264 90),(R Z6206 u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z5307 u48 48) u112 112),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R Z1522 u26 26),(R Z6402 u92 92),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2732 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3615⟩,⟨⟨Z758,(R (R Z5704 u48 48) u112 112),Z758,Z758⟩,⟨(R u102 Z1901 102),(R Z6652 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2946 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),(R Z5838 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6717 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3018,(R (R Z7556 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1074,Z6087,Z1074,Z1074⟩,⟨Z2230,(R (R Z6955 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3215,Z7758,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z440 65),(R Z5176 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z6304 u92 92),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3455⟩,⟨⟨Z689,(R (R Z5393 u48 48) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6495 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2788,(R (R Z7409 u24 24) u88 88),Z2788,Z2788⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4262,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,Z5903,Z951,Z951⟩,⟨(R u36 Z2037 36),(R (R Z6779 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3087,(R (R Z7639 u92 92) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4795 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1109,(R Z6128 u94 94),Z1109,Z1109⟩,⟨Z2326,(R Z7046 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3248 127),Z7790,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5204 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1412,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1412,Z1412⟩,⟨(R u113 Z2623 113),Z7248,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨Z719,(R (R Z5499 u48 48) u112 112),Z719,Z719⟩,⟨Z1817,Z6548,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4454 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z5992,Z979,Z979⟩,⟨(R Z2134 u106 106),(R (R Z6832 u94 94) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3120 u92 92),(R Z7684 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4899 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1171,Z6176,Z1171,Z1171⟩,⟨Z2367,(R (R Z7107 u92 92) u94 94),Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),Z5257,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R (R Z6383 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2682,(R (R Z7293 u24 24) u88 88),Z2682,Z2682⟩,Z3578⟩,⟨⟨(R u79 Z745 79),(R (R Z5648 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1834 36),Z6580,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2906 u104 104),(R (R (R Z7517 u24 24) u88 88) u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3859⟩⟩,⟨⟨⟨Z173,Z4542,Z173,Z173⟩,⟨(R (R Z1022 u88 88) u92 92),Z6034,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,⟨(R u127 Z3166 127),(R Z7731 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z380,(R Z5120 u106 106),Z380,Z380⟩,⟨(R u90 Z1271 90),Z6215,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2510 49),Z7144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3328⟩,⟨⟨(R u15 Z622 15),Z5312,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6422 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7351 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3619⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1912,Z6659,Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29112 ok29112)
